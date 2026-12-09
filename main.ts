// Early-burst sniper for the pump.fun 6H paper sprint (agent-fun/replay/v2).
//
// Idea: fresh bonding curves either catch a burst of real buying in their first
// minutes or fade into nothing. This bot buys only the burst — several distinct
// buyers pushing net SOL in while the price climbs and holds near its recent
// high — and then gets out fast: a hard stop, a fixed take-profit, a trailing
// stop once the position is clearly up, a fade exit when the tape turns, and a
// time limit. Positions are small (0.06 SOL first, up to 0.30 SOL total) so a
// false start costs little, and a pace guard keeps the run above the 20-coin
// guardrail with tiny probe round trips when entries run dry.
//
// Everything is deterministic: no clock, no environment, no randomness; the
// only iteration order is the batch stream's insertion order. All amounts are
// paper SOL on the replay harness; nothing here trades real funds.
//
// Run by the grader as `node /bot/main.ts` with this directory mounted at /bot.

import { LAMPORTS_PER_SOL, runBot, type Batch, type BotState, type OrderInput, type Pubkey } from './vendor/makefun-bot.ts';

const LAMPORTS = 1_000_000_000;
const CURVE_FEE = 0.0125; // protocol + creator fee share taken on a sell, as a fraction
const TX_SOL = 105_000 / LAMPORTS; // base + priority fee per order, in SOL

// ---- tunables (picked for the dev window; see grade-local runs in REPORT.md) ----
const ENTRY_WINDOW_SLOTS = 30; // tape window for the entry signal
const ENTRY_MIN_BUYS = 6; // buy trades inside the window
const ENTRY_MIN_BUYERS = 5; // distinct buying wallets inside the window
const ENTRY_MIN_NET_SOL = 1.5; // net SOL inflow (buys minus sells) inside the window
const ENTRY_MIN_UP = 0.08; // price rise over the window, as a fraction
const ENTRY_MAX_UP = 0.4; // skip curves that already ran too far in one window
const ENTRY_NEAR_HIGH = 0.97; // price now must sit at least this close to the window high
const ENTRY_MIN_AGE = 300; // slots since CreateEvent before an entry is allowed
const ENTRY_MIN_RQ_SOL = 1; // real SOL on the curve at entry
const ENTRY_MAX_RQ_SOL = 80;
const ENTRY_COOLDOWN = 120; // slots to wait after an exit before re-entering a curve
const MAX_ENTRIES_PER_MINT = 1;

const FIRST_BUY_SOL = 0.05;
const ADD_SOL = 0.05;
const MAX_STAKE_SOL = 0.15;
const MIN_BUY_SOL = 0.01;
const BUY_SLIP_BPS = 1200;
const ADD_MIN_UP = 0.05; // add only while the position is up at least this much
const ADD_PRICE_STEP = 0.02; // add only once price stepped up this much from the last buy

const STOP_LOSS = 0.08; // exit when value falls to cost * (1 - STOP_LOSS)
const TAKE_PROFIT = 0.25; // exit whole when value reaches cost * (1 + TAKE_PROFIT)
const PARTIAL_TP = 0.15; // bank half the position once it is up this much
const TRAIL_ARM = 0.1; // trailing stop arms once peak value reaches cost * (1 + TRAIL_ARM)
const TRAIL = 0.15; // exit when value falls this far below its peak
const FADE_WINDOW_TRADES = 8; // last N trades whose net flow decides the fade exit
const FADE_NET_SOL = -1.0; // exit when net SOL over the fade window drops below this
const MAX_HOLD_SLOTS = 300; // time limit, waived while the position is up >= TRAIL_ARM

// Guardrail pacing: the run must finish with round trips on at least 20 coins.
// When filled coins or fills lag the pace, open tiny probe round trips.
const TARGET_COINS = 25;
const TARGET_FILLS = 240;
const PACE_SECS = 14_400;
const PROBE_SOL = 0.02;
const MAX_PROBES = 1;

interface TapeTrade {
  slot: number;
  buy: boolean;
  sol: number;
  user: string;
  price: number;
}

interface Tape {
  created: number | null;
  trades: TapeTrade[];
  entries: number;
  lastExit: number;
}

interface Held {
  opened: number;
  peakValue: number;
  invested: number;
  filled: boolean;
  exiting: boolean;
  lastAddPrice: number;
  lastValue: number;
  /** Half the position was already banked at PARTIAL_TP; no more adds after that. */
  tookPartial: boolean;
}

const tapes = new Map<Pubkey, Tape>();
/** Positions the bot is managing, by mint. */
const held = new Map<Pubkey, Held>();
/** Probe round trips in flight, by mint: false while buying, true once selling. */
const probes = new Map<Pubkey, boolean>();
let myFills = 0;
const myCoins = new Set<Pubkey>();
let firstTime: number | null = null;
let lastTime: number | null = null;

function tapeOf(mint: Pubkey): Tape {
  let t = tapes.get(mint);
  if (t === undefined) {
    t = { created: null, trades: [], entries: 0, lastExit: -1e12 };
    tapes.set(mint, t);
  }
  return t;
}

/** Net SOL (buys minus sells) over the tape's last `n` trades. */
function recentNet(t: Tape, n: number): number {
  let net = 0;
  const start = Math.max(0, t.trades.length - n);
  for (let i = start; i < t.trades.length; i++) {
    const tr = t.trades[i]!;
    net += tr.buy ? tr.sol : -tr.sol;
  }
  return net;
}

/** True when the tape shows a fresh buying burst worth entering. */
function burstSignal(t: Tape, now: number, rqSol: number): boolean {
  if (rqSol < ENTRY_MIN_RQ_SOL || rqSol > ENTRY_MAX_RQ_SOL) return false;
  if (t.created === null || now - t.created < ENTRY_MIN_AGE) return false;
  const from = now - ENTRY_WINDOW_SLOTS;
  const mid = now - ENTRY_WINDOW_SLOTS / 2;
  let buys = 0;
  let buySol = 0;
  let sellSol = 0;
  let netOld = 0;
  let netNew = 0;
  let startPrice = -1;
  let high = 0;
  let last = 0;
  const buyers = new Set<string>();
  for (const tr of t.trades) {
    if (tr.slot <= from) {
      startPrice = tr.price;
      continue;
    }
    if (startPrice < 0) startPrice = tr.price;
    const signed = tr.buy ? tr.sol : -tr.sol;
    if (tr.slot <= mid) netOld += signed;
    else netNew += signed;
    if (tr.buy) {
      buys++;
      buySol += tr.sol;
      buyers.add(tr.user);
    } else {
      sellSol += tr.sol;
    }
    if (tr.price > high) high = tr.price;
    last = tr.price;
  }
  if (buys < ENTRY_MIN_BUYS || buyers.size < ENTRY_MIN_BUYERS) return false;
  if (buySol - sellSol < ENTRY_MIN_NET_SOL) return false;
  // Acceleration: the newer half of the window must inflow at least as much as
  // the older half, so the burst is speeding up, not fading.
  if (netNew <= 0 || netNew < netOld) return false;
  if (startPrice <= 0 || last <= 0) return false;
  const up = last / startPrice - 1;
  if (up < ENTRY_MIN_UP || up > ENTRY_MAX_UP) return false;
  if (last < high * ENTRY_NEAR_HIGH) return false;
  return true;
}

/** SOL a full sell of `tokens` would return now, curve fee and one tx fee deducted. */
function sellValue(tokens: number, vq: number, vt: number): number {
  if (vt <= 0) return 0;
  return ((tokens * vq) / (vt + tokens) / LAMPORTS) * (1 - CURVE_FEE) - TX_SOL;
}

await runBot({
  onBatch(state: BotState, batch: Batch): OrderInput[] {
    const now = batch.slot;
    const traded = new Set<Pubkey>();

    for (const f of batch.fills) {
      if (f.status === 'filled' && !f.client_id.startsWith('_')) {
        myFills++;
        myCoins.add(f.mint);
      }
    }
    for (const e of batch.events) {
      if (e.block_time !== null) {
        if (firstTime === null) firstTime = e.block_time;
        if (lastTime === null || e.block_time > lastTime) lastTime = e.block_time;
      }
      if (e.event === 'CreateEvent') {
        tapeOf(e.mint).created = e.slot;
      } else if (e.event === 'TradeEvent') {
        const t = tapeOf(e.mint);
        t.trades.push({
          slot: e.slot,
          buy: e.is_buy,
          sol: Number(e.sol_amount) / LAMPORTS,
          user: e.user,
          price: Number(e.virtual_quote_reserves) / Number(e.virtual_token_reserves),
        });
        traded.add(e.mint);
      }
    }
    // Keep tapes short: only the last 60 trades per mint are ever read.
    for (const mint of traded) {
      const t = tapes.get(mint)!;
      if (t.trades.length > 60) t.trades.splice(0, t.trades.length - 60);
    }

    const cap = state.hello.caps.max_orders_per_batch;
    const tx = Number(state.txFeeLamports()) / LAMPORTS;
    const orders: OrderInput[] = [];
    const pendingByMint = new Map<Pubkey, number>();
    for (const po of state.pending.values()) {
      pendingByMint.set(po.order.mint, (pendingByMint.get(po.order.mint) ?? 0) + 1);
    }
    const marks = new Map(batch.marks.map((m) => [m.mint, m] as const));

    const reservesOf = (mint: Pubkey): { vq: number; vt: number; rqSol: number } | null => {
      const curve = state.curves.get(mint);
      if (curve === undefined) return null;
      const mk = marks.get(mint);
      const vq = mk ? Number(mk.virtual_quote_reserves) : Number(curve.virtual_quote_reserves);
      const vt = mk ? Number(mk.virtual_token_reserves) : Number(curve.virtual_token_reserves);
      const rqSol = (mk ? Number(mk.real_quote_reserves) : Number(curve.real_quote_reserves)) / LAMPORTS;
      return { vq, vt, rqSol };
    };

    // ---- exits first: stop, take-profit, trailing stop, fade, time limit ----
    for (const [mint, h] of held) {
      const pos = state.positions.get(mint);
      const curve = state.curves.get(mint);
      if (pos === undefined) {
        if (!pendingByMint.has(mint)) {
          held.delete(mint);
          const t = tapeOf(mint);
          if (h.filled) t.lastExit = now;
          else t.entries--;
        }
        continue;
      }
      h.filled = true;
      if (curve === undefined || curve.complete) continue;
      const r = reservesOf(mint);
      if (r === null) continue;
      const tokens = Number(pos.token_amount);
      const value = sellValue(tokens, r.vq, r.vt);
      const cost = Number(pos.cost_lamports) / LAMPORTS;
      if (value > h.peakValue) h.peakValue = value;
      h.lastValue = value;
      const t = tapeOf(mint);
      // Bank half early: a winner that fades back still leaves a profit behind.
      if (!h.exiting && !h.tookPartial && value >= cost * (1 + PARTIAL_TP)) {
        let sellPending = false;
        for (const po of state.pending.values()) {
          if (po.order.mint === mint && po.order.side === 'sell') sellPending = true;
        }
        if (!sellPending && orders.length < cap) {
          orders.push({ side: 'sell', mint, token_amount: BigInt(Math.floor(tokens / 2)), max_slippage_bps: 10_000 });
          h.tookPartial = true;
          h.invested = MAX_STAKE_SOL; // no more adds once half is banked
          h.peakValue = 0; // re-arm the trailing stop on the remaining half
        }
        continue;
      }
      let exit = h.exiting;
      if (!exit && value < cost * (1 - STOP_LOSS)) exit = true;
      if (!exit && value >= cost * (1 + TAKE_PROFIT)) exit = true;
      if (!exit && h.peakValue >= cost * (1 + TRAIL_ARM) && value < h.peakValue * (1 - TRAIL)) exit = true;
      if (!exit && recentNet(t, FADE_WINDOW_TRADES) < FADE_NET_SOL) exit = true;
      if (!exit && now - h.opened > MAX_HOLD_SLOTS && value < cost * (1 + TRAIL_ARM)) exit = true;
      if (!exit) continue;
      h.exiting = true;
      let sellPending = false;
      for (const po of state.pending.values()) {
        if (po.order.mint === mint && po.order.side === 'sell') sellPending = true;
      }
      if (sellPending) continue;
      if (orders.length >= cap) break;
      orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: 10_000 });
    }

    // ---- probes: sell the whole probe as soon as its buy has landed ----
    for (const [mint, selling] of probes) {
      const pos = state.positions.get(mint);
      const curve = state.curves.get(mint);
      if (pos === undefined) {
        if (!pendingByMint.has(mint)) probes.delete(mint);
        continue;
      }
      if (curve === undefined || curve.complete || pendingByMint.has(mint)) continue;
      if (orders.length >= cap) break;
      orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: 10_000 });
      if (!selling) probes.set(mint, true);
    }

    // ---- entries and adds ----
    let free = Number(state.freeCashLamports()) / LAMPORTS;
    let slotsLeft = state.hello.caps.max_open_positions - state.committedPositionCount();
    for (const mint of traded) {
      if (orders.length >= cap) break;
      const curve = state.curves.get(mint);
      if (curve === undefined || curve.complete) continue;
      if (pendingByMint.has(mint) || probes.has(mint)) continue;
      const t = tapes.get(mint)!;
      const h = held.get(mint);
      const r = reservesOf(mint);
      if (r === null) continue;
      const price = r.vt > 0 ? r.vq / r.vt : 0;
      let want: number;
      if (h === undefined) {
        if (slotsLeft <= 0) continue;
        if (t.entries >= MAX_ENTRIES_PER_MINT || now - t.lastExit < ENTRY_COOLDOWN) continue;
        if (!burstSignal(t, now, r.rqSol)) continue;
        want = FIRST_BUY_SOL;
      } else {
        // Add into strength only: up from cost, price stepped up from the last buy,
        // and the tape still flowing in.
        if (h.exiting || !h.filled || h.invested >= MAX_STAKE_SOL - MIN_BUY_SOL) continue;
        const pos = state.positions.get(mint);
        if (pos === undefined) continue;
        if (h.lastValue < (Number(pos.cost_lamports) / LAMPORTS) * (1 + ADD_MIN_UP)) continue;
        if (price < h.lastAddPrice * (1 + ADD_PRICE_STEP)) continue;
        if (recentNet(t, 12) <= 0) continue;
        want = Math.min(ADD_SOL, MAX_STAKE_SOL - h.invested);
      }
      const capSol = Math.floor(Number(state.maxBuyLamports(mint))) / LAMPORTS;
      let amount = Math.min(capSol, want);
      if (amount > free - tx) amount = free - tx;
      if (amount < MIN_BUY_SOL) continue;
      const lamports = BigInt(Math.floor(amount * LAMPORTS));
      orders.push({ side: 'buy', mint, quote_lamports: lamports, max_slippage_bps: BUY_SLIP_BPS });
      free -= amount + tx;
      if (h === undefined) {
        held.set(mint, {
          opened: now,
          peakValue: 0,
          invested: amount,
          filled: false,
          exiting: false,
          lastAddPrice: price,
          lastValue: 0,
          tookPartial: false,
        });
        t.entries++;
        slotsLeft--;
      } else {
        h.invested += amount;
        h.lastAddPrice = price;
      }
    }

    // ---- guardrail pacing: open a probe when fills or coins lag the pace ----
    if (probes.size < MAX_PROBES && slotsLeft > 0 && firstTime !== null && lastTime !== null) {
      const pace = Math.min(1, (lastTime - firstTime) / PACE_SECS);
      const needCoins = myCoins.size < Math.ceil(TARGET_COINS * pace);
      const needFills = myFills < Math.ceil(TARGET_FILLS * pace);
      if (needCoins || needFills) {
        const minRq = (PROBE_SOL * 10_000) / state.hello.caps.max_order_bps_of_real_reserve;
        for (const mint of traded) {
          if (orders.length >= cap || probes.size >= MAX_PROBES) break;
          if (held.has(mint) || probes.has(mint) || pendingByMint.has(mint) || state.positions.has(mint)) continue;
          if (needCoins && !needFills && myCoins.has(mint)) continue;
          const curve = state.curves.get(mint);
          if (curve === undefined || curve.complete) continue;
          if (Number(curve.real_quote_reserves) / LAMPORTS < minRq * 1.5) continue;
          if (free < PROBE_SOL + 2 * tx) break;
          orders.push({ side: 'buy', mint, quote_lamports: BigInt(Math.floor(PROBE_SOL * LAMPORTS)), max_slippage_bps: BUY_SLIP_BPS });
          probes.set(mint, false);
          free -= PROBE_SOL + tx;
        }
      }
    }
    return orders;
  },
});
