import type { Bar, BarsState, Batch, OrderInput } from './vendor/makefun-bars.ts';
import { runBars } from './vendor/makefun-bars.ts';

const MS_PER_15M = 900_000;
const MS_PER_1M = 60_000;

const WINDOW_1M_MAX = 180;
const ER_LOOKBACK = 60;
const Z_LOOKBACK = 90;

const EMA_1M_FAST = 20;
const EMA_1M_SLOW = 60;
const EARLY_MIN_BARS = 45;
const EARLY_ENTER_HYST = 0.0015; // 15 bps
const MIN_ER_EARLY = 0.32;

const EMA_15M_FAST = 4;
const EMA_15M_SLOW = 12;
const ATR_15M_PERIOD = 14;
const MIN_15M_BARS = 12;

const TREND_ENTER_HYST = 0.0010; // 10 bps
const TREND_HOLD_HYST = 0.0005;  // 5 bps
const TREND_EXIT_HYST = 0.0010;  // 10 bps
const MIN_ER_15M = 0.22;

const ATR_FLOOR_PCT = 0.0010;    // 10 bps floor
const TRAIL_MIN_PCT = 0.015;     // 1.5%
const TRAIL_MAX_PCT = 0.035;     // 3.5%
const TRAIL_ATR_MULT = 3.2;
const HARD_STOP_PCT = 0.022;     // 2.2%
const DRAWDOWN_BREAKER_NUM = 92n;
const DRAWDOWN_BREAKER_DEN = 100n;

const COOLDOWN_NORMAL = 20;
const COOLDOWN_STOP = 45;
const COOLDOWN_BREAKER = 60;

const REV_MAX_ER = 0.28;
const REV_MIN_RANGE_PCT = 0.008; // 0.8%
const REV_MAX_RANGE_PCT = 0.030; // 3.0%
const REV_MIN_STDEV_PCT = 0.0012; // 12 bps
const REV_STDEV_FLOOR_PCT = 0.0005; // 5 bps floor
const REV_EMA_FLOOR_MULT = 0.995; // within 50 bps of slow EMA
const REV_MIN_RET60 = -0.015;    // -1.5% 60m return floor
const REV_Z_ENTRY = -2.1;
const REV_Z_EXIT = 0.45;
const REV_PROFIT_PCT = 0.010;    // +1.0%
const REV_STOP_PCT = 0.010;      // -1.0%
const REV_MAX_HOLD = 60;

const BUFFER_NORMAL_BPS = 45n;
const BUFFER_BEAR_EXIT_BPS = 75n;
const BUFFER_PROTECTIVE_BPS = 200n;

const MAX_STAGE_IMPACT_BPS = 80n;
const MAX_STAGE2_ATTEMPTS = 4;
const FALLBACK_TRIGGER_BARS = 1415;
const FALLBACK_MAX_BARS = 1430;
const NO_NEW_ENTRY_BARS = 1437;
const FALLBACK_HOLD_BARS = 5;
const FALLBACK_NOTIONAL = 2_000_000n; // $2.00 USDC

type EntryMode = 'none' | 'trend' | 'reversion' | 'fallback';

interface OhlcBar {
  readonly o: number;
  readonly h: number;
  readonly l: number;
  readonly c: number;
}

interface Bucket15m {
  bucketId: number;
  o: number;
  h: number;
  l: number;
  c: number;
}

interface IndicatorsSnapshot {
  readonly bars1mCount: number;
  readonly bars15mCount: number;
  readonly openUsd: number;
  readonly closeUsd: number;
  readonly prevCloseUsd: number | null;
  readonly ret60: number;
  readonly ema1mFast: number;
  readonly prevEma1mFast: number;
  readonly ema1mSlow: number;
  readonly committedEma15mFast: number | null;
  readonly liveEma15mFast: number | null;
  readonly prevLiveEma15mFast: number | null;
  readonly liveEma15mSlow: number | null;
  readonly atr15m: number | null;
  readonly er60: number;
  readonly z90: number;
  readonly range90Pct: number;
  readonly stdev90Pct: number;
}

function clamp(value: number, min: number, max: number): number {
  if (!Number.isFinite(value)) return min;
  return value < min ? min : value > max ? max : value;
}

function minBigInt(a: bigint, b: bigint): bigint {
  return a < b ? a : b;
}

function toUsdPrice(rawPrice: string, priceScale: number): number {
  return Number(BigInt(rawPrice)) / 10 ** priceScale;
}

function avgCostUsd(
  costQuoteUnits: bigint,
  qtyUnits: bigint,
  quoteScale: number,
  qtyScale: number,
): number {
  if (qtyUnits <= 0n || costQuoteUnits <= 0n) return 0;
  const quote = Number(costQuoteUnits) / 10 ** quoteScale;
  const qty = Number(qtyUnits) / 10 ** qtyScale;
  if (!Number.isFinite(quote) || !Number.isFinite(qty) || qty <= 0) return 0;
  return quote / qty;
}

function computeEfficiencyRatio(bars: readonly OhlcBar[], lookback: number): number {
  const n = bars.length;
  if (n < 2) return 0;
  const start = Math.max(0, n - 1 - lookback);
  const net = Math.abs(bars[n - 1]!.c - bars[start]!.c);
  let path = 0;
  for (let i = start + 1; i < n; i++) {
    path += Math.abs(bars[i]!.c - bars[i - 1]!.c);
  }
  if (!Number.isFinite(path) || path <= 1e-12) return 0;
  return clamp(net / path, 0, 1);
}

function computeReturn(bars: readonly OhlcBar[], lookback: number): number {
  const n = bars.length;
  if (n < 2) return 0;
  const start = Math.max(0, n - 1 - lookback);
  const base = bars[start]!.c;
  if (!Number.isFinite(base) || base <= 0) return 0;
  return (bars[n - 1]!.c - base) / base;
}

function computeWindowStats(
  bars: readonly OhlcBar[],
  lookback: number,
): { mean: number; stdev: number; rangePct: number; stdevPct: number; z: number } {
  const n = bars.length;
  if (n < lookback) {
    return { mean: 0, stdev: 0, rangePct: 0, stdevPct: 0, z: 0 };
  }
  const start = n - lookback;
  let sum = 0;
  let hi = -Infinity;
  let lo = Infinity;
  for (let i = start; i < n; i++) {
    const c = bars[i]!.c;
    sum += c;
    if (c > hi) hi = c;
    if (c < lo) lo = c;
  }
  const mean = sum / lookback;
  if (!Number.isFinite(mean) || mean <= 0) {
    return { mean: 0, stdev: 0, rangePct: 0, stdevPct: 0, z: 0 };
  }
  let sqSum = 0;
  for (let i = start; i < n; i++) {
    const d = bars[i]!.c - mean;
    sqSum += d * d;
  }
  const stdev = Math.sqrt(sqSum / lookback);
  const rangePct = (hi - lo) / mean;
  const stdevPct = stdev / mean;
  const floorStdev = mean * REV_STDEV_FLOOR_PCT;
  const z = stdev >= floorStdev ? (bars[n - 1]!.c - mean) / stdev : 0;
  return { mean, stdev, rangePct, stdevPct, z };
}

class MarketTracker {
  private readonly priceScale: number;
  private readonly bars1m: OhlcBar[] = [];
  private bars1mTotal = 0;

  private ema1mFast = 0;
  private prevEma1mFast = 0;
  private ema1mSlow = 0;

  private currentBucket: Bucket15m | null = null;
  private bars15mCount = 0;
  private prev15mClose: number | null = null;
  private ema15mFast: number | null = null;
  private ema15mSlow: number | null = null;
  private prevLiveEma15mFast: number | null = null;
  private atr15m: number | null = null;
  private tr15mWarmSum = 0;

  constructor(priceScale: number) {
    this.priceScale = priceScale;
  }

  ingestBar(bar: Bar): IndicatorsSnapshot | null {
    const o = toUsdPrice(bar.o, this.priceScale);
    const h = toUsdPrice(bar.h, this.priceScale);
    const l = toUsdPrice(bar.l, this.priceScale);
    const c = toUsdPrice(bar.c, this.priceScale);
    if (!Number.isFinite(o) || !Number.isFinite(h) || !Number.isFinite(l) || !Number.isFinite(c) || c <= 0) {
      return null;
    }

    const prevCloseUsd = this.bars1m.length > 0 ? this.bars1m[this.bars1m.length - 1]!.c : null;
    this.bars1m.push({ o, h, l, c });
    if (this.bars1m.length > WINDOW_1M_MAX) this.bars1m.shift();
    this.bars1mTotal += 1;

    // Expanding-window EMA smoothly transitions into fixed-period EMA
    this.prevEma1mFast = this.bars1mTotal === 1 ? c : this.ema1mFast;
    const kFast1m = 2 / (Math.min(this.bars1mTotal, EMA_1M_FAST) + 1);
    const kSlow1m = 2 / (Math.min(this.bars1mTotal, EMA_1M_SLOW) + 1);
    this.ema1mFast = this.bars1mTotal === 1 ? c : c * kFast1m + this.ema1mFast * (1 - kFast1m);
    this.ema1mSlow = this.bars1mTotal === 1 ? c : c * kSlow1m + this.ema1mSlow * (1 - kSlow1m);

    this.update15mResampler(bar.t, o, h, l, c);

    // Provisional live 15m EMAs evaluate the forming 15m close against committed closed-bar EMAs
    let liveEma15mFast: number | null = null;
    let liveEma15mSlow: number | null = null;
    if (
      this.bars15mCount >= MIN_15M_BARS &&
      this.ema15mFast !== null &&
      this.ema15mSlow !== null &&
      this.currentBucket !== null
    ) {
      const kFast15m = 2 / (EMA_15M_FAST + 1);
      const kSlow15m = 2 / (EMA_15M_SLOW + 1);
      liveEma15mFast = this.currentBucket.c * kFast15m + this.ema15mFast * (1 - kFast15m);
      liveEma15mSlow = this.currentBucket.c * kSlow15m + this.ema15mSlow * (1 - kSlow15m);
    }

    const prevLive = this.prevLiveEma15mFast;
    this.prevLiveEma15mFast = liveEma15mFast;

    const erLookback = this.bars1m.length > ER_LOOKBACK ? ER_LOOKBACK : Math.max(1, this.bars1m.length - 1);
    const er60 = computeEfficiencyRatio(this.bars1m, erLookback);
    const ret60 = computeReturn(this.bars1m, ER_LOOKBACK);
    const stats90 = computeWindowStats(this.bars1m, Z_LOOKBACK);

    return {
      bars1mCount: this.bars1mTotal,
      bars15mCount: this.bars15mCount,
      openUsd: o,
      closeUsd: c,
      prevCloseUsd,
      ret60,
      ema1mFast: this.ema1mFast,
      prevEma1mFast: this.prevEma1mFast,
      ema1mSlow: this.ema1mSlow,
      committedEma15mFast: this.ema15mFast,
      liveEma15mFast,
      prevLiveEma15mFast: prevLive,
      liveEma15mSlow,
      atr15m: this.atr15m,
      er60,
      z90: stats90.z,
      range90Pct: stats90.rangePct,
      stdev90Pct: stats90.stdevPct,
    };
  }

  private update15mResampler(tMs: number, o: number, h: number, l: number, c: number): void {
    const bucketId = Math.floor(tMs / MS_PER_15M);
    if (this.currentBucket === null) {
      this.currentBucket = { bucketId, o, h, l, c };
      return;
    }
    if (bucketId === this.currentBucket.bucketId) {
      if (h > this.currentBucket.h) this.currentBucket.h = h;
      if (l < this.currentBucket.l) this.currentBucket.l = l;
      this.currentBucket.c = c;
      return;
    }
    // Commit completed 15m bar before starting the new bucket
    this.commitClosed15mBar(this.currentBucket);
    this.currentBucket = { bucketId, o, h, l, c };
  }

  private commitClosed15mBar(bar15m: Bucket15m): void {
    this.bars15mCount += 1;
    const tr =
      this.prev15mClose === null
        ? bar15m.h - bar15m.l
        : Math.max(
            bar15m.h - bar15m.l,
            Math.abs(bar15m.h - this.prev15mClose),
            Math.abs(bar15m.l - this.prev15mClose),
          );
    this.prev15mClose = bar15m.c;

    const kFast = 2 / (Math.min(this.bars15mCount, EMA_15M_FAST) + 1);
    const kSlow = 2 / (Math.min(this.bars15mCount, EMA_15M_SLOW) + 1);
    this.ema15mFast =
      this.ema15mFast === null ? bar15m.c : bar15m.c * kFast + this.ema15mFast * (1 - kFast);
    this.ema15mSlow =
      this.ema15mSlow === null ? bar15m.c : bar15m.c * kSlow + this.ema15mSlow * (1 - kSlow);

    if (this.bars15mCount <= ATR_15M_PERIOD) {
      this.tr15mWarmSum += tr;
      this.atr15m = this.tr15mWarmSum / this.bars15mCount;
    } else if (this.atr15m !== null) {
      this.atr15m = (this.atr15m * (ATR_15M_PERIOD - 1) + tr) / ATR_15M_PERIOD;
    }
  }
}

interface TrendSignals {
  readonly bullishEnter: boolean;
  readonly bullishHold: boolean;
  readonly bearishExit: boolean;
  readonly trailStopPct: number;
}

function evaluateTrend(ind: IndicatorsSnapshot): TrendSignals {
  const atrPct =
    ind.atr15m !== null && ind.closeUsd > 0
      ? Math.max(ind.atr15m / ind.closeUsd, ATR_FLOOR_PCT)
      : 0.0030;
  const trailStopPct = clamp(Math.max(TRAIL_ATR_MULT * atrPct, TRAIL_MIN_PCT), TRAIL_MIN_PCT, TRAIL_MAX_PCT);

  if (
    ind.bars15mCount >= MIN_15M_BARS &&
    ind.committedEma15mFast !== null &&
    ind.liveEma15mFast !== null &&
    ind.liveEma15mSlow !== null
  ) {
    const risingFast =
      ind.liveEma15mFast > ind.committedEma15mFast &&
      (ind.prevLiveEma15mFast === null || ind.liveEma15mFast >= ind.prevLiveEma15mFast);
    const bullishEnter =
      ind.liveEma15mFast > ind.liveEma15mSlow * (1 + TREND_ENTER_HYST) &&
      ind.closeUsd > ind.liveEma15mSlow &&
      ind.er60 >= MIN_ER_15M &&
      risingFast;
    const bullishHold =
      ind.liveEma15mFast > ind.liveEma15mSlow * (1 + TREND_HOLD_HYST) &&
      ind.closeUsd > ind.liveEma15mSlow;
    const bearishExit = ind.liveEma15mFast < ind.liveEma15mSlow * (1 - TREND_EXIT_HYST);
    return { bullishEnter, bullishHold, bearishExit, trailStopPct };
  }

  if (ind.bars1mCount >= EARLY_MIN_BARS) {
    const risingFast = ind.ema1mFast > ind.prevEma1mFast;
    const bullishEnter =
      ind.ema1mFast > ind.ema1mSlow * (1 + EARLY_ENTER_HYST) &&
      ind.closeUsd > ind.ema1mSlow &&
      ind.er60 >= MIN_ER_EARLY &&
      risingFast;
    const bullishHold =
      ind.ema1mFast > ind.ema1mSlow * (1 + TREND_HOLD_HYST) &&
      ind.closeUsd > ind.ema1mSlow;
    const bearishExit = ind.ema1mFast < ind.ema1mSlow * (1 - TREND_EXIT_HYST);
    return { bullishEnter, bullishHold, bearishExit, trailStopPct };
  }

  return { bullishEnter: false, bullishHold: false, bearishExit: false, trailStopPct };
}

function evaluateReversionEntry(ind: IndicatorsSnapshot): boolean {
  if (ind.bars1mCount < Z_LOOKBACK || ind.prevCloseUsd === null) return false;
  if (ind.er60 >= REV_MAX_ER) return false;
  if (
    ind.range90Pct < REV_MIN_RANGE_PCT ||
    ind.range90Pct > REV_MAX_RANGE_PCT ||
    ind.stdev90Pct < REV_MIN_STDEV_PCT
  ) {
    return false;
  }

  // Gate against dead-cat bounces inside steep crashes
  if (ind.liveEma15mFast !== null && ind.liveEma15mSlow !== null) {
    const nearSlow = ind.liveEma15mFast >= ind.liveEma15mSlow * REV_EMA_FLOOR_MULT;
    if (!nearSlow && ind.ret60 <= REV_MIN_RET60) return false;
  } else {
    const nearSlow1m = ind.ema1mFast >= ind.ema1mSlow * REV_EMA_FLOOR_MULT;
    if (!nearSlow1m && ind.ret60 <= REV_MIN_RET60) return false;
  }

  const bullishBar = ind.closeUsd > ind.prevCloseUsd && ind.closeUsd >= ind.openUsd;
  return ind.z90 <= REV_Z_ENTRY && bullishBar;
}

function computeSlippageBps(
  state: BarsState,
  symbol: string,
  quoteAmount: bigint,
  bufferBps: bigint,
): number {
  const imp = state.impactBps(symbol, quoteAmount) ?? 20n;
  const baseSlip = BigInt(state.hello.fees.slippage_bps);
  const raw = Number(imp + baseSlip + bufferBps);
  if (!Number.isFinite(raw)) return 100;
  return Math.max(35, Math.min(250, Math.round(raw)));
}

function capNotionalByImpact(
  state: BarsState,
  symbol: string,
  desiredNotional: bigint,
  maxImpactBps: bigint,
): bigint {
  if (desiredNotional <= 0n) return 0n;
  const imp = state.impactBps(symbol, desiredNotional);
  if (imp === null) return 0n;
  if (imp <= maxImpactBps) return desiredNotional;
  return (desiredNotional * maxImpactBps) / (imp + 1n);
}

function buildBuyOrder(
  state: BarsState,
  symbol: string,
  desiredNotional: bigint,
  bufferBps: bigint = BUFFER_NORMAL_BPS,
): OrderInput | null {
  if (desiredNotional <= 0n || state.cash <= 0n) return null;
  const minNotional = BigInt(state.hello.fees.min_notional_quote_units);
  const room = state.weightRoom(symbol);
  const cap = minBigInt(state.cash, room);
  const notional = minBigInt(desiredNotional, cap);
  if (notional < minNotional || notional <= 0n) return null;
  return {
    side: 'buy',
    symbol,
    notional_quote_units: notional,
    max_slippage_bps: computeSlippageBps(state, symbol, notional, bufferBps),
  };
}

function buildSellOrder(
  state: BarsState,
  symbol: string,
  qty: bigint,
  bufferBps: bigint,
): OrderInput | null {
  if (qty <= 0n) return null;
  const estQuote = state.value(symbol, qty);
  return {
    side: 'sell',
    symbol,
    qty,
    max_slippage_bps: computeSlippageBps(state, symbol, estQuote, bufferBps),
  };
}

class StrategyEngine {
  private readonly symbol: string;
  private readonly quoteScale: number;
  private readonly qtyScale: number;
  private readonly tracker: MarketTracker;

  private scoredBars = 0;
  private firstScoredMs: number | null = null;
  private botFilledTrades = 0;

  private breakerAnchorEquity: bigint;
  private cooldown = 0;

  private entryMode: EntryMode = 'none';
  private trendStage: 0 | 1 | 2 = 0;
  private stage2Attempts = 0;
  private peakPriceSinceEntry = 0;
  private reversionHoldBars = 0;
  private fallbackHoldBars = 0;
  private fallbackDone = false;

  constructor(state: BarsState) {
    const primary = state.hello.symbols[0];
    if (primary === undefined) {
      throw new Error('Universe has no symbols');
    }
    this.symbol = primary.symbol;
    this.quoteScale = state.hello.capital.quote_scale;
    this.qtyScale = primary.qty_scale;
    this.tracker = new MarketTracker(primary.price_scale);
    this.breakerAnchorEquity = BigInt(state.hello.capital.quote_units);
  }

  onBatch(state: BarsState, batch: Batch): OrderInput[] {
    for (const fill of batch.fills) {
      if (fill.status === 'filled' && !fill.client_id.startsWith('_')) {
        this.botFilledTrades += 1;
      }
    }

    const bar = batch.bars.find((b) => b.symbol === this.symbol);
    const ind = bar !== undefined ? this.tracker.ingestBar(bar) : null;

    if (state.warmingUp) {
      return [];
    }

    this.scoredBars += 1;
    if (this.firstScoredMs === null) {
      this.firstScoredMs = batch.t;
    }
    if (state.equity > this.breakerAnchorEquity) {
      this.breakerAnchorEquity = state.equity;
    }

    if (this.cooldown > 0) {
      this.cooldown -= 1;
    }

    if (ind === null) {
      return [];
    }

    const elapsedMinutes = Math.floor((batch.t - this.firstScoredMs) / MS_PER_1M);
    const progressBars = Math.max(this.scoredBars, elapsedMinutes);

    const pos = state.positions.get(this.symbol);
    const qty = pos?.qty ?? 0n;
    const isFlat = qty <= 0n;

    if (isFlat && this.entryMode !== 'none') {
      this.resetPositionState();
    }

    const trend = evaluateTrend(ind);

    if (!isFlat && pos !== undefined) {
      return this.manageOpenPosition(state, pos.qty, pos.cost, ind, trend, progressBars);
    }

    return this.evaluateEntry(state, ind, trend, progressBars);
  }

  private resetPositionState(): void {
    this.entryMode = 'none';
    this.trendStage = 0;
    this.stage2Attempts = 0;
    this.peakPriceSinceEntry = 0;
    this.reversionHoldBars = 0;
    this.fallbackHoldBars = 0;
  }

  private exitToFlat(
    state: BarsState,
    qty: bigint,
    bufferBps: bigint,
    cooldownBars: number,
  ): OrderInput[] {
    const order = buildSellOrder(state, this.symbol, qty, bufferBps);
    if (order === null) return [];
    this.cooldown = Math.max(this.cooldown, cooldownBars);
    if (this.entryMode === 'fallback') {
      this.fallbackDone = true;
    }
    return [order];
  }

  private manageOpenPosition(
    state: BarsState,
    qty: bigint,
    cost: bigint,
    ind: IndicatorsSnapshot,
    trend: TrendSignals,
    progressBars: number,
  ): OrderInput[] {
    const costUsd = avgCostUsd(cost, qty, this.quoteScale, this.qtyScale);
    if (ind.closeUsd > this.peakPriceSinceEntry) {
      this.peakPriceSinceEntry = ind.closeUsd;
    }

    if (this.entryMode === 'fallback') {
      this.fallbackHoldBars += 1;
      if (this.fallbackHoldBars >= FALLBACK_HOLD_BARS) {
        return this.exitToFlat(state, qty, BUFFER_NORMAL_BPS, 0);
      }
      return [];
    }

    // Portfolio drawdown circuit breaker (8% below anchor equity)
    if (
      this.breakerAnchorEquity > 0n &&
      state.equity * DRAWDOWN_BREAKER_DEN <= this.breakerAnchorEquity * DRAWDOWN_BREAKER_NUM
    ) {
      this.breakerAnchorEquity = state.equity;
      return this.exitToFlat(state, qty, BUFFER_PROTECTIVE_BPS, COOLDOWN_BREAKER);
    }

    if (this.entryMode === 'reversion') {
      if (trend.bullishEnter) {
        // Seamless handoff to trend engine without paying an extra exit/re-entry round trip
        this.entryMode = 'trend';
        this.trendStage = 1;
        this.stage2Attempts = 0;
      } else {
        this.reversionHoldBars += 1;
        if (costUsd > 0 && ind.closeUsd <= costUsd * (1 - REV_STOP_PCT)) {
          return this.exitToFlat(state, qty, BUFFER_PROTECTIVE_BPS, 30);
        }
        if (costUsd > 0 && ind.closeUsd >= costUsd * (1 + REV_PROFIT_PCT)) {
          return this.exitToFlat(state, qty, BUFFER_NORMAL_BPS, 10);
        }
        if (ind.z90 >= REV_Z_EXIT) {
          return this.exitToFlat(state, qty, BUFFER_NORMAL_BPS, 10);
        }
        if (this.reversionHoldBars >= REV_MAX_HOLD) {
          return this.exitToFlat(state, qty, BUFFER_NORMAL_BPS, 15);
        }
        return [];
      }
    }

    // Trend position management
    if (costUsd > 0 && ind.closeUsd <= costUsd * (1 - HARD_STOP_PCT)) {
      return this.exitToFlat(state, qty, BUFFER_PROTECTIVE_BPS, COOLDOWN_STOP);
    }
    if (
      this.peakPriceSinceEntry > 0 &&
      ind.closeUsd < this.peakPriceSinceEntry * (1 - trend.trailStopPct)
    ) {
      const stopCooldown = costUsd > 0 && ind.closeUsd <= costUsd ? COOLDOWN_STOP : COOLDOWN_NORMAL;
      return this.exitToFlat(state, qty, BUFFER_PROTECTIVE_BPS, stopCooldown);
    }
    if (trend.bearishExit) {
      return this.exitToFlat(state, qty, BUFFER_BEAR_EXIT_BPS, COOLDOWN_NORMAL);
    }

    // Complete Stage 2 of staged trend entry if holding Stage 1 and signal remains valid
    if (
      this.trendStage === 1 &&
      trend.bullishHold &&
      progressBars < NO_NEW_ENTRY_BARS
    ) {
      const minNotional = BigInt(state.hello.fees.min_notional_quote_units);
      const remaining = minBigInt(state.cash, state.weightRoom(this.symbol));
      if (remaining < minNotional) {
        this.trendStage = 2;
        return [];
      }
      const sized = capNotionalByImpact(state, this.symbol, remaining, MAX_STAGE_IMPACT_BPS);
      const order = buildBuyOrder(state, this.symbol, sized, BUFFER_NORMAL_BPS);
      if (order !== null) {
        this.stage2Attempts += 1;
        const leftAfter = remaining - sized;
        if (leftAfter < minNotional || this.stage2Attempts >= MAX_STAGE2_ATTEMPTS) {
          this.trendStage = 2;
        }
        return [order];
      }
    }

    return [];
  }

  private evaluateEntry(
    state: BarsState,
    ind: IndicatorsSnapshot,
    trend: TrendSignals,
    progressBars: number,
  ): OrderInput[] {
    if (progressBars >= NO_NEW_ENTRY_BARS) {
      return [];
    }

    // Late-window guardrail compliance if zero bot trades occurred
    if (
      !this.fallbackDone &&
      this.botFilledTrades === 0 &&
      progressBars >= FALLBACK_TRIGGER_BARS &&
      progressBars < FALLBACK_MAX_BARS
    ) {
      const fallbackOrder = buildBuyOrder(state, this.symbol, FALLBACK_NOTIONAL);
      if (fallbackOrder !== null) {
        this.entryMode = 'fallback';
        this.fallbackHoldBars = 0;
        this.peakPriceSinceEntry = ind.closeUsd;
        return [fallbackOrder];
      }
    }

    if (this.cooldown > 0) {
      return [];
    }

    // Primary Trend Engine: up to 50% cash Stage 1 entry (scaled for pool depth)
    if (trend.bullishEnter) {
      const halfCash = state.cash / 2n;
      const desired = capNotionalByImpact(state, this.symbol, halfCash, MAX_STAGE_IMPACT_BPS);
      const order = buildBuyOrder(state, this.symbol, desired);
      if (order !== null) {
        this.entryMode = 'trend';
        this.trendStage = 1;
        this.stage2Attempts = 0;
        this.peakPriceSinceEntry = ind.closeUsd;
        return [order];
      }
    }

    // Secondary Volatility-Gated Oversold Reversal: up to 50% cash (scaled for pool depth)
    if (evaluateReversionEntry(ind)) {
      const halfCash = state.cash / 2n;
      const desired = capNotionalByImpact(state, this.symbol, halfCash, MAX_STAGE_IMPACT_BPS);
      const order = buildBuyOrder(state, this.symbol, desired);
      if (order !== null) {
        this.entryMode = 'reversion';
        this.reversionHoldBars = 0;
        this.peakPriceSinceEntry = ind.closeUsd;
        return [order];
      }
    }

    return [];
  }
}

let engine: StrategyEngine | null = null;

await runBars({
  onHello(state) {
    engine = new StrategyEngine(state);
  },
  onBatch(state, batch) {
    if (engine === null) {
      engine = new StrategyEngine(state);
    }
    return engine.onBatch(state, batch);
  },
});
