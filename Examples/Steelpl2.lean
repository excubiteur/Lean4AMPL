import AMPL
open AMPL

model steelpl2 where
  unit ton;
  unit h;
  unit USD;

  set PROD;
  param T integer > 0;

  param rate {PROD} [ton/h] > 0;
  param inv0 {PROD} [ton] >= 0;
  param commit {PROD, 1..T} [ton] >= 0;
  param market {PROD, 1..T} [ton] >= 0;

  param avail_min {1..T} [h] >= 0;
  param avail_max {t in 1..T} [h] >= avail_min[t];
  param time_penalty {1..T} [USD/h] > 0;

  param prodcost {PROD} [USD/ton] >= 0;
  param invcost {PROD} [USD/ton] >= 0;
  param revenue {PROD, 1..T} [USD/ton] >= 0;

  var Make {PROD, 1..T} [ton] >= 0;
  var Inv {PROD, 0..T} [ton] >= 0;
  var Sell {p in PROD, t in 1..T} [ton] >= commit[p,t], <= market[p,t];
  var Use {1..T} [h] >= 0;

  maximize Total_Profit [USD]:
    sum {p in PROD, t in 1..T}
      (revenue[p,t] * Sell[p,t] - prodcost[p] * Make[p,t] - invcost[p] * Inv[p,t])
    - sum {t in 1..T}
      <<avail_min[t], avail_max[t]; 0, time_penalty[t], 100000 [USD/h]>> Use[t];

  subject to Time {t in 1..T}:
    sum {p in PROD} (1 / rate[p]) * Make[p,t] = Use[t];
  subject to Init_Inv {p in PROD}:
    Inv[p,0] = inv0[p];
  subject to Balance {p in PROD, t in 1..T}:
    Make[p,t] + Inv[p,t-1] = Sell[p,t] + Inv[p,t];

def main : IO Unit := do
  let sol ← solve steelpl2 (← Data.load "data/steelpl2.dat")
  IO.println s!"steelpl2 {sol.objective} (reference -1576814.857143)"
  for t in ["1", "2", "3", "4"] do
    IO.println s!"  week {t}: {sol.value "Use" [t]} hours"
