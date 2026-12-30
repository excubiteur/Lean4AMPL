import AMPL
open AMPL

model sched where
  unit worker;
  unit USD;

  set SHIFTS;
  param Nsched integer > 0;
  set SCHEDS := 1..Nsched;
  set SHIFT_LIST {SCHEDS} within SHIFTS;

  param rate {SCHEDS} [USD/worker] >= 0;
  param required {SHIFTS} [worker] >= 0;

  var Work {SCHEDS} [worker] >= 0 integer;

  minimize Total_Cost [USD]: sum {j in SCHEDS} rate[j] * Work[j];

  subject to Shift_Needs {i in SHIFTS}:
    sum {j in SCHEDS : i in SHIFT_LIST[j]} Work[j] >= required[i];

def main : IO Unit := do
  let data ← Data.load "data/sched.dat"
  let lp ← solve sched data (relax := true)
  IO.println s!"sched LP relaxation {lp.objective} (reference 265.6)"
  let ip ← solve sched data
  IO.println s!"sched whole workers {ip.objective} (reference 266)"
