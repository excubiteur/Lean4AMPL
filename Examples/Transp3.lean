import AMPL
open AMPL

model transp3 where
  unit ton;
  unit USD;

  set ORIG;
  set DEST;
  set LINKS within {ORIG, DEST};

  param supply {ORIG} [ton];
  param demand {DEST} [ton];
  check: sum {i in ORIG} supply[i] = sum {j in DEST} demand[j];
  param cost {LINKS} [USD/ton];

  var Trans {LINKS} [ton] >= 0;

  minimize Total_Cost [USD]: sum {(i,j) in LINKS} cost[i,j] * Trans[i,j];

  subject to Supply {i in ORIG}: sum {(i,j) in LINKS} Trans[i,j] = supply[i];
  subject to Demand {j in DEST}: sum {(i,j) in LINKS} Trans[i,j] = demand[j];

def main : IO Unit := do
  let sol ← solve transp3 (← Data.load "data/transp3.dat")
  IO.println s!"transp3 {sol.objective} (reference 201700)"
