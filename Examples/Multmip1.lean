import AMPL
open AMPL

model multmip1 where
  set ORIG;
  set DEST;
  set PROD;

  param supply {ORIG, PROD} >= 0;
  param demand {DEST, PROD} >= 0;
  check {p in PROD}: sum {i in ORIG} supply[i,p] = sum {j in DEST} demand[j,p];

  param limit {ORIG, DEST} >= 0;
  param vcost {ORIG, DEST, PROD} >= 0;
  param fcost {ORIG, DEST} >= 0;

  var Trans {ORIG, DEST, PROD} >= 0;
  var Use {ORIG, DEST} binary;

  minimize Total_Cost:
    sum {i in ORIG, j in DEST, p in PROD} vcost[i,j,p] * Trans[i,j,p]
    + sum {i in ORIG, j in DEST} fcost[i,j] * Use[i,j];

  subject to Supply {i in ORIG, p in PROD}:
    sum {j in DEST} Trans[i,j,p] = supply[i,p];
  subject to Demand {j in DEST, p in PROD}:
    sum {i in ORIG} Trans[i,j,p] = demand[j,p];
  subject to Multi {i in ORIG, j in DEST}:
    sum {p in PROD} Trans[i,j,p] <= limit[i,j] * Use[i,j];

def main : IO Unit := do
  let sol ← solve multmip1 (← Data.load "data/multmip1.dat")
  IO.println s!"multmip1 {sol.objective} (reference 229850)"
