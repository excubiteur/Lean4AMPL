import AMPL
open AMPL

model multmip3 where
  unit ton;
  unit USD;

  set ORIG;
  set DEST;
  set PROD;

  param supply {ORIG, PROD} [ton] >= 0;
  param demand {DEST, PROD} [ton] >= 0;
  check {p in PROD}: sum {i in ORIG} supply[i,p] = sum {j in DEST} demand[j,p];

  param limit {ORIG, DEST} [ton] >= 0;
  param minload [ton] >= 0;
  param maxserve integer > 0;
  param vcost {ORIG, DEST, PROD} [USD/ton] >= 0;
  param fcost {ORIG, DEST} [USD] >= 0;

  var Trans {ORIG, DEST, PROD} [ton] >= 0;
  var Use {ORIG, DEST} binary;

  minimize Total_Cost [USD]:
    sum {i in ORIG, j in DEST, p in PROD} vcost[i,j,p] * Trans[i,j,p]
    + sum {i in ORIG, j in DEST} fcost[i,j] * Use[i,j];

  subject to Supply {i in ORIG, p in PROD}:
    sum {j in DEST} Trans[i,j,p] = supply[i,p];
  subject to Demand {j in DEST, p in PROD}:
    sum {i in ORIG} Trans[i,j,p] = demand[j,p];
  subject to Multi {i in ORIG, j in DEST}:
    sum {p in PROD} Trans[i,j,p] <= limit[i,j] * Use[i,j];
  subject to Min_Ship {i in ORIG, j in DEST}:
    sum {p in PROD} Trans[i,j,p] >= minload * Use[i,j];
  subject to Max_Serve {i in ORIG}:
    sum {j in DEST} Use[i,j] <= maxserve;

def main : IO Unit := do
  let sol ← solve multmip3 (← Data.load "data/multmip3.dat")
  IO.println s!"multmip3 {sol.objective} (reference 235625)"
