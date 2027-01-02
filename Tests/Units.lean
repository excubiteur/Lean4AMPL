import AMPL
open AMPL Lean Elab Command

/-! Unit checks. `#rejects` passes only if the command fails to type check. It
accepts any error, so each case follows an `#accepts` twin that differs only in
the defect. -/

elab "#rejects " c:command : command => do
  let saved ← get
  set { saved with messages := {} }
  elabCommand c
  let failed := (← get).messages.hasErrors
  set saved
  unless failed do throwError "expected this command to be rejected"

/-- Check a command and keep nothing it defines, so twins can share a name. -/
elab "#accepts " c:command : command => do
  let saved ← get
  set { saved with messages := {} }
  elabCommand c
  let after ← get
  if after.messages.hasErrors then
    set { after with messages := saved.messages ++ after.messages }
  else set saved

model accepted where
  unit ton;
  unit h;
  unit USD;
  unit SGD;
  set P;
  param rate {P} [ton/h] > 0;
  param price {P} [USD/ton] >= 0;
  param fee [USD] >= 0, default 10 [USD];
  param fx [SGD/USD] > 0;
  param hours [h] >= 0;
  param share {P} >= 0, <= 1;
  var Make {P} [ton] >= 0, <= 1000 [ton];
  param speed [ton/h] >= 0, default 0;
  check: speed * hours >= 0 [ton];
  check: hours * speed >= 0 [ton];
  check: speed * speed * hours * hours >= 0 [ton * ton];
  check: hours >= 0;
  check: fx * fee >= 0 [SGD];
  check: sum {p in P} share[p] <= 1;
  check: sum {p in P} share[p] + 1 >= 1;
  maximize Profit [USD]: sum {p in P} price[p] * Make[p] - fee;
  subject to Time: sum {p in P} (1 / rate[p]) * Make[p] <= hours;
  subject to Scaled {p in P}: 2 * Make[p] / 2 >= 0;
  subject to Right {p in P}: 0 <= Make[p] * 3;
  subject to Ratio {p in P}: Make[p] / (1 [ton]) >= 0;

-- numbers scale quantities, and units that cancel leave a plain number
model cancelling where
  unit ton; unit h;
  param a [ton] >= 0; param r [ton/h] > 0; param t [h] >= 0;
  var x [ton] >= a, <= (2 * a);
  check: a / (r * t) <= 1;
  check: a / r / t + 2 >= 1.5;
  check: (r * t) / a >= 0.25;
  check: a / 2 + 0.5 * a <= a * 2;
  check: 0.5 [h] * r - a * 0.5 >= 0 [ton];
  subject to Scale: x <= 2 * a;

-- a bare number is dimensionless, also on its own side of a relation
model constants where
  var x >= 0;
  subject to A: x <= 1;
  subject to B: x >= 2;
  subject to C: x <= 1.5;
  subject to D: 1 >= x;
  subject to E: x + 1 <= 3;
  subject to F: x >= -1;

-- the same per-member unit written in two orders
model commuted where
  set P; unit u {P};
  param a {p in P, q in P} [u[p] * u[q]];
  check {p in P, q in P}: a[p,q] >= a[q,p];
  check {p in P, q in P}: a[p,q] + a[q,p] >= 0;

-- but a different pair of members is a different unit
#rejects model m where
  set P; unit u {P};
  param a {p in P, q in P} [u[p] * u[q]];
  check {p in P, q in P}: a[p,q] >= a[p,p];

-- addition and comparison need one unit
#accepts model m where
  unit ton; unit h;
  param a [ton]; param b [ton];
  check: a + b >= 0;
#rejects model m where
  unit ton; unit h;
  param a [ton]; param b [h];
  check: a + b >= 0;

#accepts model m where
  unit USD;
  param a [USD]; param b [USD];
  check: a >= b;
#rejects model m where
  unit USD; unit SGD;
  param a [USD]; param b [SGD];
  check: a >= b;

-- a bare non-zero number has no unit
#accepts model m where
  unit ton;
  var x [ton] >= 1 [ton];
#rejects model m where
  unit ton;
  var x [ton] >= 1;

#accepts model m where
  unit ton;
  var x [ton];
  subject to C: x <= 5 [ton];
#rejects model m where
  unit ton;
  var x [ton];
  subject to C: x <= 5;

#accepts model m where
  unit ton; unit h;
  var x [ton]; param cap [ton];
  subject to C: x <= cap;
#rejects model m where
  unit ton; unit h;
  var x [ton]; param cap [h];
  subject to C: x <= cap;

#accepts model m where
  unit ton; unit h;
  var x [ton]; param cap [ton];
  subject to C: x <= 2 * cap;
#rejects model m where
  unit ton; unit h;
  var x [ton]; param cap [h];
  subject to C: x <= 2 * cap;

#accepts model m where
  unit USD;
  var x [USD];
  minimize Cost [USD]: x;
#rejects model m where
  unit ton; unit USD;
  var x [ton];
  minimize Cost [USD]: x;

#accepts model m where
  unit ton; unit h;
  param a {1..3} [ton]; param b {t in 1..3} [ton] >= a[t];
#rejects model m where
  unit ton; unit h;
  param a {1..3} [h]; param b {t in 1..3} [ton] >= a[t];

#accepts model m where
  param n; set S := 1..n;
#rejects model m where
  unit h;
  param n [h]; set S := 1..n;

#accepts model m where
  unit h; unit USD;
  param a [h]; param pen [USD/h];
  var x [h];
  minimize Cost: <<a; 0, pen, 100000 [USD/h]>> x;
#rejects model m where
  unit h; unit USD;
  param a [h]; param pen [USD/h];
  var x [h];
  minimize Cost: <<a; 0, pen, 100000>> x;

#accepts model m where
  unit ton; unit h;
  param a [ton]; param r [ton/h];
  check: a * r >= 0 [ton * ton / h];
#rejects model m where
  unit ton; unit h;
  param a [ton]; param r [ton/h];
  check: a * r >= 0 [h];

#accepts model m where
  unit ton;
  param a [ton] >= 0, default 10 [ton];
#rejects model m where
  unit ton;
  param a [ton] >= 0, default 10;

-- per-member units cancel only against the same member
model perMember where
  unit USD; set P; unit u {P};
  param q {p in P} [u[p]] >= 0; param c {p in P} [USD / u[p]] >= 0;
  var x {p in P} [u[p]] >= 0, <= q[p];
  check {p in P}: c[p] * q[p] >= 0 [USD];
  maximize Z [USD]: sum {p in P} c[p] * x[p];
  subject to C {p in P}: x[p] <= q[p];


-- quantities of different members cannot be added
#accepts model m where
  set P; unit u {P}; param q {p in P} [u[p]];
  check {p in P}: q[p] >= 0;
#rejects model m where
  set P; unit u {P}; param q {p in P} [u[p]];
  check: sum {p in P} q[p] >= 0;

-- one member's price on another member's quantity
#accepts model m where
  unit USD; set P; unit u {P};
  param q {p in P} [u[p]]; param c {p in P} [USD / u[p]];
  check {p in P, r in P}: c[p] * q[p] >= 0 [USD];
#rejects model m where
  unit USD; set P; unit u {P};
  param q {p in P} [u[p]]; param c {p in P} [USD / u[p]];
  check {p in P, r in P}: c[p] * q[r] >= 0 [USD];

-- a price without its exchange rate
#accepts model m where
  unit USD; set K; unit cur {K};
  param a {k in K} [cur[k]]; param fx {k in K} [USD / cur[k]];
  maximize Z [USD]: sum {k in K} fx[k] * a[k];
#rejects model m where
  unit USD; set K; unit cur {K};
  param a {k in K} [cur[k]]; param fx {k in K} [USD / cur[k]];
  maximize Z [USD]: sum {k in K} a[k];

-- a pair slice needs members of the right sets
#accepts model m where
  set ORIG; set DEST; set LINKS within {ORIG, DEST};
  var x {(i,j) in LINKS} >= 0;
  subject to C {j in DEST}: sum {(k,j) in LINKS} x[k,j] <= 1;
#rejects model m where
  set ORIG; set DEST; set LINKS within {ORIG, DEST};
  var x {(i,j) in LINKS} >= 0;
  subject to C {j in DEST}: sum {(j,k) in LINKS} x[j,k] <= 1;

-- a condition is rejected where it is not supported, not discarded

#accepts model m where
  set P;
  param a {p in P};
#rejects model m where
  set P;
  param a {p in P : p in P};

#accepts model m where
  set P;
  var x {p in P};
#rejects model m where
  set P;
  var x {p in P : p in P};

/-! Index checks. Every read needs a proof that the index is in the set, so each
`#rejects` below is a compile error. -/

-- these reads are all provably inside
model inside where
  set P; set W; set S {P} within W;
  param n integer > 0;
  param a {0..n}; param w {W};
  check: a[0] + a[1] >= 0;
  check {t in 1..n}: a[t-1] + a[t] >= 0;
  check {p in P, q in S[p]}: w[q] >= 0;


-- a pair that need not be in the sparse set
#accepts model m where
  set ORIG; set DEST; set LINKS within {ORIG, DEST};
  param cost {LINKS};
  check {(i,j) in LINKS}: cost[i,j] >= 0;
#rejects model m where
  set ORIG; set DEST; set LINKS within {ORIG, DEST};
  param cost {LINKS};
  check {i in ORIG, j in DEST}: cost[i,j] >= 0;

-- past the end of a range, and before its start
#accepts model m where
  param n integer > 0; param a {1..n};
  check {t in 1..n}: a[t] >= 0;
#rejects model m where
  param n integer > 0; param a {1..n};
  check {t in 1..n}: a[t+1] >= 0;

#accepts model m where
  param n integer > 0; param a {1..n};
  check {t in 2..n}: a[t-1] >= 0;
#rejects model m where
  param n integer > 0; param a {1..n};
  check {t in 1..n}: a[t-1] >= 0;

#accepts model m where
  param n integer > 0; param a {1..n};
  check: a[1] >= 0;
#rejects model m where
  param n integer > 0; param a {1..n};
  check: a[0] >= 0;

-- nothing says the range reaches 1
#accepts model m where
  param n integer > 0; param a {1..n};
  check: a[1] >= 0;
#rejects model m where
  param n integer >= 0; param a {1..n};
  check: a[1] >= 0;

-- a link of one sparse set need not be in another
#accepts model m where
  set ORIG; set DEST; set A within {ORIG, DEST}; set B within {ORIG, DEST};
  param cost {A};
  check {(i,j) in A}: cost[i,j] >= 0;
#rejects model m where
  set ORIG; set DEST; set A within {ORIG, DEST}; set B within {ORIG, DEST};
  param cost {A};
  check {(i,j) in B}: cost[i,j] >= 0;

def main : IO Unit := do
  let data := Data.parse "set P := a; param rate := a 2; param price := a 3; param fx := 1.35;
    param hours := 10; param share := a 1;"
  let sol ← solve accepted data
  unless sol.objective == 50 do throw <| IO.userError s!"expected 50, got {sol.objective}"
  IO.println s!"units {sol.objective} (reference 50)"
