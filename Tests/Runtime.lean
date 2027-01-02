import AMPL
open AMPL

/-! What is only seen when a model runs: conditions, piecewise-linear lowering
and the data reader. `lake exe runtime` needs `highs`. -/

model conditions where
  set P := 1..3;
  param a {P};
  var x {P} >= 0, <= 10;
  check {i in P : i > 1}: a[i] >= 5;
  maximize Z: sum {i in P} x[i];
  subject to C {i in P : i > 2}: x[i] <= 1;

model shifted where
  var x >= 0, <= 10;
  minimize Z: <<0; (-1), 1>> (x - 5);

model negativeBreak where
  var x >= 0, <= 10;
  minimize Z: <<(-2); 0, 1>> x;

model unsorted where
  var x >= 0;
  minimize Z: <<2, 1; 0, 1, 2>> x;

model slopeCount where
  var x >= 0;
  minimize Z: <<1; 0, 1, 2>> x;

model nested where
  var x >= 0;
  minimize Z: <<0; (-1), 1>> (<<0; (-1), 1>> x);

model strict where
  set P;
  param a {P} >= 0, default 7;
  var x {p in P} >= 0, <= a[p];
  maximize Z: sum {p in P} x[p];

private def fail (message : String) : IO Unit := throw (IO.userError message)

private def accepts (m : Model) (data : String) : IO Unit := do
  if let .error e := instantiate m (.parse data) then fail s!"{data}: {e}"

/-- The model must fail, with a message containing `why`. -/
private def refuses (m : Model) (data why : String) : IO Unit := do
  match instantiate m (.parse data) with
  | .ok _ => fail s!"{data}: accepted, expected '{why}'"
  | .error e => unless (e.splitOn why).length > 1 do fail s!"{data}: expected '{why}', got '{e}'"

private def near (what : String) (got want : Float) : IO Unit := do
  unless (got - want).abs < 1e-6 do fail s!"{what}: expected {want}, got {got}"

def main : IO Unit := do
  accepts strict "data; set P := u v; param a := u 1.01;"
  refuses strict "set P := u v; param a := u 1.0_1;" "bad number"
  refuses strict "set P := u v; param a := u 5" "not terminated"
  refuses strict "set P := u v; param a := w 5;" "not in the indexing set"
  refuses strict "set P := u v; parm a := u 5;" "not used"
  refuses strict "set P := u v; param: b := u 5;" "not used"
  refuses strict "set P := u u;" "twice"
  refuses strict "set P := u v; set P := u v;" "twice"
  refuses strict "set P u v;" "expected :="
  refuses strict "set P := u v; param a := u 1 u 2;" "twice"
  refuses strict "set P := u v; param a := u 1; param a := u 2;" "twice"
  refuses strict "set P := u v; param a default 1 := u 1; param a default 2;" "twice"
  refuses strict "set P := u v; param a := u 1 v;" "incomplete row"

  let sol ← solve conditions (.parse "param a := 1 0 2 5 3 6;")
  near "conditions" sol.objective 21
  let sol ← solve shifted {}
  near "shifted x" (sol.value "x") 5
  near "shifted" sol.objective 0
  near "negative breakpoint" (← solve negativeBreak {}).objective 0
  refuses unsorted "" "nondecreasing"
  refuses slopeCount "" "one more slope"
  refuses nested "" "nested"
  IO.println "runtime tests passed"
