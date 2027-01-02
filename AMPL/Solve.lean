import AMPL.Core
import Lean.Data.Name

namespace AMPL

structure Solution where
  objective : Float
  values : Std.HashMap String Float
  duals : Std.HashMap String Float

def Solution.value (s : Solution) (name : String) (key : List String := []) : Float :=
  s.values.getD (label name key) 0

def Solution.dual (s : Solution) (name : String) (key : List String := []) : Float :=
  s.duals.getD (label name key) 0

/-- LP-format number. `toString` keeps six decimals, too few for `1/140`. -/
private def exact (x : Float) : String :=
  if x.isNaN then "nan"
  else if x.isInf then (if x > 0 then "+inf" else "-inf")
  else if x == 0 then "0"
  else
    let e := (Float.log10 x.abs).floor
    let m := x / Float.pow 10 e
    let digits := (m.abs * 1e15).round.toUInt64
    let s := if x < 0 then "-" else ""
    s!"{s}{digits}e{(e.toInt64.toInt) - 15}"

/-- Turn each convex piecewise term into a column bounded below by its segments. -/
private def lower (b : Build) : Except String Build := do
  let mut b := b
  let mut obj := { b.objective with pws := [] }
  for (p, i) in b.objective.pws.zipIdx do
    if p.nested then throw "piecewise-linear terms cannot be nested"
    unless p.slopes.length == p.breaks.length + 1 do
      throw "a piecewise-linear term needs one more slope than breakpoints"
    unless (p.breaks.zip (p.breaks.drop 1)).all (fun (x, y) => x ≤ y) do
      throw "breakpoints of a piecewise-linear term are not in nondecreasing order"
    unless (if b.maximize then p.coef ≤ 0 else p.coef ≥ 0) &&
        (p.slopes.zip (p.slopes.drop 1)).all (fun (x, y) => x ≤ y) do
      throw "piecewise-linear term is not convex in the direction of optimisation"
    let z := s!"_pw{i}"
    b := { b with cols := b.cols.push ⟨z, -1.0/0.0, 1.0/0.0, false⟩ }
    -- each segment is `slope * t + cut`, where the first passes through zero
    let mut cut : Float := 0
    let mut prev : Float := p.slopes.headD 0
    let mut segments : Array (Float × Float) := #[(prev, 0)]
    for (s, brk) in (p.slopes.drop 1).zip p.breaks do
      cut := cut + (prev - s) * brk
      prev := s
      segments := segments.push (s, cut)
    -- the maximum of the segments at zero, to be subtracted: zero at zero
    let atZero := segments.foldl (fun m (_, c) => if c > m then c else m) (0 : Float)
    for (s, c) in segments do
      let body : LinExpr :=
        ⟨(z, 1) :: p.arg.map (fun (v, a) => (v, -s * a)), -(s * p.argConst + c - atZero), []⟩
      b := { b with rows := b.rows.push ⟨"_pwrow", body, .ge⟩ }
    obj := obj.add { terms := [(z, p.coef)] }
  return { b with objective := obj }

/-- Run `model` on `data`. Every statement of the data must be read. -/
def instantiate (model : Model) (data : Data) : Except String Build := do
  unless data.unterminated.isEmpty do
    throw s!"data statement not terminated by ';': {data.unterminated.take 4}"
  let (_, b) ← model.run { data }
  if let some s := data.unused b.askedSets b.askedParams then
    throw s!"data not used by the model: {s}"
  lower b

private def toLP (b : Build) (relax : Bool) : Except String String := do
  let mut ids : Std.HashMap String Nat := {}
  for (c, i) in b.cols.toList.zipIdx do
    if ids.contains c.name then throw s!"two columns are named {c.name}"
    ids := ids.insert c.name i
  let linear (e : LinExpr) : Except String String := do
    if e.const.isNaN || e.terms.any (·.2.isNaN) then
      throw "a coefficient or constant is not a number"
    let mut sum : Std.HashMap Nat Float := {}
    for (v, a) in e.terms do
      let some i := ids[v]? | throw s!"{v} is outside the variable's index set"
      sum := sum.insert i (sum.getD i 0 + a)
    let parts := sum.toList.map fun (i, a) =>
      s!"{if a < 0 then "-" else "+"} {exact a.abs} x{i}"
    pure (if parts.isEmpty then "0 x0" else "\n ".intercalate parts)
  let mut out := if b.maximize then "Maximize\n" else "Minimize\n"
  out := out ++ s!" obj: {← linear b.objective}\nSubject To\n"
  for (r, i) in b.rows.toList.zipIdx do
    unless r.body.pws.isEmpty do throw s!"{r.name}: piecewise terms only in objectives"
    let op := match r.rel with | .le => "<=" | .ge => ">=" | .eq => "="
    out := out ++ s!" c{i}: {← linear r.body} {op} {exact (0 - r.body.const)}\n"
  out := out ++ "Bounds\n"
  for (c, i) in b.cols.toList.zipIdx do
    out := out ++ s!" {exact c.lo} <= x{i} <= {exact c.hi}\n"
  unless relax do
    out := out ++ "General\n"
    for (c, i) in b.cols.toList.zipIdx do
      if c.integer then out := out ++ s!" x{i}\n"
  return out ++ "End\n"

private def parseValue (s : String) : Float :=
  match Lean.Syntax.decodeScientificLitVal? s, s.toNat? with
  | _, some n => n.toFloat
  | some (m, sg, e), _ => Float.ofScientific m sg e
  | none, none =>
    if s.startsWith "-" then
      let t := (s.drop 1).toString
      match t.toNat?, Lean.Syntax.decodeScientificLitVal? t with
      | some n, _ => -n.toFloat
      | _, some (m, sg, e) => -Float.ofScientific m sg e
      | _, _ => 0.0 / 0.0
    else 0.0 / 0.0

private def readSolution (b : Build) (text : String) : Solution := Id.run do
  let mut sol : Solution := ⟨b.objective.const, {}, {}⟩
  let mut dual := false
  let mut rows := false
  for line in text.splitOn "\n" do
    if line.startsWith "# Dual" then dual := true
    else if line.startsWith "# Columns" then rows := false
    else if line.startsWith "# Rows" then rows := true
    else if line.startsWith "# Basis" then break
    else match line.splitOn " " with
      | ["Objective", v] => sol := { sol with objective := parseValue v + b.objective.const }
      | [n, v] =>
        let some i := (n.drop 1).toString.toNat? | continue
        if !dual && !rows then
          let some c := b.cols[i]? | continue
          sol := { sol with values := sol.values.insert c.name (parseValue v) }
        else if dual && rows then
          let some r := b.rows[i]? | continue
          sol := { sol with duals := sol.duals.insert r.name (parseValue v) }
      | _ => pure ()
  return sol

/-- Instantiate `model` on `data` and solve it with the `highs` executable. -/
def solve (model : Model) (data : Data) (relax : Bool := false) : IO Solution := do
  let built := do
    let b ← instantiate model data
    pure (b, ← toLP b relax)
  let (b, lp) ← IO.ofExcept (built.mapError IO.userError)
  IO.FS.withTempDir fun dir => do
    let file (n : String) := (dir / n).toString
    IO.FS.writeFile (file "model.lp") lp
    IO.FS.writeFile (file "options") "mip_rel_gap = 0\n"
    let out ← IO.Process.output {
      cmd := (← IO.getEnv "HIGHS").getD "highs"
      args := #[file "model.lp", "--options_file", file "options",
                "--solution_file", file "solution"] }
    let text ← IO.FS.readFile (file "solution")
    unless out.exitCode == 0 && text.startsWith "Model status\nOptimal" do
      throw <| IO.userError s!"not solved to optimality\n{out.stdout}{out.stderr}"
    return readSolution b text

end AMPL
