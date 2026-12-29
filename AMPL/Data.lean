import Std.Data.HashMap

/-! A reader for the AMPL `.dat` format. Statements are interpreted on demand,
once the model has said what arity it expects, as AMPL itself does. -/
namespace AMPL

structure Data where
  stmts : List (List String) := []

private def tokenize (text : String) : List String := Id.run do
  let mut toks : Array String := #[]
  let mut cur := ""
  let mut prev := ' '
  let mut comment := false
  for c in text.toList do
    if comment then
      if c == '\n' then comment := false
    else if c == '#' || c.isWhitespace || "[](),;:=".toList.contains c then
      if !cur.isEmpty then toks := toks.push cur
      cur := ""
      if c == '#' then comment := true
      else if c == '=' && prev == ':' then toks := toks.pop.push ":="
      else if !c.isWhitespace && c != ',' then toks := toks.push c.toString
    else cur := cur.push c
    prev := c
  if !cur.isEmpty then toks := toks.push cur
  return toks.toList

def Data.parse (text : String) : Data :=
  let (done, _) := (tokenize text).foldl (init := (([] : List (List String)), ([] : List String)))
    fun (done, cur) t =>
      if t == ";" then (cur.reverse :: done, []) else (done, t :: cur)
  ⟨done.reverse⟩

def Data.load (path : System.FilePath) : IO Data :=
  return .parse (← IO.FS.readFile path)

private partial def chunks (n : Nat) (l : List α) : List (List α) :=
  if l.isEmpty || n == 0 then [] else l.take n :: chunks n (l.drop n)

private def until_ (t : String) (l : List String) : List String × List String :=
  (l.takeWhile (· != t), (l.dropWhile (· != t)).drop 1)

/-- Members of `set name`, or `set name[key]`, as tuples of length `arity`. -/
def Data.set (d : Data) (name : String) (key : List String) (arity : Nat) :
    Except String (List (List String)) := do
  for s in d.stmts do
    match s with
    | "set" :: n :: rest =>
      if n != name then continue
      let (k, rest) := match rest with
        | "[" :: r => until_ "]" r
        | r => ([], r)
      if k != key then continue
      let body := (rest.drop 1).filter fun t => t != "(" && t != ")"
      return chunks arity body
    | "param" :: ":" :: n :: ":" :: rest =>
      if n != name || !key.isEmpty then continue
      let (cols, body) := until_ ":=" rest
      return (chunks (arity + cols.length) body).map (·.take arity)
    | _ => pure ()
  throw s!"no data for set {name}"

private def number (what s : String) : Except String Float :=
  let (sign, s) : Float × String :=
    if s.startsWith "-" then (-1, (s.drop 1).toString) else (1, s)
  let parts := s.splitOn "."
  match parts with
  | [a] => match a.toNat? with
    | some n => .ok (sign * n.toFloat)
    | none => .error s!"{what}: bad number '{s}'"
  | [a, b] => match (a ++ b).toNat? with
    | some n => .ok (sign * Float.ofScientific n true b.length)
    | none => .error s!"{what}: bad number '{s}'"
  | _ => .error s!"{what}: bad number '{s}'"

abbrev Table := Std.HashMap (List String) Float

/-- Fill a slice template such as `["*","*","bands"]`. -/
private def fill : List String → List String → List String
  | [], _ => []
  | "*" :: t, k :: ks => k :: fill t ks
  | "*" :: t, [] => "*" :: fill t []
  | x :: t, ks => x :: fill t ks

private partial def sections (name : String) (arity : Nat) (tmpl : List String)
    (toks : List String) (acc : Table) : Except String Table := do
  let put (acc : Table) (k : List String) (v : String) : Except String Table := do
    if v == "." then pure acc else pure (acc.insert k (← number name v))
  match toks with
  | [] => pure acc
  | "[" :: r =>
    let (t, r) := until_ "]" r
    sections name arity t r acc
  | ":=" :: r => sections name arity tmpl r acc
  | _ =>
    let tr := toks.take 3 == ["(", "tr", ")"]
    let toks := if tr then toks.drop 3 else toks
    let stop (t : String) := t == "[" || t == ":"
    if tr || toks.head? == some ":" then
      -- a two-dimensional table: `: c1 c2 := r1 v v  r2 v v`
      let toks := if toks.head? == some ":" then toks.drop 1 else toks
      let (cols, body) := until_ ":=" toks
      let rows := body.takeWhile (!stop ·)
      let mut acc := acc
      for row in chunks (cols.length + 1) rows do
        let r := row.headD ""
        for (c, v) in cols.zip (row.drop 1) do
          acc ← put acc (fill tmpl (if tr then [c, r] else [r, c])) v
      sections name arity tmpl (body.drop rows.length) acc
    else
      let free := (tmpl.filter (· == "*")).length
      let body := toks.takeWhile (!stop ·)
      let mut acc := acc
      for row in chunks (free + 1) body do
        acc ← put acc (fill tmpl (row.take free)) (row.getD free ".")
      sections name arity tmpl (toks.drop body.length) acc

/-- All values of `param name`, with its `default` if the data gives one. -/
def Data.param (d : Data) (name : String) (arity : Nat) :
    Except String (Table × Option Float) := do
  let mut table : Table := {}
  let mut dflt := none
  for s in d.stmts do
    match s with
    | "param" :: ":" :: rest =>
      let rest := match rest with
        | _ :: ":" :: r => r
        | r => r
      let (cols, body) := until_ ":=" rest
      let some at_ := cols.findIdx? (· == name) | continue
      for row in chunks (arity + cols.length) body do
        let v := row.getD (arity + at_) "."
        if v != "." then table := table.insert (row.take arity) (← number name v)
    | "param" :: n :: rest =>
      if n != name then continue
      let mut rest := rest
      if rest.head? == some "default" then
        dflt := some (← number name (rest.getD 1 ""))
        rest := rest.drop 2
      table ← sections name arity (List.replicate arity "*") rest table
    | _ => pure ()
  return (table, dflt)

end AMPL
