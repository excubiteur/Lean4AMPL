import Std.Data.HashMap
import Std.Data.HashSet

/-! A reader for the AMPL `.dat` format. Statements are interpreted on demand,
once the model has said what arity it expects, as AMPL itself does. -/
namespace AMPL

structure Data where
  stmts : List (List String) := []
  /-- Tokens after the last `;`. -/
  unterminated : List String := []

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
  let (done, rest) := (tokenize text).foldl (init := (([] : List (List String)), ([] : List String)))
    fun (done, cur) t =>
      if t == ";" then (cur.reverse :: done, []) else (done, t :: cur)
  ⟨done.reverse, rest.reverse⟩

def Data.load (path : System.FilePath) : IO Data :=
  return .parse (← IO.FS.readFile path)

private partial def chunks (n : Nat) (l : List α) : List (List α) :=
  if l.isEmpty || n == 0 then [] else l.take n :: chunks n (l.drop n)

private def until_ (t : String) (l : List String) : List String × List String :=
  (l.takeWhile (· != t), (l.dropWhile (· != t)).drop 1)

/-- Split `[key] := ...`, as found after a set's name. -/
private def setKey : List String → List String × List String
  | "[" :: r => until_ "]" r
  | r => ([], r)

/-- The column names and the body of `param: [SET:] p q := ...`. -/
private def columns (rest : List String) : List String × List String :=
  until_ ":=" <| match rest with
    | _ :: ":" :: r => r
    | r => r

/-- Members of `set name`, or `set name[key]`, as tuples of length `arity`. -/
def Data.set (d : Data) (name : String) (key : List String) (arity : Nat) :
    Except String (List (List String)) := do
  let shown := if key.isEmpty then name else s!"{name}{key}"
  let mut found : Option (List (List String)) := none
  for s in d.stmts do
    match s with
    | "set" :: n :: rest =>
      if n != name then continue
      let (k, rest) := setKey rest
      if k != key then continue
      let ":=" :: rest := rest | throw s!"set {shown}: expected := after the name"
      if found.isSome then throw s!"set {shown} is given twice"
      found := some (chunks arity (rest.filter fun t => t != "(" && t != ")"))
    | "param" :: ":" :: n :: ":" :: rest =>
      if n != name || !key.isEmpty then continue
      let (cols, body) := until_ ":=" rest
      if found.isSome then throw s!"set {shown} is given twice"
      found := some ((chunks (arity + cols.length) body).map (·.take arity))
    | _ => pure ()
  let some members := found | throw s!"no data for set {shown}"
  let mut seen : Std.HashSet (List String) := {}
  for m in members do
    if seen.contains m then throw s!"set {shown}: member {m} is listed twice"
    seen := seen.insert m
  return members

private def number (what s : String) : Except String Float := do
  let (sign, s) : Float × String :=
    if s.startsWith "-" then (-1, (s.drop 1).toString) else (1, s)
  -- `toNat?` allows `_` between digits, which would shift the decimal point
  unless s.toList.all (fun c => c.isDigit || c == '.') do
    throw s!"{what}: bad number '{s}'"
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

/-- Add one value. `.` means none is given here. -/
private def put (name : String) (acc : Table) (k : List String) (v : String) :
    Except String Table := do
  if v == "." then return acc
  if acc.contains k then throw s!"param {name}: the value at {k} is given twice"
  return acc.insert k (← number name v)

private partial def sections (name : String) (arity : Nat) (tmpl : List String)
    (toks : List String) (acc : Table) : Except String Table := do
  let free := (tmpl.filter (· == "*")).length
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
      unless toks.contains ":=" do throw s!"param {name}: a table needs :="
      unless free == 2 do throw s!"param {name}: a table needs two subscripts"
      let (cols, body) := until_ ":=" toks
      let rows := body.takeWhile (!stop ·)
      let mut acc := acc
      for row in chunks (cols.length + 1) rows do
        unless row.length == cols.length + 1 do throw s!"param {name}: incomplete row {row}"
        let r := row.headD ""
        for (c, v) in cols.zip (row.drop 1) do
          acc ← put name acc (fill tmpl (if tr then [c, r] else [r, c])) v
      sections name arity tmpl (body.drop rows.length) acc
    else
      let body := toks.takeWhile (!stop ·)
      let mut acc := acc
      for row in chunks (free + 1) body do
        unless row.length == free + 1 do throw s!"param {name}: incomplete row {row}"
        acc ← put name acc (fill tmpl (row.take free)) (row.getD free ".")
      sections name arity tmpl (toks.drop body.length) acc

/-- All values of `param name`, with its `default` if the data gives one. -/
def Data.param (d : Data) (name : String) (arity : Nat) :
    Except String (Table × Option Float) := do
  let mut table : Table := {}
  let mut dflt := none
  for s in d.stmts do
    match s with
    | "param" :: ":" :: rest =>
      let (cols, body) := columns rest
      let some at_ := cols.findIdx? (· == name) | continue
      unless rest.contains ":=" do throw s!"param {name}: a table needs :="
      if (cols.filter (· == name)).length > 1 then throw s!"param {name} is given twice"
      for row in chunks (arity + cols.length) body do
        unless row.length == arity + cols.length do
          throw s!"param {name}: incomplete row {row}"
        table ← put name table (row.take arity) (row.getD (arity + at_) ".")
    | "param" :: n :: rest =>
      if n != name then continue
      let mut rest := rest
      if rest.head? == some "default" then
        if dflt.isSome then throw s!"param {name}: default is given twice"
        dflt := some (← number name (rest.getD 1 ""))
        rest := rest.drop 2
      table ← sections name arity (List.replicate arity "*") rest table
    | _ => pure ()
  return (table, dflt)

/-- Is this statement one that a model asking for `sets` and `params` reads? -/
private def reads (sets : List (String × List String)) (params : List String) :
    List String → Bool
  | [] | ["data"] => true
  | "set" :: n :: rest => sets.contains (n, (setKey rest).1)
  | "param" :: ":" :: n :: ":" :: rest =>
    sets.contains (n, []) && (until_ ":=" rest).1.all params.contains
  | "param" :: ":" :: rest => (until_ ":=" rest).1.all params.contains
  | "param" :: n :: _ => params.contains n
  | _ => false

/-- The start of the first statement that was never read. -/
def Data.unused (d : Data) (sets : List (String × List String)) (params : List String) :
    Option String :=
  (d.stmts.find? fun s => !reads sets params s).map fun s => " ".intercalate (s.take 4)

end AMPL
