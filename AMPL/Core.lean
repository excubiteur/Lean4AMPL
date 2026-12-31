import Std.Data.HashMap
import AMPL.Data

namespace AMPL

/-- A member of the set `s`. Members of different sets have different types. -/
structure Idx (s : String) where
  name : String
  deriving BEq, Inhabited

/-- Both must belong to the same set, or this does not type check. -/
def sameMember (a b : Idx s) : Bool := a.name == b.name

structure ASet (s : String) where
  elems : List (Idx s)

structure Range where
  lo : Int
  hi : Int

class ToInt (α : Type) where int : α → Int
instance : ToInt Int := ⟨id⟩
instance : ToInt Nat := ⟨Int.ofNat⟩
instance : ToInt Float := ⟨fun x => x.toInt64.toInt⟩
def range {α β} [ToInt α] [ToInt β] (lo : α) (hi : β) : Range :=
  ⟨ToInt.int lo, ToInt.int hi⟩

def Range.elems (r : Range) : List Int :=
  (List.range (r.hi - r.lo + 1).toNat).map (r.lo + Int.ofNat ·)

/-- A sparse set of pairs, e.g. `LINKS within {ORIG, DEST}`. -/
structure Pairs (a b : String) where
  elems : List (Idx a × Idx b)

class Key (ι : Type) where key : ι → List String
instance : Key (Idx s) := ⟨fun i => [i.name]⟩
instance : Key Int := ⟨fun i => [toString i]⟩
instance : Key (Idx a × Idx b) := ⟨fun (i, j) => [i.name, j.name]⟩

set_option warn.classDefReducibility false
/-- Something that can index a `set`, `param` or `var`. -/
class Domain (σ : Type) where
  Elem : Type
  [key : Key Elem]
  Fn : Type → Type
  elems : σ → List Elem
  build : {β : Type} → σ → (List String → β) → Fn β

attribute [instance] Domain.key

@[reducible] instance : Domain (ASet s) where
  Elem := Idx s
  Fn β := Idx s → β
  elems d := d.elems
  build _ f := fun i => f [i.name]

@[reducible] instance : Domain Range where
  Elem := Int
  Fn β := Int → β
  elems r := r.elems
  build _ f := fun i => f [toString i]

@[reducible] instance : Domain (Pairs a b) where
  Elem := Idx a × Idx b
  Fn β := Idx a → Idx b → β
  elems d := d.elems
  build _ f := fun i j => f [i.name, j.name]

/-- The type of the members of an indexing set. -/
abbrev Elem {σ} [Domain σ] (_ : σ) := Domain.Elem σ

/-- `name[k1,k2]`, used to identify columns, rows and data entries. -/
def label (name : String) (key : List String) : String :=
  if key.isEmpty then name else s!"{name}[{",".intercalate key}]"

structure Piecewise where
  coef : Float
  breaks : List Float
  slopes : List Float
  arg : List (String × Float)

structure LinExpr where
  terms : List (String × Float) := []
  const : Float := 0
  pws : List Piecewise := []
  deriving Inhabited

namespace LinExpr
def var (n : String) : LinExpr := { terms := [(n, 1)] }
def add (a b : LinExpr) : LinExpr :=
  ⟨a.terms ++ b.terms, a.const + b.const, a.pws ++ b.pws⟩
def scale (k : Float) (a : LinExpr) : LinExpr :=
  ⟨a.terms.map fun (v, c) => (v, k * c), k * a.const,
   a.pws.map fun p => { p with coef := k * p.coef }⟩
end LinExpr

class ToLin (α : Type) where lin : α → LinExpr
instance : ToLin LinExpr := ⟨id⟩
instance : ToLin Float := ⟨fun c => { const := c }⟩
instance : ToLin Nat := ⟨fun c => { const := c.toFloat }⟩

instance : Add LinExpr := ⟨.add⟩
instance : Neg LinExpr := ⟨.scale (-1)⟩
instance : Sub LinExpr := ⟨fun a b => a.add (b.scale (-1))⟩
instance : HMul Float LinExpr LinExpr := ⟨.scale⟩
instance : HMul LinExpr Float LinExpr := ⟨fun a k => a.scale k⟩
instance : HDiv LinExpr Float LinExpr := ⟨fun a k => a.scale (1 / k)⟩
instance : HAdd LinExpr Float LinExpr := ⟨fun a c => a.add (ToLin.lin c)⟩
instance : HAdd Float LinExpr LinExpr := ⟨fun c a => (ToLin.lin c).add a⟩
instance : HSub LinExpr Float LinExpr := ⟨fun a c => a.add (ToLin.lin (-c))⟩
instance : HSub Float LinExpr LinExpr := ⟨fun c a => (ToLin.lin c).add (a.scale (-1))⟩

class Summable (α : Type) extends Add α where zero : α
instance : Summable Float := { zero := 0 }
instance : Summable LinExpr := { zero := {} }

def total [Summable α] (l : List ι) (f : ι → α) : α :=
  l.foldl (fun acc i => acc + f i) Summable.zero

/-- AMPL's `<<breakpoints; slopes>> x`, zero at zero. -/
def piecewise (breaks slopes : List Float) (x : LinExpr) : LinExpr :=
  { pws := [⟨1, breaks, slopes, x.terms⟩] }

inductive Rel | le | ge | eq

structure Column where
  name : String
  lo : Float
  hi : Float
  integer : Bool

structure Row where
  name : String
  body : LinExpr
  rel : Rel

structure Build where
  data : Data
  cols : Array Column := #[]
  rows : Array Row := #[]
  objective : LinExpr := {}
  maximize : Bool := false

abbrev Model := StateT Build (Except String) Unit
abbrev ModelM := StateT Build (Except String)

def require (ok : Bool) (msg : String) : ModelM Unit :=
  if ok then pure () else throw msg

def getSet (s : String) : ModelM (ASet s) := do
  let ts ← (← get).data.set s [] 1
  pure ⟨ts.map fun t => ⟨t.headD ""⟩⟩

def getPairs (name : String) (a : ASet x) (b : ASet y) : ModelM (Pairs x y) := do
  let ts ← (← get).data.set name [] 2
  let ps ← ts.mapM fun
    | [i, j] => do
      require (a.elems.contains ⟨i⟩ && b.elems.contains ⟨j⟩) s!"{name}: ({i},{j}) out of range"
      pure ((⟨i⟩ : Idx x), (⟨j⟩ : Idx y))
    | _ => throw s!"{name}: expected pairs"
  pure ⟨ps⟩

def getMembers (name : String) (key : List String) (within : ASet s) :
    ModelM (List (Idx s)) := do
  let ts ← (← get).data.set name key 1
  ts.mapM fun t => do
    let i : Idx s := ⟨t.headD ""⟩
    require (within.elems.contains i) s!"{label name key}: {i.name} out of range"
    pure i

class Width (σ : Type) where width : Nat
instance : Width (ASet s) := ⟨1⟩
instance : Width Range := ⟨1⟩
instance : Width (Pairs a b) := ⟨2⟩
def width {σ} [Width σ] (_ : σ) : Nat := Width.width σ

def getTable (name : String) (arity : Nat) (dflt : Option Float) :
    ModelM (Table × Option Float) := do
  let (t, d) ← (← get).data.param name arity
  pure (t, d <|> dflt)

def indexedSet {σ} [Domain σ] (name : String) (index : σ) (within : ASet s) :
    ModelM (Domain.Fn σ (List (Idx s))) := do
  let mut m : Std.HashMap (List String) (List (Idx s)) := {}
  for i in Domain.elems index do
    let k := Key.key i
    m := m.insert k (← getMembers name k within)
  pure (Domain.build index fun k => m.getD k [])

def addColumn (name : String) (lo hi : Float) (integer : Bool) : ModelM Unit :=
  modify fun b => { b with cols := b.cols.push ⟨name, lo, hi, integer⟩ }

def addRow {α β} [ToLin α] [ToLin β] (name : String) (l : α) (rel : Rel) (r : β) :
    ModelM Unit :=
  modify fun b =>
    { b with rows := b.rows.push ⟨name, ToLin.lin l - ToLin.lin r, rel⟩ }

def holds (l : Float) (rel : Rel) (r : Float) : Bool :=
  match rel with | .le => l ≤ r | .ge => l ≥ r | .eq => l == r

def setObjective (maximize : Bool) (e : LinExpr) : ModelM Unit :=
  modify fun b => { b with objective := e, maximize }

end AMPL
