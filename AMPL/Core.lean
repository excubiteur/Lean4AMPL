import Std.Data.HashMap
import AMPL.Data

namespace AMPL

/-- A member of the set `s`. Members of different sets have different types. -/
structure Idx (s : String) where
  name : String
  deriving DecidableEq, Inhabited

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

/-- A set declared `within` another. Its members are members of the parent. -/
structure ASubset {s : String} (parent : ASet s) where
  elems : List (Idx s)
  sub : ∀ x ∈ elems, x ∈ parent.elems

class Key (ι : Type) where key : ι → List String
instance : Key (Idx s) := ⟨fun i => [i.name]⟩
instance : Key Int := ⟨fun i => [toString i]⟩
instance : Key (Idx a × Idx b) := ⟨fun (i, j) => [i.name, j.name]⟩

set_option warn.classDefReducibility false
/-- Something that can index a `set`, `param` or `var`. `Fn d` is the type of
what it indexes: every index comes with a proof that it is in `d`, so there is
no way to write a read outside the set. -/
class Domain (σ : Type) (Elem : outParam Type) where
  [key : Key Elem]
  [eq : BEq Elem]
  Mem : σ → Elem → Prop
  Fn : σ → Type → Type
  elems : σ → List Elem
  mem : (d : σ) → (x : Elem) → x ∈ elems d → Mem d x
  build : {β : Type} → (d : σ) → (List String → β) → Fn d β

attribute [instance] Domain.key Domain.eq

@[reducible] instance : Domain (ASet s) (Idx s) where
  Mem d i := i ∈ d.elems
  Fn d β := (i : Idx s) → i ∈ d.elems → β
  elems d := d.elems
  mem _ _ h := h
  build _ f := fun i _ => f [i.name]

@[reducible] instance {p : ASet s} : Domain (ASubset p) (Idx s) where
  Mem d i := i ∈ d.elems
  Fn d β := (i : Idx s) → i ∈ d.elems → β
  elems d := d.elems
  mem _ _ h := h
  build _ f := fun i _ => f [i.name]

theorem Range.mem_elems (r : Range) (x : Int) (h : x ∈ r.elems) : r.lo ≤ x ∧ x ≤ r.hi := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  rw [List.mem_range] at hk
  simp only [Int.ofNat_eq_natCast]
  omega

@[reducible] instance : Domain Range Int where
  Mem r i := r.lo ≤ i ∧ i ≤ r.hi
  Fn r β := (i : Int) → r.lo ≤ i ∧ i ≤ r.hi → β
  elems r := r.elems
  mem r x h := r.mem_elems x h
  build _ f := fun i _ => f [toString i]

/-- A pair is checked as a whole, at its second component. -/
@[reducible] instance : Domain (Pairs a b) (Idx a × Idx b) where
  Mem d p := p ∈ d.elems
  Fn d β := (i : Idx a) → True → (j : Idx b) → (i, j) ∈ d.elems → β
  elems d := d.elems
  mem _ _ h := h
  build _ f := fun i _ j _ => f [i.name, j.name]

/-- The type of the members of an indexing set. -/
abbrev Elem {σ ε} [Domain σ ε] (_ : σ) := ε

/-- Proves that an index is in its set, from what is known where it is written. -/
syntax "ampl_mem" : tactic
macro_rules
  | `(tactic| ampl_mem) => `(tactic| first
      | assumption
      | exact True.intro
      | exact ASubset.sub _ _ (by assumption)
      | (simp only [AMPL.Domain.Mem, AMPL.range, AMPL.ToInt.int, Int.ofNat_eq_natCast,
            id_eq] at *
         omega)
      | fail "this index is not shown to be in the set it indexes")

/-- `s` has the member `x`. -/
def has {σ ε} [Domain σ ε] (s : σ) (x : ε) : Bool :=
  (Domain.elems s).contains x

/-- `name[k1,k2]`, used to identify columns, rows and data entries. -/
def label (name : String) (key : List String) : String :=
  if key.isEmpty then name else s!"{name}[{",".intercalate key}]"

structure Piecewise where
  coef : Float
  breaks : List Float
  slopes : List Float
  arg : List (String × Float)
  argConst : Float
  /-- The argument itself had a piecewise term, which is not supported. -/
  nested : Bool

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
  { pws := [⟨1, breaks, slopes, x.terms, x.const, !x.pws.isEmpty⟩] }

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
  /-- What the model has asked of the data, to find statements it never read. -/
  askedSets : List (String × List String) := []
  askedParams : List String := []

abbrev Model := StateT Build (Except String) Unit
abbrev ModelM := StateT Build (Except String)

def require (ok : Bool) (msg : String) : ModelM Unit :=
  if ok then pure () else throw msg

def setData (name : String) (key : List String) (arity : Nat) :
    ModelM (List (List String)) := do
  modify fun b => { b with askedSets := (name, key) :: b.askedSets }
  let ts ← (← get).data.set name key arity
  pure ts

def getSet (s : String) : ModelM (ASet s) := do
  let ts ← setData s [] 1
  pure ⟨ts.map fun t => ⟨t.headD ""⟩⟩

def getPairs (name : String) (a : ASet x) (b : ASet y) : ModelM (Pairs x y) := do
  let ts ← setData name [] 2
  let ps ← ts.mapM fun
    | [i, j] => do
      require (a.elems.contains ⟨i⟩ && b.elems.contains ⟨j⟩) s!"{name}: ({i},{j}) out of range"
      pure ((⟨i⟩ : Idx x), (⟨j⟩ : Idx y))
    | _ => throw s!"{name}: expected pairs"
  pure ⟨ps⟩

def getMembers (name : String) (key : List String) (within : ASet s) :
    ModelM (ASubset within) := do
  let ts ← setData name key 1
  let found ← ts.mapM fun t => do
    let i : Idx s := ⟨t.headD ""⟩
    if h : i ∈ within.elems then pure (⟨i, h⟩ : { x // x ∈ within.elems })
    else throw s!"{label name key}: {i.name} out of range"
  pure ⟨found.map (·.val), fun x hx => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.property⟩

class Width (σ : Type) where width : Nat
instance : Width (ASet s) := ⟨1⟩
instance : Width Range := ⟨1⟩
instance : Width (Pairs a b) := ⟨2⟩
instance {p : ASet s} : Width (ASubset p) := ⟨1⟩
def width {σ} [Width σ] (_ : σ) : Nat := Width.width σ

def getTable (name : String) (arity : Nat) (dflt : Option Float) :
    ModelM (Table × Option Float) := do
  modify fun b => { b with askedParams := name :: b.askedParams }
  let (t, d) ← (← get).data.param name arity
  pure (t, d <|> dflt)

def indexedSet {σ ε} [Domain σ ε] (name : String) (index : σ) (within : ASet s) :
    ModelM (Domain.Fn index (ASubset within)) := do
  let mut m : Std.HashMap (List String) (ASubset within) := {}
  for i in Domain.elems index do
    let k := Key.key i
    m := m.insert k (← getMembers name k within)
  pure (Domain.build index fun k => m.getD k ⟨[], by simp⟩)

/-- Every value the data gives must be for a member of the indexing set, or a
mistyped key would leave the default in place. -/
def requireKnown (name : String) (supplied full : Table) : ModelM Unit := do
  for k in supplied.keys do
    require (full.contains k) s!"{label name k} is not in the indexing set"

/-- A restriction on the data, as a proof that later indexing can use. -/
def ensure (p : Prop) [Decidable p] (msg : String) : ModelM (PLift p) :=
  if h : p then pure ⟨h⟩ else throw msg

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
