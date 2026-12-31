import AMPL.Core

/-! Units of measure. A value's unit is part of its type; at run time it is just
its `Float` or `LinExpr`. -/
namespace AMPL

/-- A dimension as a fraction in lowest terms. Each unit a model declares is a
prime, so `ton/h` with `ton = 2` and `h = 3` is `2/3`. Lean evaluates `Nat`
arithmetic while it searches for instances, which it does not do for recursion
over a list of exponents. -/
structure Dim where
  num : Nat
  den : Nat
  deriving Inhabited

namespace Dim
@[reducible] def one : Dim := ⟨1, 1⟩
@[reducible] def reduce (n d : Nat) : Dim := ⟨n / Nat.gcd n d, d / Nat.gcd n d⟩
@[reducible] def mul (a b : Dim) : Dim := reduce (a.num * b.num) (a.den * b.den)
@[reducible] def inv (a : Dim) : Dim := ⟨a.den, a.num⟩
/-- The name is there for error messages; the prime identifies the unit. -/
@[reducible] def base (_name : String) (prime : Nat) : Dim := ⟨prime, 1⟩
/-- The unit of one member of a set, such as one product. Opaque: all that is
known about it is that it equals itself. -/
opaque member (family : String) (key : List String) : Dim
end Dim

/-- A quantity in unit `d`. -/
structure Q (d : Dim) (α : Type) where
  val : α

namespace Q
variable {a b d : Dim} {α β γ : Type}

instance [HAdd α β γ] : HAdd (Q d α) (Q d β) (Q d γ) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance [HSub α β γ] : HSub (Q d α) (Q d β) (Q d γ) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance [HMul α β γ] : HMul (Q a α) (Q b β) (Q (Dim.mul a b) γ) :=
  ⟨fun x y => ⟨x.val * y.val⟩⟩
instance [HDiv α β γ] : HDiv (Q a α) (Q b β) (Q (Dim.mul a (Dim.inv b)) γ) :=
  ⟨fun x y => ⟨x.val / y.val⟩⟩
instance [Add α] : Add (Q d α) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance [Neg α] : Neg (Q d α) := ⟨fun x => ⟨-x.val⟩⟩

/-- A bare number is dimensionless; `0` has every unit. -/
instance (n : Nat) : OfNat (Q Dim.one Float) n := ⟨⟨n.toFloat⟩⟩
@[default_instance 50] instance instZeroQ : OfNat (Q d Float) 0 := ⟨⟨0⟩⟩
instance : OfNat (Q d LinExpr) 0 := ⟨⟨{}⟩⟩
instance : OfScientific (Q Dim.one Float) := ⟨fun m s e => ⟨Float.ofScientific m s e⟩⟩

instance : LE (Q d Float) := ⟨fun x y => x.val ≤ y.val⟩
instance : LT (Q d Float) := ⟨fun x y => x.val < y.val⟩
instance (x y : Q d Float) : Decidable (x ≤ y) := inferInstanceAs (Decidable (x.val ≤ y.val))
instance (x y : Q d Float) : Decidable (x < y) := inferInstanceAs (Decidable (x.val < y.val))
instance : BEq (Q d Float) := ⟨fun x y => x.val == y.val⟩
/-! A bare number whose type Lean has not otherwise fixed scales a quantity. -/
instance [HMul Float α γ] : HMul Nat (Q d α) (Q d γ) := ⟨fun k x => ⟨k.toFloat * x.val⟩⟩
instance [HMul α Float γ] : HMul (Q d α) Nat (Q d γ) := ⟨fun x k => ⟨x.val * k.toFloat⟩⟩
instance [HDiv α Float γ] : HDiv (Q d α) Nat (Q d γ) := ⟨fun x k => ⟨x.val / k.toFloat⟩⟩
instance : HDiv Nat (Q d Float) (Q (Dim.inv d) Float) := ⟨fun k x => ⟨k.toFloat / x.val⟩⟩
instance [HMul Float α γ] : HMul Float (Q d α) (Q d γ) := ⟨fun k x => ⟨k * x.val⟩⟩
instance [HMul α Float γ] : HMul (Q d α) Float (Q d γ) := ⟨fun x k => ⟨x.val * k⟩⟩
instance [HDiv α Float γ] : HDiv (Q d α) Float (Q d γ) := ⟨fun x k => ⟨x.val / k⟩⟩

/-- Solved only when the two numbers evaluate to the same one. -/
class SameNat (a b : Nat) : Prop
instance (n : Nat) : SameNat n n := ⟨⟩

/-! A computed dimension such as `ton / ton` is not syntactically `Dim.one`. -/
instance (n : Nat) [SameNat d.num d.den] : OfNat (Q d Float) (n + 2) :=
  ⟨⟨(n + 2).toFloat⟩⟩
instance [SameNat d.num d.den] : OfNat (Q d Float) 1 := ⟨⟨1⟩⟩
instance [SameNat d.num d.den] : OfScientific (Q d Float) :=
  ⟨fun m s e => ⟨Float.ofScientific m s e⟩⟩
end Q

/-- Rename a quantity's unit. Only `canon%` uses this, after checking that both
names have the same factors. -/
def recast {a α} (d : Dim) (x : Q a α) : Q d α := ⟨x.val⟩

instance : ToInt (Q Dim.one Float) := ⟨fun x => ToInt.int x.val⟩
instance : Summable (Q d Float) := { zero := 0 }
instance : Summable (Q d LinExpr) := { zero := 0 }

/-! What the model language expands into. The argument `u` is a unit, used only
for its type. -/
def one : Q Dim.one Float := ⟨1⟩
def tag {d α} (_u : Q d Float) (x : α) : Q d α := ⟨x⟩
def strip {d} (_u : Q d Float) (x : Q d Float) : Float := x.val
def expect {d α} (_u : Q d Float) (x : Q d α) : Q d α := x

def checkRel {d} (l : Q d Float) (rel : Rel) (r : Q d Float) : Bool := holds l.val rel r.val

def constrain {d α β} [ToLin α] [ToLin β] (name : String) (l : Q d α) (rel : Rel)
    (r : Q d β) : ModelM Unit :=
  addRow name l.val rel r.val

def column {d} (_u : Q d Float) (name : String) (lo hi : Option (Q d Float))
    (integer : Bool) : ModelM Unit :=
  addColumn name ((lo.map (·.val)).getD (-1.0/0.0)) ((hi.map (·.val)).getD (1.0/0.0)) integer

/-- Breakpoints share the unit of `x`; slopes carry the unit of result per `x`. -/
def quantityPiecewise {dx ds} (breaks : List (Q dx Float)) (slopes : List (Q ds Float))
    (x : Q dx LinExpr) : Q (Dim.mul ds dx) LinExpr :=
  ⟨piecewise (breaks.map (·.val)) (slopes.map (·.val)) x.val⟩

end AMPL
