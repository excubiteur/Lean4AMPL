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
/-- A fraction of positive numbers in lowest terms: what a unit must be for units
to cancel. -/
structure Proper (d : Dim) : Prop where
  lowest : Nat.Coprime d.num d.den
  numPos : 0 < d.num
  denPos : 0 < d.den

private opaque memberUnit (family : String) (key : List String) : { d : Dim // Proper d } :=
  ⟨⟨1, 1⟩, Nat.gcd_self 1, Nat.one_pos, Nat.one_pos⟩

/-- The unit of one member of a set, such as one product. All that is known about
it is that it is a unit and that it equals itself. -/
@[reducible] def member (family : String) (key : List String) : Dim := (memberUnit family key).val

/-! `Is d n m` says that the unit `d` has the value `n / m`. `canon%` builds
these proofs, so the kernel checks every cancellation. -/
structure Is (d : Dim) (n m : Nat) : Prop extends Proper d where
  topPos : 0 < n
  bottomPos : 0 < m
  value : d.num * m = n * d.den

theorem Is.self {d : Dim} (h : Proper d) : Is d d.num d.den :=
  ⟨h, h.numPos, h.denPos, rfl⟩

theorem Is.member (family : String) (key : List String) :
    Is (Dim.member family key) (Dim.member family key).num (Dim.member family key).den :=
  .self (memberUnit family key).property

theorem Is.base (name : String) {prime : Nat} (h : 0 < prime) : Is (Dim.base name prime) prime 1 :=
  .self ⟨Nat.gcd_one_right prime, h, Nat.one_pos⟩

theorem Is.one : Is Dim.one 1 1 := .self ⟨Nat.gcd_self 1, Nat.one_pos, Nat.one_pos⟩

theorem Is.inv {a : Dim} {n m : Nat} (h : Is a n m) : Is (Dim.inv a) m n := by
  refine ⟨⟨h.lowest.symm, h.denPos, h.numPos⟩, h.bottomPos, h.topPos, ?_⟩
  show a.den * n = m * a.num
  rw [Nat.mul_comm a.den, Nat.mul_comm m, h.value]

theorem Is.mul {a b : Dim} {n m n' m' : Nat} (ha : Is a n m) (hb : Is b n' m') :
    Is (Dim.mul a b) (n * n') (m * m') := by
  have topPos : 0 < a.num * b.num := Nat.mul_pos ha.numPos hb.numPos
  have bottomPos : 0 < a.den * b.den := Nat.mul_pos ha.denPos hb.denPos
  have gPos : 0 < Nat.gcd (a.num * b.num) (a.den * b.den) := Nat.gcd_pos_of_pos_left _ topPos
  refine ⟨⟨Nat.coprime_div_gcd_div_gcd gPos, ?_, ?_⟩, Nat.mul_pos ha.topPos hb.topPos,
    Nat.mul_pos ha.bottomPos hb.bottomPos, ?_⟩
  · exact Nat.div_pos (Nat.le_of_dvd topPos (Nat.gcd_dvd_left _ _)) gPos
  · exact Nat.div_pos (Nat.le_of_dvd bottomPos (Nat.gcd_dvd_right _ _)) gPos
  · show a.num * b.num / _ * (m * m') = n * n' * (a.den * b.den / _)
    have whole : a.num * b.num * (m * m') = n * n' * (a.den * b.den) := by
      calc a.num * b.num * (m * m') = (a.num * m) * (b.num * m') := by ac_rfl
        _ = (n * a.den) * (n' * b.den) := by rw [ha.value, hb.value]
        _ = n * n' * (a.den * b.den) := by ac_rfl
    rw [Nat.div_mul_right_comm (Nat.gcd_dvd_left _ _), whole,
      Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]

/-- Two units with the same value are the same unit. -/
theorem Is.unique {a b : Dim} {n m n' m' : Nat} (ha : Is a n m) (hb : Is b n' m')
    (same : n * m' = n' * m) : a = b := by
  have cross : a.num * b.den = b.num * a.den := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha.bottomPos hb.bottomPos)
    calc a.num * b.den * (m * m') = (a.num * m) * (b.den * m') := by ac_rfl
      _ = (n * a.den) * (b.den * m') := by rw [ha.value]
      _ = (n * m') * (a.den * b.den) := by ac_rfl
      _ = (n' * m) * (a.den * b.den) := by rw [same]
      _ = (n' * b.den) * (a.den * m) := by ac_rfl
      _ = (b.num * m') * (a.den * m) := by rw [hb.value]
      _ = b.num * a.den * (m * m') := by ac_rfl
  have num : a.num = b.num := Nat.dvd_antisymm
    (ha.lowest.dvd_of_dvd_mul_right ⟨b.den, cross.symm⟩)
    (hb.lowest.dvd_of_dvd_mul_right ⟨a.den, cross⟩)
  have den : a.den = b.den := by
    rw [← num] at cross
    exact (Nat.eq_of_mul_eq_mul_left ha.numPos cross).symm
  cases a; cases b; simp_all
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

/-- Write a quantity's unit another way. It needs a proof that the two are the
same unit, which the kernel checks. -/
def recast {a α} (d : Dim) (x : Q a α) (_same : a = d) : Q d α := ⟨x.val⟩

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
