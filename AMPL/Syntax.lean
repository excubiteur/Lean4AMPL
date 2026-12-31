import Lean
import AMPL.Units

/-! AMPL's model language as Lean syntax. -/
namespace AMPL
open Lean Elab Term Meta

/-! ### Cancelling units that depend on a set member

`(USD / uom[p]) * uom[p]` cannot be evaluated, because `uom[p]` is unknown.
`canon%` cancels it symbolically. Units without members are left alone. -/

private partial def factors (d : Expr) (power : Int) (acc : Array (Expr × Int)) :
    Array (Expr × Int) :=
  match d.consumeMData.getAppFnArgs with
  | (``Dim.mul, #[a, b]) => factors b power (factors a power acc)
  | (``Dim.inv, #[a]) => factors a (-power) acc
  | (``Dim.one, #[]) => acc
  | _ => match acc.findIdx? (·.1 == d) with
    | some i => acc.modify i fun (a, n) => (a, n + power)
    | none => acc.push (d, power)

private def canonical (d : Expr) : MetaM Expr := do
  let sorted := (factors d 1 #[]).qsort fun a b => toString a.1 < toString b.1
  let mut parts : Array Expr := #[]
  for (atom, n) in sorted do
    let one ← if n < 0 then mkAppM ``Dim.inv #[atom] else pure atom
    for _ in [0:n.natAbs] do parts := parts.push one
  let some first := parts[0]? | return mkConst ``Dim.one
  (parts.extract 1 parts.size).foldlM (fun a b => mkAppM ``Dim.mul #[a, b]) first

/-- The value of a unit, with a proof of `Dim.Is` for it. -/
private partial def evaluate (d : Expr) : MetaM Expr := do
  match d.consumeMData.getAppFnArgs with
  | (``Dim.mul, #[a, b]) => mkAppM ``Dim.Is.mul #[← evaluate a, ← evaluate b]
  | (``Dim.inv, #[a]) => mkAppM ``Dim.Is.inv #[← evaluate a]
  | (``Dim.one, #[]) => return mkConst ``Dim.Is.one
  | (``Dim.member, #[family, key]) => mkAppM ``Dim.Is.member #[family, key]
  | (``Dim.base, #[name, prime]) =>
    mkAppM ``Dim.Is.base #[name, ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, prime])]
  | _ => throwError "cannot cancel the unit {d}"

/-- A kernel-checkable proof that two ways of writing a unit agree. -/
private def proveSame (d e : Expr) : TermElabM Expr := do
  let left ← evaluate d
  let right ← evaluate e
  let values (proof : Expr) : MetaM (Expr × Expr) := do
    let type ← instantiateMVars (← inferType proof)
    let #[_, n, m] := type.getAppArgs | throwError "unexpected unit proof"
    return (n, m)
  let (n, m) ← values left
  let (n', m') ← values right
  let goal ← mkEq (← mkMul n m') (← mkMul n' m)
  let same ← elabTermEnsuringType (← `(by ac_rfl)) (some goal)
  synthesizeSyntheticMVars
  mkAppM ``Dim.Is.unique #[left, right, ← instantiateMVars same]

syntax (name := canonUnit) "canon% " term:max : term

@[term_elab canonUnit] def elabCanon : TermElab := fun stx type? => do
  let inner : Term := ⟨stx.getArg 1⟩
  let e ← elabTerm inner none
  synthesizeSyntheticMVars
  let type ← instantiateMVars (← inferType e)
  let e ← match type.consumeMData.getAppFnArgs with
    | (``AMPL.Q, #[d, _]) =>
      if d.hasExprMVar || (d.find? (·.isConstOf ``Dim.member)).isNone then pure e
      else
        let canon ← canonical d
        mkAppM ``AMPL.recast #[canon, e, ← proveSame d canon]
    | _ => pure e
  ensureHasType type? e

/-- Put every product and quotient into canonical units. -/
private def cancelling (s : Syntax) : MacroM Syntax :=
  s.rewriteBottomUpM fun t => do
    if t.getKind == `«term_*_» || t.getKind == `«term_/_» then
      let product : Term := ⟨t⟩
      return (← `(canon% $product)).raw
    else return t

declare_syntax_cat amplBinder
syntax ident " in " term : amplBinder
syntax "(" ident "," ident ")" " in " ident : amplBinder
syntax term : amplBinder
syntax (priority := high) term:max ".." term:max : amplBinder
syntax (priority := high) ident " in " term:max ".." term:max : amplBinder

declare_syntax_cat amplIndexing
declare_syntax_cat amplCond
syntax ident " in " term : amplCond
syntax term : amplCond
syntax "{" amplBinder,+ (" : " amplCond)? "}" : amplIndexing


declare_syntax_cat amplBound (behavior := symbol)
syntax ">=" term:max : amplBound
syntax "<=" term:max : amplBound
syntax &"binary" : amplBound
syntax &"integer" : amplBound
syntax ">" term:max : amplBound
declare_syntax_cat amplAttr (behavior := symbol)
syntax amplBound (",")? : amplAttr

declare_syntax_cat amplRel
syntax "<=" : amplRel
syntax ">=" : amplRel
syntax "=" : amplRel

declare_syntax_cat amplStmt (behavior := symbol)
syntax &"unit" ident ";" : amplStmt
syntax &"unit" ident "{" ident "}" ";" : amplStmt
syntax &"set" ident ";" : amplStmt
syntax &"set" ident " := " amplBinder ";" : amplStmt
syntax &"set" ident &"within" "{" ident "," ident "}" ";" : amplStmt
syntax &"set" ident "{" ident "}" &"within" ident ";" : amplStmt
syntax &"param" ident (amplIndexing)? (" [" term "]")? amplAttr* (&"default" term:66)? ";" : amplStmt
syntax &"var" ident (amplIndexing)? (" [" term "]")? amplAttr* ";" : amplStmt
syntax &"check" (amplIndexing)? ": " term:51 amplRel term:51 ";" : amplStmt
syntax &"minimize" ident (" [" term "]")? ": " term ";" : amplStmt
syntax &"maximize" ident (" [" term "]")? ": " term ";" : amplStmt
syntax &"subject" &"to" ident (amplIndexing)? ": " term:51 amplRel term:51 ";" : amplStmt

scoped syntax:66 "sum " amplIndexing ppSpace term:67 : term
scoped syntax:max (priority := high) term:max noWs "[" term,+ "]" : term
scoped syntax:max "<<" term:76,+ ";" term:76,+ ">>" ppSpace term:max : term
/-- A number with a unit, e.g. `100000 [USD/h]`. -/
scoped syntax:max num " [" term "]" : term
scoped syntax:max scientific " [" term "]" : term
/-- `loop` over an indexing expression, inside a `do` block. -/
syntax (name := boundSlice) "amplSlice% " ident ident ident : term

macro_rules
  | `($a[$is,*]) => is.getElems.foldlM (β := Term) (fun f i => `($f $i)) ⟨a⟩
  | `(<< $bs,* ; $ss,* >> $x) => `(AMPL.quantityPiecewise [$bs,*] [$ss,*] $x)
  | `($n:num [$u]) => `(AMPL.tag $u (OfNat.ofNat $n : Float))
  | `($n:scientific [$u]) => `(AMPL.tag $u ($n : Float))

/-- `(i,j) in LINKS`: a name already bound selects a slice, as in AMPL. -/
@[term_elab boundSlice] def elabSlice : TermElab := fun stx type? => do
  match stx with
  | `(amplSlice% $i $j $set) =>
    let lctx ← getLCtx
    let mut list ← `(AMPL.Pairs.elems $set)
    if (lctx.findFromUserName? i.getId).isSome then
      list ← `(List.filter (fun p => AMPL.sameMember p.1 $i) $list)
    if (lctx.findFromUserName? j.getId).isSome then
      list ← `(List.filter (fun p => AMPL.sameMember p.2 $j) $list)
    elabTerm list type?
  | _ => throwUnsupportedSyntax

/-- The list of elements a binder ranges over, and the pattern it binds. -/
private def split (b : TSyntax `amplBinder) : MacroM (Term × Term) := do
  match b with
  | `(amplBinder| $x:ident in $lo:term .. $hi:term) =>
    pure (← `(AMPL.Range.elems (AMPL.range $lo $hi)), x)
  | `(amplBinder| $x:ident in $s:term) => pure (← `(AMPL.Domain.elems $s), x)
  | `(amplBinder| ($i:ident, $j:ident) in $s:ident) =>
    pure (← `(amplSlice% $i $j $s), ← `(($i, $j)))
  | _ => Macro.throwErrorAt b "expected `i in S`"

private def condition : TSyntax `amplCond → MacroM Term
  | `(amplCond| $x:ident in $s:term) => `(List.contains $s $x)
  | `(amplCond| $c:term) => `(decide $c)
  | _ => Macro.throwUnsupported

private def unattr (a : TSyntax `amplAttr) : TSyntax `amplBound := ⟨a.raw.getArg 0⟩

macro_rules
  | `(sum {$bs,* $[: $cond]?} $body) => do
    let bs := bs.getElems
    let mut acc := body
    let mut inner := true
    for b in bs.reverse do
      let (list, pat) ← split b
      let list ← match cond, inner with
        | some c, true => `(List.filter (fun $pat => $(← condition c)) $list)
        | _, _ => pure list
      acc ← `(AMPL.total $list (fun $pat => canon% ($acc)))
      inner := false
    pure acc

/-- Wrap `body` in one `for` loop per binder. Returns the loops and the key. -/
private def loops (ix : Option (TSyntax `amplIndexing))
    (body : Array Term → MacroM (TSyntax `doElem)) : MacroM (TSyntax `doElem) := do
  let binders : Array (TSyntax `amplBinder) ← match ix with
    | none => pure #[]
    | some stx => match stx with
      | `(amplIndexing| {$bs,* $[: $_]?}) => pure bs.getElems
      | _ => Macro.throwUnsupported
  let mut parts : Array (Term × Term) := #[]
  let mut keys : Array Term := #[]
  for h : n in [0:binders.size] do
    let b := binders[n]'h.upper
    let dummy := mkIdentFrom b (Name.mkSimple s!"ampl_key{n}")
    let (list, pat) ← match b with
      | `(amplBinder| $_:ident in $_:term .. $_:term) => split b
      | `(amplBinder| $_:ident in $_:term) => split b
      | `(amplBinder| ($_:ident, $_:ident) in $_:ident) => split b
      | `(amplBinder| $lo:term .. $hi:term) =>
        pure (← `(AMPL.Range.elems (AMPL.range $lo $hi)), (dummy : Term))
      | `(amplBinder| $s:term) => pure (← `(AMPL.Domain.elems $s), (dummy : Term))
      | _ => Macro.throwUnsupported
    parts := parts.push (list, pat)
    keys := keys.push (← `(AMPL.Key.key $pat))
  let mut acc ← body keys
  for (list, pat) in parts.reverse do
    acc ← `(doElem| for $pat:term in $list do $acc:doElem)
  pure acc

private def joined (keys : Array Term) : MacroM Term :=
  do
    let nil ← `(([] : List String))
    keys.foldlM (fun (a k : Term) => `($a ++ $k)) nil

/-- The domains of an indexing expression, for building `param`s and `var`s. -/
private def domains (ix : Option (TSyntax `amplIndexing)) : MacroM (Array Term) := do
  let some stx := ix | return #[]
  let `(amplIndexing| {$bs,* $[: $_]?}) := stx | Macro.throwUnsupported
  bs.getElems.mapM fun b => do
    match b with
    | `(amplBinder| $lo:term .. $hi:term) => `(AMPL.range $lo $hi)
    | `(amplBinder| $_:ident in $lo:term .. $hi:term) => `(AMPL.range $lo $hi)
    | `(amplBinder| $_:ident in $s:term) => pure s
    | `(amplBinder| ($_:ident, $_:ident) in $s:ident) => pure s
    | `(amplBinder| $s:term) => pure s
    | _ => Macro.throwUnsupported

private def curried (doms : Array Term) (leaf : Term → MacroM Term) : MacroM Term := do
  let keys ← doms.mapIdxM fun n d =>
    pure (mkIdentFrom d (Name.mkSimple s!"ampl_k{n}"))
  let mut acc ← leaf (← joined (keys.map fun k => (k : Term)))
  for (d, k) in (doms.zip keys).reverse do
    acc ← `(AMPL.Domain.build $d (fun $k:ident => $acc))
  pure acc

/-- Does the unit mention one of the names the indexing binds? -/
private def dependsOn (unit : Term) (ix : Option (TSyntax `amplIndexing)) : Bool :=
  let names : Array Name := match ix with
    | none => #[]
    | some stx => (stx.raw.getArg 1).getSepArgs.filterMap fun b =>
      if (b.getArg 0).isIdent then some (b.getArg 0).getId else none
  (unit.raw.find? fun s => s.isIdent && names.contains s.getId).isSome

/-- Like `curried`, but with a result type that may depend on the members. -/
private def dependent (ix : Option (TSyntax `amplIndexing))
    (leaf : Term → MacroM Term) : MacroM Term := do
  let some stx := ix | Macro.throwUnsupported
  let binders ← (stx.raw.getArg 1).getSepArgs.mapM fun b => do
    match (⟨b⟩ : TSyntax `amplBinder) with
    | `(amplBinder| $x:ident in $lo:term .. $hi:term) => pure (x, ← `(AMPL.range $lo $hi))
    | `(amplBinder| $x:ident in $s:term) => pure (x, s)
    | _ => Macro.throwErrorAt b "a per-member unit needs binders of the form `i in S`"
  let keys ← binders.mapM fun (x, _) => `(AMPL.Key.key $x)
  let mut acc ← leaf (← joined keys)
  for (x, s) in binders.reverse do
    acc ← `(fun ($x : AMPL.Elem $s) => $acc)
  pure acc

private def arity (doms : Array Term) : MacroM Term := do
  doms.foldlM (fun a d => `($a + AMPL.width $d)) (← `(0))

private def relation : TSyntax `amplRel → MacroM Term
  | `(amplRel| <=) => `(AMPL.Rel.le)
  | `(amplRel| >=) => `(AMPL.Rel.ge)
  | `(amplRel| =) => `(AMPL.Rel.eq)
  | _ => Macro.throwUnsupported

private def nthPrime (i : Nat) : Nat :=
  let primes := (List.range 1000).filter fun n =>
    n ≥ 2 && (List.range (n - 2)).all fun k => n % (k + 2) != 0
  primes.getD i 0

/-- The unit of a declaration; without `[...]` it is dimensionless. -/
private def unitTerm (u : Option Term) : MacroM Term :=
  match u with
  | some u => pure u
  | none => `(AMPL.one)

private def statement (units : Array String) (s : TSyntax `amplStmt) : MacroM (Array (TSyntax `doElem)) := do
  let str (i : Ident) : StrLit := quote i.getId.toString
  match s with
  | `(amplStmt| unit $n:ident {$s:ident} ;) =>
    return #[← `(doElem| let $n:ident : (i : AMPL.Elem $s) →
      AMPL.Q (AMPL.Dim.member $(str n) (AMPL.Key.key i)) Float := fun _ => ⟨1⟩)]
  | `(amplStmt| unit $n:ident ;) =>
    let some i := units.findIdx? (· == n.getId.toString) | Macro.throwUnsupported
    let prime : NumLit := quote (nthPrime i)
    return #[← `(doElem| let $n:ident : AMPL.Q (AMPL.Dim.base $(str n) $prime) Float := ⟨1⟩)]
  | `(amplStmt| set $n:ident ;) =>
    return #[← `(doElem| let $n:ident ← AMPL.getSet $(str n))]
  | `(amplStmt| set $n:ident := $r:amplBinder ;) =>
    let `(amplBinder| $lo:term .. $hi:term) := r | Macro.throwErrorAt r "expected `lo..hi`"
    return #[← `(doElem| let $n:ident := AMPL.range $lo $hi)]
  | `(amplStmt| set $n:ident within {$a:ident, $b:ident} ;) =>
    return #[← `(doElem| let $n:ident ← AMPL.getPairs $(str n) $a $b)]
  | `(amplStmt| set $n:ident {$i:ident} within $w:ident ;) =>
    return #[← `(doElem| let $n:ident ← AMPL.indexedSet $(str n) $i $w)]
  | `(amplStmt| param $n:ident $[$ix:amplIndexing]? $[[$u:term]]? $attrs:amplAttr* $[default $d:term]? ;) =>
    let unit ← unitTerm u
    let doms ← domains ix
    let dflt ← match d with | some d => `(some (AMPL.strip $unit $d)) | none => `(none)
    let ar ← arity doms
    let perMember := dependsOn unit ix
    if perMember && d.isSome then
      Macro.throwError "`default` is not supported with a per-member unit"
    let table := mkIdentFrom n (n.getId.appendAfter "_table")
    let fetch ← `(doElem| let $table:ident ← AMPL.getTable $(str n) $ar $dflt)
    -- `full` holds exactly the indexing set: a read outside it gives NaN
    let full := mkIdentFrom n (n.getId.appendAfter "_full")
    let vals := mkIdentFrom n (n.getId.appendAfter "_values")
    let fill ← loops ix fun keys => do
      let key ← joined keys
      `(doElem| do
          AMPL.require (($table).1.contains $key || ($table).2.isSome)
            ("no value for " ++ AMPL.label $(str n) $key)
          $full:ident := ($full).insert $key (($table).1.getD $key (($table).2.getD 0)))
    let leaf := fun key : Term => `(AMPL.tag $unit (($vals).getD $key (0.0/0.0)))
    let value ← if perMember then dependent ix leaf else curried doms leaf
    let mut out := #[fetch, ← `(doElem| let mut $full:ident : AMPL.Table := {}), fill,
      ← `(doElem| let $vals:ident := $full), ← `(doElem| let $n:ident := $value)]
    for a in attrs do
      out := out.push (← loops ix fun keys => do
        let at_ ← `(AMPL.tag $unit (($vals).getD $(← joined keys) (0.0/0.0)))
        let ok ← match unattr a with
          | `(amplBound| >= $e) => `(decide ($at_ ≥ $e))
          | `(amplBound| <= $e) => `(decide ($at_ ≤ $e))
          | `(amplBound| > $e) => `(decide ($at_ > $e))
          | `(amplBound| integer) => `(($at_).val == Float.floor ($at_).val)
          | `(amplBound| binary) => `($at_ == 0 || $at_ == 1)
          | _ => Macro.throwUnsupported
        `(doElem| AMPL.require $ok
            ("restriction violated: " ++ AMPL.label $(str n) $(← joined keys))))
    return out
  | `(amplStmt| var $n:ident $[$ix:amplIndexing]? $[[$u:term]]? $attrs:amplAttr* ;) =>
    let unit ← unitTerm u
    let doms ← domains ix
    let leaf := fun key : Term =>
      `(AMPL.tag $unit (AMPL.LinExpr.var (AMPL.label $(str n) $key)))
    let value ← if dependsOn unit ix then dependent ix leaf else curried doms leaf
    let mut lo ← `(none)
    let mut hi ← `(none)
    let mut int ← `(false)
    for a in attrs do
      match unattr a with
      | `(amplBound| >= $e) => lo ← `(some $e)
      | `(amplBound| <= $e) => hi ← `(some $e)
      | `(amplBound| integer) => int ← `(true)
      | `(amplBound| binary) => lo ← `(some 0); hi ← `(some (AMPL.tag $unit (1 : Float))); int ← `(true)
      | _ => Macro.throwUnsupported
    let add ← loops ix fun keys => do
      `(doElem| AMPL.column $unit (AMPL.label $(str n) $(← joined keys)) $lo $hi $int)
    return #[← `(doElem| let $n:ident := $value), add]
  | `(amplStmt| check $[$ix:amplIndexing]? : $l $r:amplRel $e ;) =>
    let rel ← relation r
    return #[← loops ix fun _ => `(doElem| AMPL.require (AMPL.checkRel $l $rel $e) "check failed")]
  | `(amplStmt| minimize $_:ident $[[$u:term]]? : $e ;) =>
    let e ← match u with | some u => `(AMPL.expect $u $e) | none => pure e
    return #[← `(doElem| AMPL.setObjective false ($e).val)]
  | `(amplStmt| maximize $_:ident $[[$u:term]]? : $e ;) =>
    let e ← match u with | some u => `(AMPL.expect $u $e) | none => pure e
    return #[← `(doElem| AMPL.setObjective true ($e).val)]
  | `(amplStmt| subject to $n:ident $[$ix:amplIndexing]? : $l $r:amplRel $e ;) =>
    let rel ← relation r
    return #[← loops ix fun keys => do
      `(doElem| AMPL.constrain (AMPL.label $(str n) $(← joined keys)) $l $rel $e)]
  | _ => Macro.throwUnsupported

scoped syntax (name := modelCmd) "model " ident " where" amplStmt* : command

macro_rules
  | `(model $name where $stmts*) => do
    let mut body : Array (TSyntax `doElem) := #[]
    let units := stmts.filterMap fun s => match s with
      | `(amplStmt| unit $n:ident ;) => some n.getId.toString
      | _ => none
    unless units.toList.eraseDups.length == units.size do
      Macro.throwError "a unit is declared twice"
    for s in stmts do body := body ++ (← statement units ⟨← cancelling s⟩)
    body := body.push (← `(doElem| pure ()))
    `(def $name : AMPL.Model := do $[$body:doElem]*)

end AMPL
