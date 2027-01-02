import Lean
import AMPL.Units

/-! AMPL's model language as Lean syntax. -/
namespace AMPL
open Lean Elab Term Meta

/-! ### The one type-directed step

A sum of `price[p] * sold[p]` has no type until each product is reduced to one
unit, and Lean does not cancel units by unfolding. `unit%` rewrites a unit in a
fixed order. Lean's kernel checks the rewriting, by `ampl_unit`. -/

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

/-- `e` with its unit in canonical form, if it is a quantity. -/
private def normalised (e : Expr) : TermElabM Expr := do
  let type ← instantiateMVars (← inferType e)
  match type.consumeMData.getAppFnArgs with
  | (``AMPL.Q, #[d, _]) =>
    let canon ← canonical d
    if d.hasExprMVar || canon == d then pure e
    else
      let same ← elabTermEnsuringType (← `(by ampl_unit)) (some (← mkEq d canon))
      synthesizeSyntheticMVars
      mkAppM ``AMPL.recast #[canon, e, ← instantiateMVars same]
  | _ => pure e

syntax (name := unitNormal) "unit% " term:max : term

@[term_elab unitNormal] def elabUnitNormal : TermElab := fun stx type? => do
  let inner : Term := ⟨stx.getArg 1⟩
  let e ← elabTerm inner none
  -- settle bare numerals too, as in `1 / rate`, so the unit is known
  synthesizeSyntheticMVarsNoPostponing
  ensureHasType type? (← normalised e)

/-! A read of an indexed `param` or `var` puts the members into the unit, which
can take it out of the canonical order: `a[q,p]` against `a[p,q]` with a unit
`u[p] * u[q]`. So each read is normalised too. Unlike `unit%`, this forces no
pending elaboration, which would fix the type of a bare numeral nearby. -/
syntax (name := unitRead) "unitRead% " term:max : term

@[term_elab unitRead] def elabUnitRead : TermElab := fun stx type? => do
  let inner : Term := ⟨stx.getArg 1⟩
  let e ← elabTerm inner none
  ensureHasType type? (← normalised e)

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
scoped syntax:max (name := piecewiseTerm) "<<" term:76,+ ";" term:76,+ ">>" ppSpace term:max : term
/-- A number with a unit, e.g. `100000 [USD/h]`. -/
scoped syntax:max num " [" term "]" : term
scoped syntax:max scientific " [" term "]" : term
/-- `loop` over an indexing expression, inside a `do` block. -/
syntax (name := boundSlice) "amplSlice% " ident ident ident : term

/-- Put every product and quotient into canonical units. -/
private def cancelling (s : Syntax) : MacroM Syntax :=
  s.rewriteBottomUpM fun t => do
    if t.getKind == `«term_*_» || t.getKind == `«term_/_» || t.getKind == ``piecewiseTerm then
      let product : Term := ⟨t⟩
      return (← `(unit% $product)).raw
    else return t

macro_rules
  | `($a[$is,*]) => do
    let read ← is.getElems.foldlM (β := Term) (fun f i => `($f $i (by ampl_mem))) ⟨a⟩
    `(unitRead% ($read))
  | `(<< $bs,* ; $ss,* >> $x) => `(AMPL.quantityPiecewise [$bs,*] [$ss,*] $x)
  | `($n:num [$u]) => `(AMPL.tag $u (OfNat.ofNat $n : Float))
  | `($n:scientific [$u]) => `(AMPL.tag $u ($n : Float))

/-- `(i,j) in LINKS`: a name already bound selects a slice, as in AMPL. -/
@[term_elab boundSlice] def elabSlice : TermElab := fun stx type? => do
  match stx with
  | `(amplSlice% $i $j $set) =>
    let lctx ← getLCtx
    let mut list ← `(List.attach (AMPL.Domain.elems $set))
    if (lctx.findFromUserName? i.getId).isSome then
      list ← `(List.filter (fun q => AMPL.sameMember q.val.1 $i) $list)
    if (lctx.findFromUserName? j.getId).isSome then
      list ← `(List.filter (fun q => AMPL.sameMember q.val.2 $j) $list)
    elabTerm list type?
  | _ => throwUnsupportedSyntax

/-- One binder of an indexing expression: the set it ranges over, its members
each with a proof of membership, and the names it binds. -/
private structure Bound where
  set : Term
  list : Term
  names : Array Ident
  values : Array Term

/-- `q` is the fresh name of a member with its proof. -/
private def split (b : TSyntax `amplBinder) (q : Ident) : MacroM Bound := do
  let value ← `(Subtype.val $q)
  let all (d : Term) : MacroM Term := `(List.attach (AMPL.Domain.elems $d))
  let one (d : Term) (x : Array Ident) : MacroM Bound := do
    pure ⟨d, ← all d, x, x.map fun _ => value⟩
  match b with
  | `(amplBinder| $x:ident in $lo:term .. $hi:term) => one (← `(AMPL.range $lo $hi)) #[x]
  | `(amplBinder| $x:ident in $s:term) => one s #[x]
  | `(amplBinder| ($i:ident, $j:ident) in $s:ident) =>
    pure ⟨s, ← `(amplSlice% $i $j $s), #[i, j],
      #[← `(Prod.fst (Subtype.val $q)), ← `(Prod.snd (Subtype.val $q))]⟩
  | `(amplBinder| $lo:term .. $hi:term) => one (← `(AMPL.range $lo $hi)) #[]
  | `(amplBinder| $s:term) => one s #[]
  | _ => Macro.throwUnsupported

/-- Bring the names and the membership proof of a binder into scope. -/
private def Bound.scope (b : Bound) (q : Ident) (body : Term) : MacroM Term := do
  let mut acc ← `(have := AMPL.Domain.mem $(b.set) (Subtype.val $q) (Subtype.property $q); $body)
  for (x, v) in (b.names.zip b.values).reverse do
    acc ← `(let $x:ident := $v; $acc)
  pure acc

private def condition : TSyntax `amplCond → MacroM Term
  | `(amplCond| $x:ident in $s:term) => `(AMPL.has $s $x)
  | `(amplCond| $c:term) => `(decide $c)
  | _ => Macro.throwUnsupported

private def unattr (a : TSyntax `amplAttr) : TSyntax `amplBound := ⟨a.raw.getArg 0⟩

macro_rules
  | `(sum {$bs,* $[: $cond]?} $body) => do
    let bs := bs.getElems
    let mut acc := body
    let mut inner := true
    for _h : n in [0:bs.size] do
      let m := bs.size - 1 - n
      let some b := bs[m]? | Macro.throwUnsupported
      let q := mkIdentFrom b (← Macro.addMacroScope (Name.mkSimple s!"ampl_q{m}"))
      let bound ← split b q
      let list ← match cond, inner with
        | some c, true =>
          let test ← bound.scope q (← condition c)
          `(List.filter (fun $q => $test) $(bound.list))
        | _, _ => pure bound.list
      let inside ← bound.scope q (← `(unit% ($acc)))
      acc ← `(AMPL.total $list (fun $q => $inside))
      inner := false
    pure acc

/-- The binders and the condition of an indexing expression. -/
private def indexing (ix : Option (TSyntax `amplIndexing)) :
    MacroM (Array (TSyntax `amplBinder) × Option (TSyntax `amplCond)) := do
  let some stx := ix | return (#[], none)
  let `(amplIndexing| {$bs,* $[: $cond]?}) := stx | Macro.throwUnsupported
  return (bs.getElems, cond)

/-- Wrap `body` in one `for` loop per binder, skipping what fails the condition.
`body` is given the key of each binder. -/
private def loops (ix : Option (TSyntax `amplIndexing))
    (body : Array Term → MacroM (TSyntax `doElem)) : MacroM (TSyntax `doElem) := do
  let (binders, cond) ← indexing ix
  let mut parts : Array (Ident × Bound) := #[]
  let mut keys : Array Term := #[]
  for h : n in [0:binders.size] do
    let b := binders[n]'h.upper
    let q := mkIdentFrom b (← Macro.addMacroScope (Name.mkSimple s!"ampl_q{n}"))
    parts := parts.push (q, ← split b q)
    keys := keys.push (← `(AMPL.Key.key (Subtype.val $q)))
  let mut acc ← body keys
  if let some c := cond then
    let test ← condition c
    acc ← `(doElem| if $test:term then $acc:doElem)
  for (q, bound) in parts.reverse do
    for (x, v) in (bound.names.zip bound.values).reverse do
      acc ← `(doElem| do
        let $x:ident := $v
        $acc:doElem)
    acc ← `(doElem| for $q:ident in $(bound.list) do
      have := AMPL.Domain.mem $(bound.set) (Subtype.val $q) (Subtype.property $q)
      $acc:doElem)
  pure acc

private def joined (keys : Array Term) : MacroM Term :=
  do
    let nil ← `(([] : List String))
    keys.foldlM (fun (a k : Term) => `($a ++ $k)) nil

/-- The domains of an indexing expression, for building `param`s and `var`s.
Those do not support a condition. -/
private def domains (ix : Option (TSyntax `amplIndexing)) : MacroM (Array Term) := do
  let (binders, cond) ← indexing ix
  if let some c := cond then
    Macro.throwErrorAt c "a condition is supported only in `sum`, `subject to` and `check`"
  binders.mapM fun b => do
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
    acc ← `(fun ($x : AMPL.Elem $s) (_ : AMPL.Domain.Mem $s $x) => $acc)
  pure acc

private def arity (doms : Array Term) : MacroM Term := do
  doms.foldlM (fun a d => `($a + AMPL.width $d)) (← `(0))

private def relation : TSyntax `amplRel → MacroM Term
  | `(amplRel| <=) => `(AMPL.Rel.le)
  | `(amplRel| >=) => `(AMPL.Rel.ge)
  | `(amplRel| =) => `(AMPL.Rel.eq)
  | _ => Macro.throwUnsupported

/-- The unit of a declaration; without `[...]` it is dimensionless. -/
private def unitTerm (u : Option Term) : MacroM Term :=
  match u with
  | some u => pure u
  | none => `(AMPL.one)

private def statement (s : TSyntax `amplStmt) : MacroM (Array (TSyntax `doElem)) := do
  let str (i : Ident) : StrLit := quote i.getId.toString
  match s with
  | `(amplStmt| unit $n:ident {$s:ident} ;) =>
    return #[← `(doElem| let $n:ident : (i : AMPL.Elem $s) → AMPL.Domain.Mem $s i →
      AMPL.Q (AMPL.Dim.base $(str n) (AMPL.Key.key i)) Float := fun _ _ => ⟨1⟩)]
  | `(amplStmt| unit $n:ident ;) =>
    return #[← `(doElem| let $n:ident : AMPL.Q (AMPL.Dim.base $(str n) []) Float := ⟨1⟩)]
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
    let table := mkIdentFrom n (← Macro.addMacroScope (n.getId.appendAfter "_table"))
    let fetch ← `(doElem| let $table:ident ← AMPL.getTable $(str n) $ar $dflt)
    -- `full` holds exactly the indexing set, and reads need a proof of membership
    let full := mkIdentFrom n (← Macro.addMacroScope (n.getId.appendAfter "_full"))
    let vals := mkIdentFrom n (← Macro.addMacroScope (n.getId.appendAfter "_values"))
    let fill ← loops ix fun keys => do
      let key ← joined keys
      `(doElem| do
          AMPL.require (($table).1.contains $key || ($table).2.isSome)
            ("no value for " ++ AMPL.label $(str n) $key)
          $full:ident := ($full).insert $key (($table).1.getD $key (($table).2.getD 0)))
    let leaf := fun key : Term => `(AMPL.tag $unit (($vals).getD $key (0.0/0.0)))
    let perMember := dependsOn unit ix
    if perMember && d.isSome then
      Macro.throwError "`default` is not supported with a per-member unit"
    let value ← if perMember then dependent ix leaf else curried doms leaf
    let known ← `(doElem| AMPL.requireKnown $(str n) ($table).1 $full:ident)
    let mut out := #[fetch, ← `(doElem| let mut $full:ident : AMPL.Table := {}), fill, known,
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
    -- an integer scalar may bound a range, so keep its limits as proofs
    if ix.isNone && attrs.any (fun a => ((unattr a).raw.getArg 0).getAtomVal == "integer") then
      for a in attrs do
        let fact ← match unattr a with
          | `(amplBound| >= $e) => pure (some (← `(AMPL.ToInt.int $e ≤ AMPL.ToInt.int $n)))
          | `(amplBound| > $e) => pure (some (← `(AMPL.ToInt.int $e < AMPL.ToInt.int $n)))
          | _ => pure none
        if let some fact := fact then
          let proof := mkIdentFrom n (← Macro.addMacroScope (n.getId.appendAfter "_bound"))
          let message : StrLit := quote s!"restriction violated: {n.getId}"
          let checked ← `(AMPL.ensure ($fact) $message)
          out := out.push (← `(doElem| let $proof:ident ← $checked:term))
          out := out.push (← `(doElem| have := PLift.down $proof))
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
    for s in stmts do body := body ++ (← statement ⟨← cancelling s⟩)
    body := body.push (← `(doElem| pure ()))
    `(def $name : AMPL.Model := do $[$body:doElem]*)

end AMPL
