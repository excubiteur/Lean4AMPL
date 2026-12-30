# AMPL in Lean 4

The five AMPL book examples from CppUtils26/src/Examples/AMPL.

Needs elan (the toolchain is pinned in `lean-toolchain`) and the `highs`
executable on PATH, or named by the `HIGHS` environment variable.

    lake build
    lake exe transp3      # also multmip1 multmip3 steelpl2 sched

Run from this folder: data is read from `data/*.dat`.

`lake build` also checks the unit rules; `lake exe units` solves a model that
uses them.

## Units of measure

A model names its units and attaches them to `param`, `var` and objectives:

```lean
model steel where
  unit ton;
  unit h;
  unit USD;
  set PROD;
  param rate {PROD} [ton/h] > 0;
  param profit {PROD} [USD/ton];
  param avail [h] >= 0;
  var Make {PROD} [ton] >= 0, <= 6000 [ton];
  maximize Total [USD]: sum {p in PROD} profit[p] * Make[p];
  subject to Time: sum {p in PROD} (1 / rate[p]) * Make[p] <= avail;
```

The unit is part of each value's type, so a mismatch does not compile.
Multiplication and division compute the unit; addition, subtraction, bounds,
`check` and constraints need the same one. A bare number scales a quantity, `0`
has every unit, and other numbers need one (`100000 [USD/h]`), including a
`default`. A declaration without `[...]` is dimensionless. Range bounds such as
`1..T` must be dimensionless.

`.dat` files hold plain numbers, read in the declared units, and the solution is
reported in them too. There is no conversion between units: `ton` and `kg` are
unrelated unless a model multiplies by a `param` of unit `kg/ton`.

- `AMPL/Syntax.lean`: the model language
- `AMPL/Core.lean`: sets, parameters, linear expressions
- `AMPL/Units.lean`: quantities and units
- `AMPL/Data.lean`: `.dat` reader
- `AMPL/Solve.lean`: LP file writer and HiGHS driver

Differences from AMPL: compound bounds and breakpoints need parentheses,
e.g. `>= (a[i] + 1)`; `.dat` comments are `#` only.
