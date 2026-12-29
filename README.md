# AMPL in Lean 4

The five AMPL book examples from CppUtils26/src/Examples/AMPL.

Needs elan (the toolchain is pinned in `lean-toolchain`) and the `highs`
executable on PATH, or named by the `HIGHS` environment variable.

    lake build
    lake exe transp3      # also multmip1 multmip3 steelpl2 sched

Run from this folder: data is read from `data/*.dat`.

- `AMPL/Syntax.lean`: the model language
- `AMPL/Core.lean`: sets, parameters, linear expressions
- `AMPL/Data.lean`: `.dat` reader
- `AMPL/Solve.lean`: LP file writer and HiGHS driver

Differences from AMPL: compound bounds and breakpoints need parentheses,
e.g. `>= (a[i] + 1)`; `.dat` comments are `#` only.
