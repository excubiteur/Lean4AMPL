# AMPL in Lean 4

If you come from Lean or type theory: this embeds a subset of the AMPL modelling
language in Lean 4 with macros. A `model` block elaborates to a program that
reads its data and builds a linear or mixed-integer program. Every quantity is
indexed by its unit, so dimensional analysis is done by type checking. The
indices range from declared units to units that depend on set members known
only when the data is read.

If you write software for a living: optimisation models answer questions such as
what to make, where to ship it and whom to assign. They are full of numbers in
different units, and a solver will happily add tons to hours. Here you write the
model in a notation close to AMPL, and a mismatch of units stops the build,
before any data is read or solver run. The data stays in plain `.dat` files and
the [HiGHS](https://highs.dev) solver does the solving.

The repository holds the five AMPL book examples from
CppUtils26/src/Examples/AMPL, followed by a companion study, `export`, in which
units depend on the data: every product has its own unit and every country its
own currency.

In plain terms, units as dependent types are units created at run time. A new
product in the `.dat` file brings its own unit with it, and the model needs no
change and no rebuild. Yet the compiler has already checked that the model never
mixes it with the unit of another product.

Needs elan (the toolchain is pinned in `lean-toolchain`) and the `highs`
executable on PATH, or named by the `HIGHS` environment variable.

    lake build
    lake exe transp3      # also multmip1 multmip3 steelpl2 sched
    lake exe export       # the companion study

Run from this folder: data is read from `data/*.dat`.

`lake build` also checks the unit rules; `lake exe units` solves a model that
uses them. `lake exe runtime` tests conditions, piecewise terms and the data
reader.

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

## A companion study: units that depend on the data

Classic AMPL models give a whole indexed parameter one unit. Sales across
countries do not fit: apples are counted singly and rice in grams, and each
country prices in its own currency. `Examples/Export.lean` decides where to sell
limited stock:

```lean
  unit USD;
  set COUNTRY;
  set PROD;
  unit cur {COUNTRY};
  unit uom {PROD};

  param price {k in COUNTRY, p in PROD} [cur[k] / uom[p]] >= 0;
  param fx {k in COUNTRY} [USD / cur[k]] > 0;
  var Sell {k in COUNTRY, p in PROD} [uom[p]] >= 0, <= demand[k,p];

  maximize Revenue [USD]:
    sum {k in COUNTRY, p in PROD} fx[k] * price[k,p] * Sell[k,p];
```

Here the types are dependent in earnest: the unit of `price[k,p]` mentions `k`
and `p`, which come from the `.dat` file. So one product's price cannot be
applied to another's quantity, apples cannot be added to grams of rice, and
revenue cannot skip the exchange rate. `Tests/Units.lean` checks that such
models are rejected. A new product or country is only new data.

A unit is a function from atoms (`ton`, or `uom` of one product) to integer
exponents (`AMPL/Units.lean`), so units cancel by integer arithmetic. The model
macros translate syntax into ordinary Lean functions, and Lean's type checker
does the checking. One step needs more: a sum of `price[p] * sold[p]` has no
type until each product is reduced, so `unit%` (in `AMPL/Syntax.lean`) writes
the exponents of each product in a fixed order. The kernel checks the rewrite.

Sets are types: a member of `ORIG` cannot be used where one of `DEST` belongs,
including when slicing a set of pairs.

Open ends: a per-member unit needs binders of the form `i in S` and takes no
`default`, and its mismatch errors are harder to read than those for fixed units.

## Indexing

Every read of a `param`, `var`, indexed set or per-member unit needs a proof
that the index is in the set. A model that could read outside an index set does
not compile.

```
cost {LINKS}      ... {i in ORIG, j in DEST} cost[i,j]     rejected: need not be a link
a {1..n}          ... {t in 1..n} a[t-1]                   rejected: a[0] when t = 1
Inv {PROD, 0..T}  ... {p in PROD, t in 1..T} Inv[p,t-1]    accepted
```

The proofs come from the binders, from membership in a parent set for a set
declared `within` it, and from linear arithmetic over range bounds. The limits of
an integer scalar, such as `param T integer > 0;`, are checked when the data is
loaded and then used in those proofs. A `check` does not supply one, and neither
does anything non-linear.

What the data itself must satisfy (members of the declared sets, a value for
every member, the restrictions and checks) is still verified when it is loaded.

A condition, as in `{i in S : i > 1}`, works in `sum`, `subject to` and `check`,
and is a compile error elsewhere. It does not help to prove an index is in its
set.

## Data

The data is read strictly. It is an error to give a value or member twice, to
give a key outside the indexing set, to leave a row incomplete or a statement
without its `;`, or to include a statement the model does not read.

## Files

- `AMPL/Syntax.lean`: the model language
- `AMPL/Core.lean`: sets, parameters, linear expressions
- `AMPL/Units.lean`: quantities and units
- `AMPL/Data.lean`: `.dat` reader
- `AMPL/Solve.lean`: LP file writer and HiGHS driver

Differences from AMPL: compound bounds and breakpoints need parentheses,
e.g. `>= (a[i] + 1)`; `.dat` comments are `#` only.