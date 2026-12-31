import AMPL
open AMPL

/-! Where to sell limited stock. Each product is counted in its own unit and
each country prices in its own currency. -/

model exportSales where
  unit USD;
  set COUNTRY;
  set PROD;
  unit cur {COUNTRY};
  unit uom {PROD};

  param stock {p in PROD} [uom[p]] >= 0;
  param demand {k in COUNTRY, p in PROD} [uom[p]] >= 0;
  param price {k in COUNTRY, p in PROD} [cur[k] / uom[p]] >= 0;
  param fx {k in COUNTRY} [USD / cur[k]] > 0;

  var Sell {k in COUNTRY, p in PROD} [uom[p]] >= 0, <= demand[k,p];

  maximize Revenue [USD]:
    sum {k in COUNTRY, p in PROD} fx[k] * price[k,p] * Sell[k,p];

  subject to Stock {p in PROD}:
    sum {k in COUNTRY} Sell[k,p] <= stock[p];

def main : IO Unit := do
  let sol ← solve exportSales (← Data.load "data/export.dat")
  IO.println s!"export {sol.objective} (reference 75.11)"
  for k in ["SG", "MY", "AU"] do
    IO.println s!"  {k}: {sol.value "Sell" [k, "APPLE"]} apples, {sol.value "Sell" [k, "RICE"]} g rice"
