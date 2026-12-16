# The Chemical Stiffness of Adsorbed Layers
## From Isotherms to Rate Laws

Lean 4 companion to Benedikt Axel Brandes, *The chemical stiffness of adsorbed layers: from isotherms to rate laws*, Phys. Chem. Chem. Phys., 2026, [doi:10.1039/d6cp03824g](https://doi.org/10.1039/d6cp03824g). Equation numbers refer to the published article; references beginning with S refer to its supplementary information. To cite this work, see [CITATION.cff](CITATION.cff).

The starting point is a dimensionless chemical potential at fixed temperature. For one species the stiffness is its logarithmic derivative with respect to amount. The ideal term contributes exactly one.

$$
S(x)=x\,\frac{d}{dx}\left(\frac{\mu(x)}{RT}\right)=1+\Xi(x)+\Psi(x).
$$

[Model.lean](Proofs/Model.lean) proves this decomposition and integrates the stiffness between positive equilibrium amounts. [Rates.lean](Proofs/Rates.lean) integrates the two excesses along a common path and substitutes them into the assumed isothermal rate law. The [claim index](docs/Theorems.md) records the correspondence to the paper, hypotheses, scope and a critical-point qualification for S5.8.

### Explore the proofs

| Question | Entry point |
| --- | --- |
| What does the choice of site statistics change? | [Layers](Proofs/Layers.lean) and [Consequences](Proofs/Consequences.lean) |
| What can the two ends of an isotherm rule out? | [Endpoints](Proofs/Endpoints.lean) and [Classification](Proofs/Classification.lean) |
| Why distinguish linear Temkin from the complete curve? | [Temkin](Proofs/Temkin.lean) |
| How does the BET stack determine occupancy and stiffness? | [Film](Proofs/Film.lean) |
| Which transformations underlie the Pt(111) and Ni(111) examples? | [Measurements](Proofs/Measurements.lean) |

The [examples](Tests/Examples.lean) use exact real arithmetic. For instance, Tóth with order 3/2 passes the dilute slope test, but no whole-number demand cancels its ceiling divergence under independent vacancies.

### Reproduce the checks

Install Git and [Elan](https://lean-lang.org/install/). From this folder, run the following commands for a fresh checkout. Lean and Mathlib are pinned to 4.19.0. The interpreter runs the cache helper without invoking a native cache executable.

```sh
lake build Cache.Main
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.NormNum
lake build
lake env lean Tests/Audit.lean
```

With the dependencies already installed, repeat the last two commands. The [audit](Tests/Audit.lean) checks that all section files are imported and rejects axiom dependencies outside `propext`, `Quot.sound` and `Classical.choice`. The library has 90 explicitly named theorems. Lean also generates auxiliary theorem declarations, which the audit includes in its count.

In a Lean editor, inspect the exact hypotheses with

```lean
import Proofs
open Proofs

#check decomposition
#check isotherm
#check endpoint_test
#check rate_from_stiffness
#print axioms Toth.noninteger
```

### Scope and license

These are conditional mathematical results. The configuration model, validity of the kinetic ansatz and experimental assumptions require scientific review. The computations do not fit measured data. See the [claim index](docs/Theorems.md) for the limits of each section.

The proof code, tests, configuration and documentation use the [Apache License 2.0](LICENSE). The manuscript and its figures are excluded. The build is independent of the local PDF.
