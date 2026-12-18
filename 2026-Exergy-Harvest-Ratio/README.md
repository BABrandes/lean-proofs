# Prosperity and the Exergy Harvest Ratio

A Lean 4 companion to Benedikt Axel Brandes, *Prosperity and the Exergy Harvest Ratio*, [SSRN preprint 7804398](https://ssrn.com/abstract=7804398), dated 9 December 2026.

For a finite set of technologies, what fraction of the delivered exergy is available after the harvest pays for itself? The formalization starts with delivered fluxes and positive harvest ratios. It derives the shares, their weighted harmonic mean, and the prosperity law

$$
\frac{1}{\varepsilon_{\mathrm{eff}}}=\sum_i\frac{s_i}{\varepsilon_i},
\qquad
\Pi=\kappa\left[J\left(1-\frac{1}{\varepsilon_{\mathrm{eff}}}\right)-J_{\min}\right].
$$

Start with [the central proof](ExergyHarvestRatio/Mix.lean) or use the [theorem index and assumptions](docs/Theorems.md) to follow the supplement in order. The thermodynamic laws, stability conditions, and economic model are hypotheses. Lean checks the mathematical deductions from them.

## Reproduce the checks

With [Elan](https://github.com/leanprover/elan) and Git installed, run these commands from the project root. The first run downloads dependencies. Lean and Mathlib are pinned to 4.19.0.

```sh
lake exe cache get
lake build ExergyHarvestRatio Tests
lake env lean Tests/Audit.lean
```

If macOS rejects the compiled cache helper with a missing `SG_READ_ONLY` flag, use `lake env lean --run .lake/packages/mathlib/Cache/Main.lean get` for the first command. The proofs use Lean's kernel in either case.

The [audit](Tests/Audit.lean) checks that every library module is imported and rejects safe declarations that depend on unapproved axioms. Standard Lean dependencies include `propext`, `Classical.choice`, and `Quot.sound`. The library declares no additional axioms.

## Read and reuse

| Path | Purpose |
| --- | --- |
| [ExergyHarvestRatio.lean](ExergyHarvestRatio.lean) | Import the complete library |
| [ExergyHarvestRatio/](ExergyHarvestRatio/) | Proofs grouped by mathematical subject |
| [Tests/Transfer.lean](Tests/Transfer.lean) | Section 7 transfer at fixed flux and fixed labor |
| [Tests/Examples.lean](Tests/Examples.lean) | Exact two-technology example |
| [docs/Theorems.md](docs/Theorems.md) | Correspondence with the paper and scope of each result |
| [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json) | Compiler, build targets and locked dependency revisions |
| [.github/workflows/lean.yml](../.github/workflows/lean.yml) | Build and audit on pushes and pull requests |

The example assigns equal output to technologies with ratios 2 and 10. The effective ratio is 10/3. Of 100 units delivered, 30 go to harvesting and 70 remain. At a subsistence requirement of 70, prosperity is exactly zero.

To inspect a statement in a Lean editor, open this project folder and try

```lean
import ExergyHarvestRatio
open ExergyHarvestRatio

#check Mix.stationary_law
#check Mix.prosperous_iff
#check Mix.labor_limit
```

The [preprint and supplement](Manuscript/ssrn-7804398.pdf) are included for reference. The proofs build independently of the PDF.

## License

The Lean proofs, tests, build configuration and documentation in this repository are licensed under the [Apache License 2.0](LICENSE). This license does not cover the manuscript *Prosperity and the Exergy Harvest Ratio* or its figures. Third-party dependencies retain their own licenses.
