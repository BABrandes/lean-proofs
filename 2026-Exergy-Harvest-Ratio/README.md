# Prosperity and the Exergy Harvest Ratio

A Lean 4 companion to Benedikt Axel Brandes, *Prosperity and the Exergy Harvest Ratio*, [SSRN preprint 7804398](https://ssrn.com/abstract=7804398), dated 9 December 2026.

For a finite set of technologies, what fraction of the delivered exergy is available after the harvest pays for itself? The formalization starts with delivered fluxes and positive harvest ratios. It derives the shares, their weighted harmonic mean, and the prosperity law

$$
\frac{1}{\varepsilon_{\mathrm{eff}}}=\sum_i\frac{s_i}{\varepsilon_i},
\qquad
\Pi=\kappa\left[J\left(1-\frac{1}{\varepsilon_{\mathrm{eff}}}\right)-J_{\min}\right].
$$

## What Lean verifies

The [preprint and supplement](Manuscript/ssrn-7804398.pdf) give the scientific argument. The [theorem index](docs/Theorems.md) maps individual claims to Lean declarations. Each proof establishes a conclusion **if its hypotheses hold**.

For example, [`Mix.stationary_law`](ExergyHarvestRatio/Mix.lean) starts with a stationary balance and a rule for how much each technology invests in harvesting. Lean checks that the remainder gives the formula above. The choice to measure prosperity as a linear function of that remainder above subsistence is a modeling assumption.

| Part of the paper | What Lean proves | What the proof assumes or leaves open |
| --- | --- | --- |
| [Thermodynamics](ExergyHarvestRatio/Thermodynamics.lean) · S2 | Exergy is nonnegative under the stability inequalities. A score above the supremum of dead-state scores requires positive exergy. The proofs also bound cumulative input from below and show when maintenance requires positive input. | The balance laws, stability inequalities and identification of zero exergy with a dead state are inputs. Maintenance requires strictly positive entropy production. |
| [Harvest and prosperity](ExergyHarvestRatio/Mix.lean) · S3.1–2 | The effective ratio is a weighted harmonic mean. Lean derives net output, the strict prosperity threshold and the bound imposed by a single technology. | The mix is finite, total delivery and individual ratios are positive, and the threshold uses delivery above subsistence. |
| [Sensitivity](ExergyHarvestRatio/Sensitivity.lean) · S3.3–4 | Lean derives the elasticity, marginal effects and exact change from exchanging shares. At fixed delivery, equal downward steps in the ratio cause increasingly large losses. | Derivatives require the stated differentiability and domain conditions. The user of the model must check that a proposed transfer is feasible. |
| [Collectors](ExergyHarvestRatio/Collectors.lean) and [transfers](ExergyHarvestRatio/Comparisons.lean) · S3.6 and §7 | If at least one collector property worsens and none improves, the ratio falls. With equal or higher labor intensity, a positive transfer lowers prosperity at fixed delivery and at fixed labor. | The model supplies efficiency, source density, lifetime and cost per area. The post-transfer harvest cost must remain below one for the labor comparison. |
| [Labor](ExergyHarvestRatio/Labor.lean) and [population](ExergyHarvestRatio/Scaling.lean) · S3.7.1–10 | Lean derives the labor budget formulas, per-member threshold, mix comparisons and the flux differential at unit intensity. | Labor is proportional to exergy destroyed in the specified processes. The per-member threshold requires a positive population and sufficient normalized labor per member. |
| [Optimality](ExergyHarvestRatio/Optimality.lean) · S3.4.4, S3.5 and S3.7.11–13 | For fixed technology parameters, Lean bounds mix performance and evaluates pure technologies. For varying costs, it derives necessary marginal conditions at a local optimum. | The marginal conditions assume a local optimum along differentiable paths. They do not establish that one exists or that it is globally optimal. |

### Outside the proof

Lean does not validate empirical estimates, figures, literature comparisons, or whether the prosperity measure describes a particular society. The [numerical examples](Tests/Examples.lean) and [transfer calculation](Tests/Transfer.lean) check exact arithmetic for illustrative inputs. They provide no measurements of real technologies.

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
