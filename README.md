# Lean proofs

Lean 4 formalizations accompanying publications by Benedikt Axel Brandes and co-authors. Each folder is a self-contained Lake project for one paper, with its own pinned Lean and Mathlib versions, a claim index that maps the paper's statements to Lean theorems, exact examples and an axiom audit.

| Year | Paper | Folder |
| --- | --- | --- |
| 2026 | *Prosperity and the Exergy Harvest Ratio*, [SSRN preprint 7804398](https://ssrn.com/abstract=7804398) | [2026-Exergy-Harvest-Ratio](2026-Exergy-Harvest-Ratio) |
| 2026 | *The chemical stiffness of adsorbed layers: from isotherms to rate laws*, Phys. Chem. Chem. Phys., [doi:10.1039/d6cp03824g](https://doi.org/10.1039/d6cp03824g) | [2026-The-Chemical-Stiffness-of-Adsorbed-Layers-From-Isotherms-to-Rate-Laws](2026-The-Chemical-Stiffness-of-Adsorbed-Layers-From-Isotherms-to-Rate-Laws) |

See [what Lean verifies for the Exergy Harvest Ratio](2026-Exergy-Harvest-Ratio/README.md#what-lean-verifies) for a section-by-section guide to the results, assumptions and limits.

### Building a project

Install Git and [Elan](https://lean-lang.org/install/), change into a paper's folder and follow its README. Continuous integration builds every project and runs its audit on each push.

### Scope and license

The proofs are conditional mathematical results: each claim index states the hypotheses, and the physical assumptions behind them require scientific review. Code, tests, configuration and documentation are released under the [Apache License 2.0](LICENSE). The Apache license excludes the [SSRN preprint](2026-Exergy-Harvest-Ratio/Manuscript/ssrn-7804398.pdf), including its supplement and figures. Please cite the corresponding paper.
