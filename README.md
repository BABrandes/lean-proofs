# Lean proofs

Lean 4 formalizations accompanying publications by Benedikt Axel Brandes and co-authors. Each folder is a self-contained Lake project for one paper, with its own pinned Lean and Mathlib versions, a claim index that maps the paper's statements to Lean theorems, exact examples and an axiom audit.

| Year | Paper | Folder |
| --- | --- | --- |
| 2026 | *The chemical stiffness of adsorbed layers: from isotherms to rate laws*, Phys. Chem. Chem. Phys., [doi:10.1039/d6cp03824g](https://doi.org/10.1039/d6cp03824g) | [2026-The-Chemical-Stiffness-of-Adsorbed-Layers-From-Isotherms-to-Rate-Laws](2026-The-Chemical-Stiffness-of-Adsorbed-Layers-From-Isotherms-to-Rate-Laws) |

### Building a project

Install Git and [Elan](https://lean-lang.org/install/), change into a paper's folder and follow its README. Continuous integration builds every project and runs its audit on each push.

### Scope and license

The proofs are conditional mathematical results: each claim index states the hypotheses, and the physical assumptions behind them require scientific review. Code, tests, configuration and documentation are released under the [Apache License 2.0](LICENSE). The articles, their supplementary information and figures are not part of this repository; cite the published papers.
