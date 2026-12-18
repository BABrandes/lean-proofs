# Theorem index

The numbering follows the supplement to [SSRN 7804398](https://ssrn.com/abstract=7804398) dated 9 December 2026. All declarations live under `ExergyHarvestRatio`. The table groups related deductions, so several rows use more than one lemma. The [audit](../Tests/Audit.lean) checks all safe library declarations and their dependencies.

## Reading the model

| Paper | Lean | Interpretation |
| --- | --- | --- |
| $J_i,\varepsilon_i$ | `m.flux i`, `m.ratio i` | Delivered flux and harvest ratio |
| $J,J_h,J_p$ | `m.gross`, `m.invested`, `m.net` | Total delivery, investment, and remainder |
| $s_i,C,\varepsilon_{\rm eff}$ | `m.share i`, `m.cost`, `m.effective` | Gross share, investment fraction, and harmonic mean |
| $\kappa,J_{\min}$ | `κ`, `b` | Prosperity coefficient and subsistence flux |
| $\lambda_i,\Lambda$ | `w i`, `m.laborCost w` | Relative labor intensity and aggregate labor cost |
| $L/\ell,L_h$ | `B`, `m.harvestLabor w ℓ` | Normalized budget and harvest labor |

All scalar quantities are real numbers. Units and the consistent choice of a time interval are the modeler's responsibility. A mix is indexed by any finite type. Fluxes may vanish individually, but their sum must be positive. The ratio of each technology must be positive, including unused technologies.

## S2 · Thermodynamics

[Source](../ExergyHarvestRatio/Thermodynamics.lean)

| Supplement | Lean declarations | Scope |
| --- | --- | --- |
| S2.1.5–S2.2.1 | `exergy`, `part_stability`, `system_stability` | Derive nonnegativity and the equality conditions from two energy inequalities. Sum over finitely many parts. |
| S2.3.1–S2.4.1 | `exergy_deriv`, `balance`, `society_balance` | Differentiate at fixed environmental coefficients. Cancel reservoir terms using the two laws, then subtract changes outside society. |
| S2.5.3 | `away_from_equilibrium` | A score above the supremum of dead-state scores requires positive exergy. The score image is assumed bounded above. |
| S2.6.1 | `creation` | Integrate the rate law on an ordered interval from zero initial exergy. Assume interval integrability of input and entropy production. |
| S2.7.2 | `maintenance` | Stationarity and strictly positive entropy production imply a strictly positive input. |

The chemical contribution is aggregated into a single scalar. The supporting plane with zero intercept and the identification of equality with the dead state enter as physical inputs. The project does not derive these from a microscopic model or prove uniqueness of equilibrium. The input bound and the positivity of final exergy are separate reusable results.

## S3.1–S3.5 · Harvest, sensitivity and optimality

[Mix](../ExergyHarvestRatio/Mix.lean) · [Sensitivity](../ExergyHarvestRatio/Sensitivity.lean) · [Comparisons](../ExergyHarvestRatio/Comparisons.lean) · [Optimality](../ExergyHarvestRatio/Optimality.lean)

| Supplement | Lean declarations | Result |
| --- | --- | --- |
| S3.1.5–6 | `split_flux`, `Mix.shares_sum` | Subtract conversion losses and normalize gross shares. |
| S3.2.1–2 | `Mix.stationary_law`, `Mix.prosperity_law`, `Mix.net_sum` | Derive the law from the entropy split and individual investments, then express net output as a sum. |
| S3.2.3–4 | `Mix.harvest_share`, `Mix.prosperous_iff`, `Mix.cap` | Prove the strict threshold for $J>J_{\min}$ and a cap for each positive share. |
| S3.3.1–2 | `elasticity`, `slope`, `accelerating_loss` | Log sensitivity, absolute derivative and a strict finite-step comparison for $0<d<r$. |
| S3.4.1 | `marginal`, `Mix.euler` | Differentiate one flux with the others held fixed and sum the marginal contributions. |
| S3.4.2–3 | `cost_deriv`, `differential`, `exchange` | Differentiate the cost and prosperity along real paths. The exchange formula is exact for a finite transfer. |
| S3.4.4 | `Mix.best_ratio`, `Mix.best_flux_bound`, `Mix.pure_returns` | Bound prosperity at fixed flux and evaluate a pure mix. |
| S3.5.1 | `equal_marginals`, `cost_deriv` | Derive equality of marginal costs at an interior optimum. The sum derivative is a separate lemma. |
| S3.5.2 | `replacement` | Compute the second derivative for a constant-rate replacement with variable incoming cost. |

## S3.6 · Collectors

[Source](../ExergyHarvestRatio/Collectors.lean)

| Supplement | Lean declarations | Result |
| --- | --- | --- |
| S3.6.3 | `Collector.from_area`, `Collector.upper_bound` | Cancel positive area and apply the efficiency bound. |
| S3.6.4 | `added_cost`, `added_cost_limit` | A nonnegative addition cannot raise the ratio. The ratio tends to zero as the added cost tends to infinity. |
| S3.6.5–7 | `Collector.common_cost`, `Collector.ranking`, `Collector.poorer` | Compare material intensities, factor the ratio, and prove strict ordering when at least one factor is worse. |

## S3.7 · Labor

[Scaling](../ExergyHarvestRatio/Scaling.lean) · [Labor](../ExergyHarvestRatio/Labor.lean) · [Sensitivity](../ExergyHarvestRatio/Sensitivity.lean) · [Comparisons](../ExergyHarvestRatio/Comparisons.lean) · [Optimality](../ExergyHarvestRatio/Optimality.lean)

| Supplement | Lean declarations | Result |
| --- | --- | --- |
| S3.7.3–4 | `Mix.harvestLabor_eq`, `Mix.labor_balance`, `Mix.labor_limit` | Solve for gross flux, prosperity and the harvest labor share assuming $C<1$. |
| S3.7.5 | `labor_slopes`, `labor_threshold` | Both partial derivatives are negative. The threshold requires $B>b$. |
| S3.7.6 | `Mix.common_intensity`, `common_labor`, `common_slope`, `common_threshold` | Simplify prosperity and labor share, differentiate and solve for the minimum ratio. |
| S3.7.7 | `per_member_flux`, `per_member`, `per_member_threshold` | Derive S202–S204, including the strict threshold for positive population. |
| S3.7.8 | `labor_differential`, `labor_cost_deriv`, `cost_deriv`, `unit_flux_deriv` | Differentiate along paths. At unit intensity the flux derivative equals the normalized budget derivative (S210). |
| S3.7.9–10 | `labor_order`, `labor_share_order`, `worse_transfer`, `exchange` | Compare mixes at fixed labor and evaluate a transfer to an inferior technology. |
| S3.7.11 | `Mix.best_labor`, `Mix.best_labor_bound`, `Mix.pure_returns` | Bound returns and prosperity by any common upper bound on individual returns. A maximizing pure technology attains the return bound. |
| S3.7.12–13 | `labor_optimum`, `marginal_labor` | Derive necessary marginal conditions from local maximality along admissible paths. |

## Section 7 · Changing the source, collector and labor intensity

On page 12, lines 320–326 connect equation (29) to equation (24). `Collector.transfer_decline` proves both losses when at least one of the four collector properties worsens, none improves, and labor intensity stays constant or rises. The first paragraph on supplementary page S39 combines S3.6.7 and S3.7.10. [`Collector.transfer_loss`](../ExergyHarvestRatio/Comparisons.lean) checks the case of strictly lower source flux density, higher lifetime exergy cost per area, shorter lifetime and higher relative labor intensity. Efficiency may stay constant or fall. An unrestricted efficiency gain could reverse the harvest-ratio comparison.

For a positive transfer $d$ from $k$ to $i$, the fixed-flux loss is $\Pi_{\rm before}-\Pi_{\rm after}=\kappa J d(F-1)/\varepsilon_k$, where $F=\varepsilon_k/\varepsilon_i>1$. At fixed labor the theorem orders three outcomes, from highest to lowest prosperity.

1. The original mix.
2. The new mix with the outgoing technology's labor intensity assigned to the incoming technology.
3. The new mix with the higher incoming labor intensity.

The theorem operates on aggregate costs. Choose a transfer no larger than the outgoing share for a physical mix. The post-transfer cost must stay below one. The [exact example](../Tests/Transfer.lean) moves half the supply from an initially pure technology. With efficiency fixed at 1/2, density falls from 4 to 2, cost per area doubles from 1 to 2, lifetime falls from 5 to 4, and relative labor intensity doubles from 1 to 2. At $J=B=100$, $\kappa=1$ and $b=0$, prosperity falls from 90 to 70 at fixed flux and from 90 to 56 at fixed labor. These values illustrate the model.

## Boundaries of the formalization

The derivative lemmas use one real path parameter. To apply them to the simplex, choose paths that keep shares nonnegative and summing to one. The optimality results assume two-sided local maximality on the active support and path derivatives equal to differences of coordinate partials. For S3.7.13 the objective is already rescaled to a fixed labor budget. Homogeneity justifying that rescaling is a modeling input. The proofs do not establish existence, global optimality, or feasibility of every proposed path.

The index covers mathematical results at the granularity shown. Empirical estimates, figures, literature comparisons and the interpretation of prosperity are outside the formalization.
