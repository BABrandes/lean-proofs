# Claim index and assumptions

**Source** · B. A. Brandes, *The chemical stiffness of adsorbed layers: from isotherms to rate laws*, Phys. Chem. Chem. Phys., 2026, [doi:10.1039/d6cp03824g](https://doi.org/10.1039/d6cp03824g). Equation numbers refer to the published article. References beginning with S point to its supplementary information. Names below are relative to the Lean namespace `Proofs`.

### Reading the formalization

Temperature is fixed unless explicitly varied. Potentials and energies in the analytic model are divided by $RT$. Amounts are expressed in fixed reference units. In site models $x$ is fractional coverage and $1-x$ is the vacancy fraction. This change of scale leaves logarithmic increments unchanged. `stiffness f x` means $x f'(x)$. All logarithms are natural.

Lean defines division and derivatives even at singular points. Use the statements on their physical domains, with positive amounts, positive activities, positive temperature and nonzero denominators. In particular, reciprocal slopes represent inverse responses only on invertible branches. Algebraic lemmas can hold on wider domains than the application.

### S2–S4 · Physical inputs and excesses

[Model](../Proofs/Model.lean) · [Layers](../Proofs/Layers.lean) · [Consequences](../Proofs/Consequences.lean)

| Paper | Formal result | What is checked |
| --- | --- | --- |
| S2.1–3, S5.1 | `potential`, `row_split`, `decomposition` | Differentiate the given split. The coordinate lemma takes the ideal coefficient as input. For species i along coordinate j, choose the Kronecker entry. |
| S3.2–8 | `henry`, `multisite`, `volmer` | The excess functions are model inputs. The Henry steric pressure is zero. |
| S3.11 | `insertion_count`, `insertion_bound` | Sum a per-arrangement bound using removal balance. Separately take the log bound for a positive normalized insertion weight. Counting the configurations, normalization and the Stirling approximation remain inputs. |
| S3.12–13 | `independent_vacancies`, `ceiling_order`, `order_lower_bound` | Independent factors give a whole-number coefficient. A finite remainder determines the order. A one-sided logarithmic barrier gives order at least one whenever a finite order exists. |
| S4.1, S4.5–7 | `maxwell`, `linear_pressure` | Recover weighted symmetry assuming equal mixed derivatives. Differentiate a linear excess including the attractive choice $w=-2a$. |
| S4.10 | `integral_energy` | Apply the product rule to total energy and subtract the dilute reference. |

### S5–S6 · Stiffness, response and integration

[Model](../Proofs/Model.lean) · [Layers](../Proofs/Layers.lean) · [Consequences](../Proofs/Consequences.lean)

| Paper | Formal result | What is checked |
| --- | --- | --- |
| Eqs. 14–16 | `log_coordinate`, `decomposition`, `interaction_unique` | Use the exponential coordinate and recover the interaction pressure for a chosen count. |
| S5.3–6 | `steric_entry`, `multisite_pressure`, `volmer_pressure`, `dilute_law` | Compute the derivatives of the prescribed excesses. The dilute conclusion requires vanishing scaled derivatives. |
| S5.7–8 | `stability`, `packing_bound`, `spinodal`, `hill_zero`, `separated_roots` | Scalar sign equivalence, sharp critical strength and existence of separated roots. |
| Eqs. 18–19 | `vector_response`, `response`, `opposite_response` | Solve the chain-rule system given a left inverse, and show opposite reservoir and binding responses. |
| Eq. 20, S6.2–3 | `integrate_stiffness`, `isotherm`, `termwise` | Apply the fundamental theorem of calculus on the positive interval with integrable derivative. Equilibrium matches reservoir and layer potentials at the endpoints. |
| S6.4–6, Eq. 22 | `multisite_isotherm`, `volmer_isotherm`, `closure` | Evaluate endpoint differences. Zero excess on the Henry count gives the ideal logarithm. |

**Critical-point qualification for S5.8 (S27–S28).** The displayed condition $S=0$ is equivalent in the physical interior to $2a_{2D}x(1-x)^2=1$. The maximum of $x(1-x)^2$ is $4/27$, attained only at $x=1/3$. Thus a zero exists at equality $a_{2D}=27/8$. The strict threshold applies to separated roots. The [critical example](../Tests/Examples.lean) checks equality exactly. Read precisely, Corollary S5.8 says: at the critical value 27/8 the stiffness vanishes at one-third coverage, and above this value it has zeros on either side of one-third coverage. The existence proof does not count roots by multiplicity.

### S7–S8 · Closure, Temkin and BET

[Endpoints](../Proofs/Endpoints.lean) · [Temkin](../Proofs/Temkin.lean) · [Film](../Proofs/Film.lean)

| Paper | Formal result | What is checked |
| --- | --- | --- |
| S7.2–8 | `closure`, `virial_gap`, `temkin_fails`, `virial_restores` | The linear form misses the logarithmic increment and fails the dilute test. Restoring the ideal term recovers unit stiffness at dilution. |
| S7.10 | `Temkin.inverse`, `Temkin.slope`, `Temkin.unit_slope`, `Temkin.order` | Invert the complete curve, differentiate in the exponential form S271 and prove unit dilute slope and ceiling order one. |
| S8.5–8, Eqs. 24–25 | `BET.stack`, `BET.occupancy_from_partition`, `BET.inverse_slope`, `BET.interaction`, `BET.dilute`, `BET.saturation` | Sum the infinite stack, differentiate twice in stages and check the endpoints. Both activities have log derivative one versus reduced reservoir potential. The limits use first activity proportional to liquid activity. |
| S8.10, S9.9 | `BET.closure`, `BET.forward_extremum` | Logarithmic identity and unique maximum of the base of the negative-power forward factor for activity ratio above two. |

### S9 · From integrated pressures to rates

[Rates](../Proofs/Rates.lean)

- `PathField` takes the chain rule along a common path and integrability of each pressure times its log-amount velocity as hypotheses. `PathField.integrate` proves that the pressure integrals sum to the endpoint departure.
- `rate_from_stiffness` substitutes these integrals for each species and the activated complex in Eqs. 26–28. The rate law, exchange rate, symmetry factor and transition-state model remain inputs.
- `vacancy_factor` and `nitta` derive the vacancy power and Eq. 29 for a common integer footprint. `sticking_slope` checks the reduced forward log slope in S397.
- `film_rate` factors Eq. 30 with both activities divided by the same reference activity. `equilibrium_rate` and the film example check zero net rate.

### S10 · Testing a measured or proposed curve

[Classification](../Proofs/Classification.lean) · [Endpoints](../Proofs/Endpoints.lean) · [Consequences](../Proofs/Consequences.lean)

`endpoint_test` proves a two-way statement for a **fixed count** and a finite ceiling normalized to one. A finite Henry intercept, unit dilute slope and finite ceiling remainder correspond to zero dilute residual, zero dilute residual pressure and finite ceiling residual. `residual_pressure` identifies the derivative of the reconstructed residual. Interior regularity and the physical choice of count require separate justification.

| Isotherm | Lean results | Scope |
| --- | --- | --- |
| Sips, Freundlich | `sips_slope`, `sips_fails`, `freundlich_slope`, `freundlich_fails` | Nonunit exponents fail the unit dilute test. |
| Tóth | `Toth.slope`, `Toth.unit_slope`, `Toth.vacancy_ratio`, `Toth.remainder`, `Toth.order`, `Toth.noninteger` | Positive order passes dilution. A derivative gives the ceiling expansion and hence the order. A noninteger order cannot match independent vacancies of integer demand. |
| Redlich–Peterson | `redlich_peterson` | Inverse slope given the exponential derivative of the activity term. |
| Jovanović | `jovanovic_slope`, `jovanovic_order`, `jovanovic_ceiling` | Differentiate the inverse log activity and prove zero ceiling order via the log-vacancy coordinate. |
| Dubinin–Radushkevich | `dubinin_slope`, `dubinin_dilute` | For $z=\ln(p_0/p)$, inverse response tends to zero as $z$ diverges. |

### S11 · What the measurement equations establish

[Measurements](../Proofs/Measurements.lean) · [Tests](../Tests/Examples.lean)

- **Pt(111)** · `platinum` and `platinum_current` give the forward and reverse transformations between current and stiffness with charging current removed. `quadratic_pressure` checks S478. `platinum_departure` integrates the pressure back to Eq. 37 using normalized charge.
- **Ni(111)** · `nickel_secant` cancels a proportional work-function calibration and the pressure reference while retaining the dissociation factor 1/2. `baseline` shows why a nonzero offset matters.
- **Temperature** · `difference` and `intercept` check common-reference cancellation and invariance of the two-temperature enthalpy intercept to a linear-in-temperature correction.

### Remaining scope

The library does not establish the microscopic origin of the constitutive laws, a general multicomponent Hessian stability theorem, every special-case asymptote, the full complete-Temkin repulsion proof, finite-stack BDDT, all Tóth residual limits or every kinetic specialization. It does not digitize figures, reproduce parameter fits, quantify experimental uncertainty or decide which site count describes either measured system. Counts of Lean declarations include intermediate lemmas and do not measure the percentage of the manuscript verified.
