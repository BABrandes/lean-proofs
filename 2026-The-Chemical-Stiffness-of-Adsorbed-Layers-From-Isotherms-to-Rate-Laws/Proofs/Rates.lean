import Proofs.Layers

/-! S9. Reconstruct the rate law from departures. All energetic
departures are dimensionless. The kinetic law itself is a model input. -/
noncomputable section
namespace Proofs
open Real Set MeasureTheory

def rate (r₀ β R P E : ℝ) :=
  r₀ * (R * exp (-β * E) - P * exp ((1 - β) * E))

theorem equilibrium_rate (r₀ β : ℝ) : rate r₀ β 1 1 0 = 0 := by simp [rate]

/-- S9.1. Along a path, v j t is the velocity of log amount j.
The chain rule is the input, with each pressure evaluated along the path. -/
structure PathField (ι : Type*) [Fintype ι] (v : ι → ℝ → ℝ) (a b : ℝ) where
  value : ℝ → ℝ
  pressure : ι → ℝ → ℝ
  chain : ∀ t ∈ uIcc a b, HasDerivAt value (∑ j, pressure j t * v j t) t
  integrable : ∀ j, IntervalIntegrable (fun t => pressure j t * v j t) volume a b

variable {ι : Type*} [Fintype ι] {v : ι → ℝ → ℝ} {a b : ℝ}

def PathField.change (f : PathField ι v a b) := f.value b - f.value a
def PathField.work (f : PathField ι v a b) := ∑ j, ∫ t in a..b, f.pressure j t * v j t

theorem PathField.integrate (f : PathField ι v a b) : f.change = f.work := by
  have h := fun j (_ : j ∈ Finset.univ) => f.integrable j
  unfold work change
  rw [← intervalIntegral.integral_finset_sum h]
  have hi : IntervalIntegrable (fun t => ∑ j, f.pressure j t * v j t) volume a b := by
    convert IntervalIntegrable.sum (f := fun j t => f.pressure j t * v j t) Finset.univ h using 1
    funext t
    rw [Finset.sum_apply]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt f.chain hi).symm

/-- S355–357. Amount ratios and stoichiometric powers enter through mass action. -/
def branch (ratios : ι → ℝ) (ν : ι → ℕ) (cfg : ι → ℝ) (barrier : ℝ) :=
  (∏ i, ratios i ^ ν i) * exp ((∑ i, (ν i : ℝ) * cfg i) - barrier)

theorem rate_from_stiffness (r₀ β : ℝ) (ratios : ι → ℝ) (R P : ι → ℕ)
    (cfg energy : ι → PathField ι v a b) (barrier : PathField ι v a b) :
    rate r₀ β (branch ratios R (fun i => (cfg i).change) barrier.change)
      (branch ratios P (fun i => (cfg i).change) barrier.change)
      (∑ i, ((P i : ℝ) - R i) * (energy i).change) =
    rate r₀ β (branch ratios R (fun i => (cfg i).work) barrier.work)
      (branch ratios P (fun i => (cfg i).work) barrier.work)
      (∑ i, ((P i : ℝ) - R i) * (energy i).work) := by
  simp only [PathField.integrate]

/-- S9.4. The transition state and adsorbate share the vacancy footprint.
The reduced form uses an integer site demand. -/
theorem vacancy_factor {θ θ₀ : ℝ} (s : ℕ) (h : θ < 1) (h₀ : θ₀ < 1) :
    exp (-(multisite s θ - multisite s θ₀)) = ((1-θ)/(1-θ₀))^s := by
  have hp := sub_pos.mpr h
  have hq := sub_pos.mpr h₀
  rw [show -(multisite s θ - multisite s θ₀) = (s : ℝ) * log ((1-θ)/(1-θ₀)) by
    rw [Real.log_div hp.ne' hq.ne']; unfold multisite; ring,
    Real.exp_nat_mul, Real.exp_log (div_pos hp hq)]

/-- Eq. 29. A and N denote the reservoir and adsorbate amount ratios. -/
theorem nitta {θ θ₀ : ℝ} (s : ℕ) (h : θ < 1) (h₀ : θ₀ < 1)
    (r₀ β A N E : ℝ) :
    let D := multisite s θ - multisite s θ₀
    rate r₀ β (A * exp (-D)) (N * exp (D-D)) E =
      r₀ * (A * ((1-θ)/(1-θ₀))^s * exp (-β * E) - N * exp ((1-β)*E)) := by
  simp only [rate, vacancy_factor s h h₀, sub_self, Real.exp_zero, mul_one]

/-- Eq. 30. A and F are reservoir and inverted film activities divided by
the common reference activity. N is the adsorbed amount ratio. -/
theorem film_rate {N F : ℝ} (r₀ β A : ℝ) (hn : 0 < N) (hf : 0 < F) :
    rate r₀ β A N (log F - log N) =
      r₀ * (exp (β * log N) * exp (-β * log F) * (A - F)) := by
  rw [rate, show (1 - β) * (log F - log N) =
    -β * (log F - log N) + (log F - log N) by ring, Real.exp_add,
    Real.exp_sub, Real.exp_log hf, Real.exp_log hn,
    show -β * (log F - log N) = β * log N + -β * log F by ring, Real.exp_add]
  congr 1
  field_simp
  ring

/-- S397. Log slope of the forward branch on a prescribed footprint. -/
theorem sticking_slope {e : ℝ → ℝ} {x : ℝ} (s β : ℝ) (hx : x < 1)
    (he : DifferentiableAt ℝ e x) :
    stiffness (fun y => s * log (1-y) - β * (e y - e 0)) x =
      -(s * x / (1-x)) - β * stiffness e x := by
  have c := (((hasDerivAt_id' x).const_sub 1).log (sub_pos.mpr hx).ne').const_mul s
  have d := (he.hasDerivAt.sub_const (e 0)).const_mul β
  unfold stiffness
  rw [(c.sub d).deriv]
  ring

end Proofs
