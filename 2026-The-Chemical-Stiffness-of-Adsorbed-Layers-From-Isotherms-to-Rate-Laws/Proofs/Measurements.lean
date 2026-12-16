import Proofs.Layers

/-! Eqs. 31–35 and S11. Conditional conversions of measured quantities.
No measured values or regression parameters are assumed by the library. -/
noncomputable section
namespace Proofs
open Real

/-- S11.1. With the oxidation sign convention, the adsorbed amount
decreases with E. d is dN/dE, C is double-layer capacitance. -/
theorem platinum {N F RT v j C d : ℝ} (hf : 0 < F) (hr : 0 < RT) (hv : 0 < v)
    (hj : 0 < j - v*C) (balance : d = -(j - v*C)/(F*v)) :
    d < 0 ∧ -(F/RT)*N*(1/d) = F^2*v*N/(RT*(j-v*C)) := by
  refine ⟨by rw [balance]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hj) (mul_pos hf hv), ?_⟩
  rw [balance, div_div_eq_mul_div, div_neg, mul_neg, neg_mul, neg_mul, neg_neg]
  field_simp
  ring

theorem platinum_current {N F RT v j C S : ℝ} (hr : 0 < RT) (hs : 0 < S)
    (hj : 0 < j-v*C) (law : S = F^2*v*N/(RT*(j-v*C))) :
    j = F^2*v*N/(RT*S) + v*C := by
  rw [← sub_eq_iff_eq_add, eq_div_iff (mul_pos hr hs).ne']
  rw [eq_div_iff (mul_pos hr hj).ne'] at law
  linarith

/-- S478, with x = N/N° and coefficients already divided by RT. -/
theorem quadratic_pressure (w q x : ℝ) :
    stiffness (fun y => w*y + q*y^2) x = w*x + 2*q*x^2 := by
  have h := hasDerivAt_id' x
  rw [stiffness, ((h.const_mul w).add ((h.pow 2).const_mul q)).deriv]
  ring

/-- S11.8. The 1/2 is per adsorbed H atom, while b and the reference
pressure cancel. Use distinct amounts for a physically defined secant. -/
theorem nickel_secant {p q p₀ b x y : ℝ} (hp : 0 < p) (hq : 0 < q)
    (href : 0 < p₀) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    (log (q/p₀)/2 - log (p/p₀)/2) / (log (b*y) - log (b*x)) =
      (log q - log p) / (2 * (log y - log x)) := by
  rw [calibration hb hx hy, Real.log_div hq.ne' href.ne', Real.log_div hp.ne' href.ne',
    ← sub_div, sub_sub_sub_cancel_right, div_div]

/-- A nonzero additive baseline cannot be eliminated by the same cancellation. -/
theorem baseline {x y b d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (dx : 0 < b*x+d) (dy : 0 < b*y+d) (different : x ≠ y)
    (same : log (b*y+d) - log (b*x+d) = log y - log x) : d = 0 := by
  rw [← Real.log_div dy.ne' dx.ne', ← Real.log_div hy.ne' hx.ne'] at same
  have h := Real.log_injOn_pos (div_pos dy dx) (div_pos hy hx) same
  rw [div_eq_div_iff dx.ne' hx.ne'] at h
  have g : d * (x-y) = 0 := by linarith
  exact (mul_eq_zero.mp g).resolve_right (sub_ne_zero.mpr different)

/-- Eq. 33. At one temperature the standard term cancels, leaving
the enthalpy difference minus temperature times the entropy difference. -/
theorem difference (standard T h₁ h₂ s₁ s₂ : ℝ) :
    (standard + h₂ - T*s₂) - (standard + h₁ - T*s₁) =
      (h₂-h₁) - T*(s₂-s₁) := by ring

/-- An athermal change to the trial count shifts the slope, preserving
the two-temperature enthalpy intercept. -/
theorem intercept {T U : ℝ} (hne : U ≠ T) (h s correction : ℝ) :
    (U*(h-T*s+T*correction) - T*(h-U*s+U*correction))/(U-T) = h := by
  rw [div_eq_iff (sub_ne_zero.mpr hne)]; ring

/-- Eq. 37 via Eq. 28. Recover the energetic exponent directly from the
quadratic interaction pressure, in units of RT and normalized charge. -/
theorem platinum_departure (w q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    departure (fun x => w*x + 2*q*x^2) a b = w*(b-a) + q*(b^2-a^2) := by
  let e := fun x : ℝ => w*x + q*x^2
  have eq : stiffness e = fun x => w*x + 2*q*x^2 := funext (quadratic_pressure w q)
  have d : ∀ x, HasDerivAt e (w + 2*q*x) x := by
    intro x
    have h := hasDerivAt_id' x
    convert (h.const_mul w).add ((h.pow 2).const_mul q) using 1
    ring
  have pos : ∀ x ∈ Set.uIcc a b, 0 < x := fun _ hx => (lt_min ha hb).trans_le hx.1
  have hint : IntervalIntegrable (deriv e) MeasureTheory.volume a b := by
    rw [show deriv e = fun x => w+2*q*x from funext (fun x => (d x).deriv)]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← eq, integrate_stiffness pos (fun x _ => (d x).differentiableAt) hint]
  unfold e
  ring

end Proofs
