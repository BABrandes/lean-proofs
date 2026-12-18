import ExergyHarvestRatio.Sensitivity
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Interior optimality via two-sided transfers. Indices here range only over
active technologies. The path indexed by i j moves share from j to i. -/
namespace ExergyHarvestRatio

variable {ι : Type*} [Nonempty ι]

/-- S3.5.1. Along a transfer the derivative is the difference of partials.
The hypothesis on maxima concerns prosperity, not the cost itself. -/
theorem equal_marginals {κ J : ℝ} (b : ℝ) (hk : 0 < κ) (hj : 0 < J)
    (C : ι → ι → ℝ → ℝ) (dC : ι → ℝ)
    (path : ∀ i j, HasDerivAt (C i j) (dC i - dC j) 0)
    (optimal : ∀ i j, IsLocalMax (fun t => κ * (J * (1 - C i j t) - b)) 0) :
    ∃ ν, ∀ i, dC i = ν := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine ⟨dC j, fun i => ?_⟩
  have h := (optimal i j).hasDerivAt_eq_zero
    (differential κ b (hasDerivAt_const 0 J) (path i j))
  simpa [hk.ne', hj.ne', sub_eq_zero] using h

/-- S3.7.12. Here c and w are the common costs at the base point. -/
theorem labor_optimum {κ B c w : ℝ} (b : ℝ) (hk : 0 < κ) (hb : 0 < B)
    (hc : c < 1) (hw : 0 < w) (C W : ι → ι → ℝ → ℝ) (dC dW : ι → ℝ)
    (baseC : ∀ i j, C i j 0 = c) (baseW : ∀ i j, W i j 0 = w)
    (cost : ∀ i j, HasDerivAt (C i j) (dC i - dC j) 0)
    (labor : ∀ i j, HasDerivAt (W i j) (dW i - dW j) 0)
    (optimal : ∀ i j, IsLocalMax (fun t => atLabor κ B b (C i j t) (W i j t)) 0) :
    ∃ ν, ∀ i, dW i + w / (1 - c) * dC i = ν := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine ⟨dW j + w / (1 - c) * dC j, fun i => ?_⟩
  have hn := sub_pos.mpr hc
  have hd := add_pos hn hw
  have h := (optimal i j).hasDerivAt_eq_zero
    (labor_differential κ b (hasDerivAt_const 0 B) (cost i j) (labor i j)
      (by rw [baseC, baseW]; exact hd))
  rw [baseC, baseW, mul_zero, zero_sub, neg_eq_zero, div_eq_zero_iff] at h
  have hz := (mul_eq_zero.mp (h.resolve_right (pow_ne_zero 2 hd.ne'))).resolve_left
    (mul_pos hk hb).ne'
  field_simp
  linarith

/-- S3.7.13. Normalize each perturbation to labor L by homogeneity.
N and H are net flux and harvest labor before normalization. -/
theorem marginal_labor {κ L : ℝ} (ℓ b : ℝ) (hk : 0 < κ) (hl : 0 < L)
    {N H : ℝ → ℝ} {n h : ℝ} (net : HasDerivAt N n 0) (labor : HasDerivAt H h 0)
    (hn : 0 < N 0) (budget : ℓ * N 0 + H 0 = L)
    (optimal : IsLocalMax (fun t => κ * (L * N t / (ℓ * N t + H t) - b)) 0) :
    h = H 0 / N 0 * n := by
  have hd := (net.const_mul ℓ).add labor
  have hd' := (net.const_mul L).div hd (by simpa only [budget] using hl.ne')
  have hz := optimal.hasDerivAt_eq_zero ((hd'.sub_const b).const_mul κ)
  have he := (mul_eq_zero.mp hz).resolve_left hk.ne'
  have hu := (div_eq_zero_iff.mp he).resolve_right (pow_ne_zero 2 (budget.symm ▸ hl.ne'))
  rw [div_mul_eq_mul_div, eq_div_iff hn.ne']
  apply mul_left_cancel₀ hl.ne'
  linarith

/-- S3.5.2. Differentiate the replacement path twice. -/
theorem replacement (κ J b other s₀ out s : ℝ) (h : ℝ → ℝ)
    (smooth : ∀ x, DifferentiableAt ℝ h x) (twice : DifferentiableAt ℝ (deriv h) s) :
    HasDerivAt (deriv (fun x => κ * (J * (1 - (other + (s₀ - x) / out + x * h x)) - b)))
      (-κ * J * (2 * deriv h s + s * deriv (deriv h) s)) s := by
  have first : deriv (fun x => κ * (J * (1 - (other + (s₀ - x) / out + x * h x)) - b)) =
      fun x => -κ * J * (-1 / out + (h x + x * deriv h x)) := by
    funext x
    have d := (((hasDerivAt_id' x).const_sub s₀).div_const out).const_add other
    have g := d.add ((hasDerivAt_id' x).mul (smooth x).hasDerivAt)
    rw [((((g.const_sub 1).const_mul J).sub_const b).const_mul κ).deriv]
    ring
  rw [first]
  have v := (smooth s).hasDerivAt.add ((hasDerivAt_id' s).mul twice.hasDerivAt)
  convert ((v.const_add (-1 / out)).const_mul (-κ * J)) using 1
  ring

end ExergyHarvestRatio
