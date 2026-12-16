import Proofs.Classification

/-! Further consequences of the count and the equilibrium conditions. -/
noncomputable section
namespace Proofs
open Real Set Filter Topology

/-- S58–S60. Sum the bound for each arrangement, then use removal balance. -/
theorem insertion_count {ι : Type*} [Fintype ι] (ins : ι → ℝ)
    {next copies cap : ℝ} (hc : 0 < copies)
    (remove : copies * next = ∑ i, ins i) (bound : ∀ i, ins i ≤ cap) :
    next ≤ Fintype.card ι * cap / copies := by
  rw [le_div_iff₀ hc, mul_comm, remove]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i))

/-- S3.11 after ideal normalization and the manuscript's Stirling approximation.
p is the normalized insertion weight. -/
theorem insertion_bound {p v o : ℝ} (hp : 0 < p) (hv : 0 < v) (ho : 0 < o)
    (bound : p ≤ o * v) : -log v - log o ≤ -log p := by
  have h := Real.log_le_log hp bound
  rw [Real.log_mul ho.ne' hv.ne'] at h
  linarith

/-- S3.12. Independent vacancy factors give a whole-number log coefficient. -/
theorem independent_vacancies {c v : ℝ} (hc : 0 < c) (hv : 0 < v) (n : ℕ) :
    -log (c * v^n) = -(n : ℝ) * log v - log c := by
  rw [Real.log_mul hc.ne' (pow_pos hv n).ne', Real.log_pow]; ring

/-- S5.9. A left inverse of the finite stiffness array suffices for the response. -/
theorem vector_response {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S inverse : ι → ι → ℝ) (total direct velocity : ι → ℝ)
    (left : ∀ i j, (∑ k, inverse i k * S k j) = if i = j then 1 else 0)
    (chain : ∀ k, total k = (∑ j, S k j * velocity j) + direct k) (i : ι) :
    velocity i = ∑ k, inverse i k * (total k - direct k) := by
  simp only [chain, add_sub_cancel_right, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, left]

theorem opposite_response {N RT S d₁ d₂ : ℝ} (ht : 0 < RT) (hs : 0 < S)
    (reservoir : RT*S*d₁ = N) (binding : RT*S*d₂ = -N) :
    d₁ = -d₂ ∧ d₁ = N / (RT*S) := by
  have h := (mul_pos ht hs).ne'
  constructor
  · apply mul_left_cancel₀ h; rw [mul_neg, reservoir, binding, neg_neg]
  · rw [eq_div_iff h, mul_comm, reservoir]

/-- S10.2. The residual pressure vanishes exactly when the dilute slope is one. -/
theorem pressure_test {μ c : ℝ → ℝ} (H : ℝ)
    (hm : ∀ᶠ x in 𝓝[>] (0:ℝ), DifferentiableAt ℝ μ x)
    (hc : ∀ᶠ x in 𝓝[>] (0:ℝ), DifferentiableAt ℝ c x)
    (zero : Tendsto (stiffness c) (𝓝[>] 0) (𝓝 0)) :
    unitDilute (stiffness μ) ↔ Tendsto (stiffness (residual μ c H)) (𝓝[>] 0) (𝓝 0) := by
  unfold unitDilute
  constructor
  · intro h
    have g := (h.sub_const 1).sub zero
    rw [sub_self, sub_zero] at g
    apply g.congr'
    filter_upwards [hm, hc, self_mem_nhdsWithin] with x m d hx
    exact (residual_pressure H hx m d).symm
  · intro h
    have g := (h.add zero).add_const 1
    rw [add_zero, zero_add] at g
    apply g.congr'
    filter_upwards [hm, hc, self_mem_nhdsWithin] with x m d hx
    rw [residual_pressure H hx m d, sub_add_cancel, sub_add_cancel]

/-- S5.8, Eq. S150 in fractional coverage. -/
def hill (a x : ℝ) := 1 + stiffness volmer x + stiffness (linear (-2*a)) x

theorem hill_zero {a x : ℝ} (hv : x < 1) :
    hill a x = 0 ↔ 2*a*x*(1-x)^2 = 1 := by
  rw [hill, volmer_pressure hv, linear_pressure]
  have h := sub_pos.mpr hv
  field_simp
  constructor <;> intro g <;> linarith

/-- Above the critical strength there is a zero on each side of one third. -/
theorem separated_roots {a : ℝ} (ha : 27/8 < a) :
    (∃ x ∈ Ioo (0:ℝ) (1/3), hill a x = 0) ∧ (∃ x ∈ Ioo (1/3:ℝ) 1, hill a x = 0) := by
  let f := fun x : ℝ => 2*a*x*(1-x)^2
  have cont : Continuous f := by unfold f; fun_prop
  have mid : 1 < f (1/3) := by unfold f; linarith
  have lo : f 0 < 1 := by simp [f]
  have hi : f 1 < 1 := by simp [f]
  obtain ⟨x, hx, root⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1/3)
    cont.continuousOn (show (1:ℝ) ∈ Ioo (f 0) (f (1/3)) from ⟨lo, mid⟩)
  obtain ⟨y, hy, root'⟩ := intermediate_value_Ioo' (by norm_num : (1/3:ℝ) ≤ 1)
    cont.continuousOn (show (1:ℝ) ∈ Ioo (f 1) (f (1/3)) from ⟨hi, mid⟩)
  exact ⟨⟨x, hx, (hill_zero (hx.2.trans (by norm_num))).mpr root⟩,
    ⟨y, hy, (hill_zero hy.2).mpr root'⟩⟩

/-- S3.13. Insertion gives a log barrier up to a bounded contribution.
The finite order is at least one, without assuming independent vacancies. -/
theorem order_lower_bound {μ remainder : ℝ → ℝ} {L s : ℝ}
    (finite : Tendsto remainder (𝓝[>] 0) (𝓝 L))
    (bound : ∀ᶠ v in 𝓝[>] (0:ℝ), -log v + remainder v ≤ μ v)
    (order : Tendsto (fun v => μ v / (-log v)) (𝓝[>] 0) (𝓝 s)) :
    1 ≤ s := by
  have top : Tendsto (fun v => -log v) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h := (finite.div_atTop top).const_add 1
  rw [add_zero] at h
  apply le_of_tendsto_of_tendsto h order
  filter_upwards [bound, top.eventually (eventually_gt_atTop 0)] with v hv hpos
  change 0 < -log v at hpos
  rw [show 1 + remainder v / (-log v) = (-log v + remainder v) / (-log v) by rw [add_div, div_self hpos.ne']]
  exact div_le_div_of_nonneg_right hv hpos.le

theorem jovanovic_ceiling (k : ℝ) :
    Tendsto (fun v => (log (-log v) + k) / (-log v)) (𝓝[>] 0) (𝓝 0) :=
  (jovanovic_order k).comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)

/-- S10.2. The endpoint test for a selected count on normalized coverage.
Regularity in the open interval is a separate model requirement. -/
theorem endpoint_test {μ c : ℝ → ℝ} (H L : ℝ)
    (hm : ∀ᶠ x in 𝓝[>] (0:ℝ), DifferentiableAt ℝ μ x)
    (hc : ∀ᶠ x in 𝓝[>] (0:ℝ), DifferentiableAt ℝ c x)
    (value : Tendsto c (𝓝[>] 0) (𝓝 0))
    (zero : Tendsto (stiffness c) (𝓝[>] 0) (𝓝 0)) :
    (Tendsto (fun x => μ x - log x) (𝓝[>] 0) (𝓝 H) ∧ unitDilute (stiffness μ) ∧
      Tendsto (fun x => μ x - c x) (𝓝[<] 1) (𝓝 L)) ↔
    (Tendsto (residual μ c H) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (stiffness (residual μ c H)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (residual μ c H) (𝓝[<] 1) (𝓝 (L-H))) := by
  rw [reconstruction value, pressure_test H hm hc zero, residual_ceiling μ c H L]

end Proofs
