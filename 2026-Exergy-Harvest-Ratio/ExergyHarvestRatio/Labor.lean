import ExergyHarvestRatio.Mix

/-! S3.7. The budget B is labor in units of ℓ, so B = L / ℓ. -/
noncomputable section
namespace ExergyHarvestRatio

def atLabor (κ B b C Λ : ℝ) := κ * (B * ((1 - C) / (1 - C + Λ)) - b)

namespace Mix
variable {ι : Type*} [Fintype ι] (m : Mix ι) (w : ι → ℝ)

def laborCost := ∑ i, w i * (m.share i / m.ratio i)
def harvestLabor (ℓ : ℝ) := ℓ * ∑ i, w i * (m.flux i / m.ratio i)
def labor (ℓ : ℝ) := ℓ * m.net + m.harvestLabor w ℓ

theorem laborCost_pos (hw : ∀ i, 0 < w i) : 0 < m.laborCost w := by
  obtain ⟨i, hi⟩ := m.used
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le
    (div_nonneg (m.share_nonneg j) (m.positive j).le))
      ⟨i, Finset.mem_univ _, mul_pos (hw i) (div_pos hi (m.positive i))⟩

theorem harvestLabor_eq (ℓ : ℝ) : m.harvestLabor w ℓ = ℓ * m.gross * m.laborCost w := by
  rw [harvestLabor, laborCost, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [share, mul_left_comm, ← mul_div_assoc m.gross, mul_div_cancel₀ _ m.gross_pos.ne']

theorem labor_balance (ℓ : ℝ) :
    m.labor w ℓ = ℓ * m.gross * (1 - m.cost + m.laborCost w) := by
  rw [labor, m.harvestLabor_eq, m.net_eq]; ring

/-- S3.7.4. Solve all three equations using the same positive denominator. -/
theorem labor_limit {ℓ : ℝ} (hl : 0 < ℓ) (hw : ∀ i, 0 < w i) (hc : m.cost < 1)
    (κ b : ℝ) :
    m.gross = (m.labor w ℓ / ℓ) / (1 - m.cost + m.laborCost w) ∧
    m.prosperity κ b = atLabor κ (m.labor w ℓ / ℓ) b m.cost (m.laborCost w) ∧
    m.harvestLabor w ℓ / m.labor w ℓ = m.laborCost w / (1 - m.cost + m.laborCost w) := by
  have hd := add_pos (sub_pos.mpr hc) (m.laborCost_pos w hw)
  have hg := m.gross_pos
  rw [m.labor_balance, m.harvestLabor_eq, prosperity, m.net_eq, atLabor]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem common_intensity (r : ℝ) : m.laborCost (fun _ => r) = r / m.effective := by
  rw [laborCost, ← Finset.mul_sum, ← cost, ← m.reciprocal]; ring

/-- S3.7.11. Bound the ratio of sums by any upper bound on individual returns. -/
theorem best_labor {q : ℝ} (hw : ∀ i, 0 < w i)
    (best : ∀ i, (m.ratio i - 1) / w i ≤ q) :
    (1 - m.cost) / m.laborCost w ≤ q := by
  rw [div_le_iff₀ (m.laborCost_pos w hw), laborCost, Finset.mul_sum, cost,
    ← m.shares_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ (hw i)).mp (best i))
    (div_nonneg (m.share_nonneg i) (m.positive i).le)
  rw [sub_mul, mul_div_cancel₀ _ (m.positive i).ne', one_mul, mul_assoc q] at h
  exact h

end Mix

theorem labor_threshold {κ B b C Λ : ℝ} (hk : 0 < κ) (hb : b < B)
    (hc : C < 1) (hw : 0 < Λ) :
    0 < atLabor κ B b C Λ ↔ b / (B - b) < (1 - C) / Λ := by
  rw [atLabor, mul_pos_iff_of_pos_left hk, sub_pos, ← mul_div_assoc,
    lt_div_iff₀ (add_pos (sub_pos.mpr hc) hw), div_lt_div_iff₀ (sub_pos.mpr hb) hw]
  constructor <;> intro h <;> linarith

theorem labor_order {κ B C D Λ M : ℝ} (b : ℝ) (hk : 0 < κ) (hB : 0 < B)
    (hc : C < 1) (hd : D < 1) (hw : 0 < Λ) (hm : 0 < M) :
    atLabor κ B b D M < atLabor κ B b C Λ ↔ (1 - D) / M < (1 - C) / Λ := by
  simp only [atLabor, mul_lt_mul_iff_of_pos_left hk, sub_lt_sub_iff_right,
    mul_lt_mul_iff_of_pos_left hB]
  rw [div_lt_div_iff₀ (add_pos (sub_pos.mpr hd) hm) (add_pos (sub_pos.mpr hc) hw),
    div_lt_div_iff₀ hm hw]
  constructor <;> intro h <;> linarith

theorem labor_share_order {κ ℓ L H K : ℝ} (b : ℝ) (hk : 0 < κ) (hl : 0 < ℓ) :
    κ * ((L - K) / ℓ - b) < κ * ((L - H) / ℓ - b) ↔ H < K := by
  rw [mul_lt_mul_iff_of_pos_left hk, sub_lt_sub_iff_right, div_lt_div_iff_of_pos_right hl,
    sub_lt_sub_iff_left]

theorem per_member (N : ℝ) (κ B b C Λ : ℝ) :
    atLabor κ B b C Λ / N = atLabor κ (B / N) (b / N) C Λ := by
  unfold atLabor
  ring

end ExergyHarvestRatio
