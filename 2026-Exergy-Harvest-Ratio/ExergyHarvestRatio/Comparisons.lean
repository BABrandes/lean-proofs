import ExergyHarvestRatio.Collectors
import ExergyHarvestRatio.Sensitivity

/-! Consequences for choosing and replacing technologies. -/
namespace ExergyHarvestRatio

variable {ι : Type*} [Fintype ι]

theorem Mix.prosperous_iff (m : Mix ι) {κ b : ℝ} (hk : 0 < κ) (hb : b < m.gross) :
    0 < m.prosperity κ b ↔ threshold m.gross b < m.effective := by
  rw [m.prosperity_law]
  exact above_threshold hk m.gross_pos hb m.effective_pos

theorem Mix.best_flux_bound (m : Mix ι) {κ r : ℝ} (b : ℝ) (hk : 0 < κ)
    (best : ∀ i, m.ratio i ≤ r) : m.prosperity κ b ≤ atFlux κ m.gross b r := by
  rw [m.prosperity_law, atFlux]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (one_div_le_one_div_of_le m.effective_pos (m.best_ratio best)) 1) m.gross_pos.le) b) hk.le

theorem Mix.best_labor_bound (m : Mix ι) (w : ι → ℝ) {κ B q : ℝ} (b : ℝ)
    (hk : 0 < κ) (hb : 0 < B) (hc : m.cost < 1) (hw : ∀ i, 0 < w i)
    (best : ∀ i, (m.ratio i - 1) / w i ≤ q) :
    atLabor κ B b m.cost (m.laborCost w) ≤ κ * (B * (q / (1 + q)) - b) := by
  have hp := m.laborCost_pos w hw
  have h := m.best_labor w hw best
  have hn := sub_pos.mpr hc
  have hq := (div_pos hn hp).trans_le h
  rw [atLabor, mul_le_mul_iff_of_pos_left hk, sub_le_sub_iff_right,
    mul_le_mul_iff_of_pos_left hb, div_le_div_iff₀ (add_pos hn hp) (add_pos one_pos hq)]
  linarith [(div_le_iff₀ hp).mp h]

/-- A pure mix attains both bounds when its technology is the respective maximizer. -/
theorem Mix.pure_returns (m : Mix ι) (i : ι) (only : ∀ j, j ≠ i → m.share j = 0)
    (w : ι → ℝ) :
    m.effective = m.ratio i ∧ (1 - m.cost) / m.laborCost w = (m.ratio i - 1) / w i := by
  have hi := m.shares_sum
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => only j hj)] at hi
  have h : m.cost = 1 / m.ratio i := by
    rw [Mix.cost, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), hi]
    intro j _ hj
    rw [only j hj, zero_div]
  have g : m.laborCost w = w i * (1 / m.ratio i) := by
    rw [Mix.laborCost, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), hi]
    intro j _ hj
    rw [only j hj, zero_div, mul_zero]
  rw [Mix.effective, g, h, one_div_one_div, mul_one_div, div_div_eq_mul_div,
    sub_mul, one_mul, one_div_mul_cancel (m.positive i).ne']
  exact ⟨rfl, rfl⟩

/-- S3.7.10. The post-transfer costs must still leave a positive net share. -/
theorem worse_transfer {κ B C W d i k u v : ℝ} (b : ℝ) (hk : 0 < κ) (hb : 0 < B)
    (hw : 0 < W) (hd : 0 < d) (hi : 0 < i) (lower : i < k)
    (hv : 0 < v) (higher : v ≤ u) (viable : C + d / i - d / k < 1) :
    atLabor κ B b (C + d / i - d / k) (W + u * (d / i) - v * (d / k)) <
      atLabor κ B b C W := by
  have h := div_lt_div_of_pos_left hd hi lower
  have g := (mul_lt_mul_of_pos_left h hv).trans_le (mul_le_mul_of_nonneg_right higher
    (div_pos hd hi).le)
  have hc : C < C + d / i - d / k := by linarith
  have hm : W < W + u * (d / i) - v * (d / k) := by linarith
  rw [labor_order b hk hb (hc.trans viable) viable hw (hw.trans hm)]
  exact (div_lt_div_of_pos_right (sub_lt_sub_left hc 1) (hw.trans hm)).trans
    (div_lt_div_of_pos_left (sub_pos.mpr (hc.trans viable)) hw hm)

/-- Section 7, Eq. (29) to Eq. (24). One strictly worse property suffices
when none improves and labor intensity does not decrease. -/
theorem Collector.transfer_decline (i k : Collector)
    (density : i.density ≤ k.density) (demand : k.areaCost ≤ i.areaCost)
    (life : i.lifetime ≤ k.lifetime) (eff : i.efficiency ≤ k.efficiency)
    (strict : i.density < k.density ∨ i.efficiency < k.efficiency ∨
      i.lifetime < k.lifetime ∨ k.areaCost < i.areaCost)
    {κ J B C W d u v : ℝ} (b : ℝ) (hk : 0 < κ) (hj : 0 < J) (hb : 0 < B)
    (hw : 0 < W) (hd : 0 < d) (hv : 0 < v) (labor : v ≤ u)
    (viable : C + d / i.ratio - d / k.ratio < 1) :
    let C' := C + d / i.ratio - d / k.ratio
    let W' := fun w => W + w * (d / i.ratio) - v * (d / k.ratio)
    let before := κ * (J * (1 - C) - b)
    let after := κ * (J * (1 - C') - b)
    i.ratio < k.ratio ∧
    before - after = κ * J * d * (k.ratio / i.ratio - 1) / k.ratio ∧
    after < before ∧
    atLabor κ B b C' (W' u) < atLabor κ B b C W := by
  have lower := (one_lt_div i.ratio_pos).mp
    (i.poorer k density eff life demand strict)
  have more := div_lt_div_of_pos_left hd i.ratio_pos lower
  have hcost : C < C + d / i.ratio - d / k.ratio := by linarith
  refine ⟨lower, ?_, ?_, ?_⟩
  · field_simp [i.ratio_pos.ne', k.ratio_pos.ne']
    ring
  · exact mul_lt_mul_of_pos_left (sub_lt_sub_right
      (mul_lt_mul_of_pos_left (sub_lt_sub_left hcost 1) hj) b) hk
  · exact worse_transfer b hk hb hw hd i.ratio_pos lower hv labor viable

/-- Section 7, lines 320–326 and SI S39. Transfer a positive gross share d
from k to i at fixed technology parameters. C and W are the original costs.
Compare the same transfer with and without the increase in labor intensity. -/
theorem Collector.transfer_loss (i k : Collector)
    (density : i.density < k.density) (demand : k.areaCost < i.areaCost)
    (life : i.lifetime < k.lifetime) (eff : i.efficiency ≤ k.efficiency)
    {κ J B C W d u v : ℝ} (b : ℝ) (hk : 0 < κ) (hj : 0 < J) (hb : 0 < B)
    (hw : 0 < W) (hd : 0 < d) (hv : 0 < v) (labor : v < u)
    (viable : C + d / i.ratio - d / k.ratio < 1) :
    let C' := C + d / i.ratio - d / k.ratio
    let W' := fun w => W + w * (d / i.ratio) - v * (d / k.ratio)
    let before := κ * (J * (1 - C) - b)
    let after := κ * (J * (1 - C') - b)
    i.ratio < k.ratio ∧
    before - after = κ * J * d * (k.ratio / i.ratio - 1) / k.ratio ∧
    after < before ∧
    atLabor κ B b C' (W' u) < atLabor κ B b C' (W' v) ∧
    atLabor κ B b C' (W' v) < atLabor κ B b C W := by
  obtain ⟨lower, loss, decline, base⟩ := i.transfer_decline k density.le demand.le
    life.le eff (.inl density) b hk hj hb hw hd hv le_rfl viable
  have more := div_lt_div_of_pos_left hd i.ratio_pos lower
  have extra := mul_lt_mul_of_pos_right labor (div_pos hd i.ratio_pos)
  have hwv : 0 < W + v * (d / i.ratio) - v * (d / k.ratio) := by
    linarith [mul_lt_mul_of_pos_left more hv]
  have hwu : W + v * (d / i.ratio) - v * (d / k.ratio) <
      W + u * (d / i.ratio) - v * (d / k.ratio) := by linarith
  refine ⟨lower, loss, decline, ?_, base⟩
  exact (labor_order b hk hb viable viable hwv (hwv.trans hwu)).mpr
    (div_lt_div_of_pos_left (sub_pos.mpr viable) hwv hwu)

theorem common_labor {r w : ℝ} (κ B b : ℝ) (hr : 1 < r) :
    atLabor κ B b (1 / r) (w / r) = κ * (B * ((r - 1) / (r - 1 + w)) - b) ∧
    w / r / (1 - 1 / r + w / r) = w / (r - 1 + w) := by
  have hp := zero_lt_one.trans hr
  have h : 1 - 1 / r + w / r = (r - 1 + w) / r := by field_simp
  rw [atLabor, h, div_div_eq_mul_div, sub_mul, one_mul, one_div_mul_cancel hp.ne',
    div_div_eq_mul_div, div_mul_cancel₀ _ hp.ne']
  exact ⟨rfl, rfl⟩

theorem common_threshold {κ B b r w : ℝ} (hk : 0 < κ) (hb : b < B)
    (hr : 1 < r) (hw : 0 < w) :
    0 < atLabor κ B b (1 / r) (w / r) ↔ 1 + w * b / (B - b) < r := by
  have hp := zero_lt_one.trans hr
  rw [labor_threshold hk hb ((div_lt_one hp).mpr hr) (div_pos hw hp),
    div_div_eq_mul_div, sub_mul, one_mul, one_div_mul_cancel hp.ne',
    div_lt_div_iff₀ (sub_pos.mpr hb) hw, ← lt_sub_iff_add_lt', div_lt_iff₀ (sub_pos.mpr hb)]
  ring_nf

end ExergyHarvestRatio
