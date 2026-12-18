import ExergyHarvestRatio.Mix
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! S3.6. A collector has a positive output and a positive lifetime cost. -/
noncomputable section
namespace ExergyHarvestRatio

structure Collector where
  efficiency : ℝ
  density : ℝ
  lifetime : ℝ
  massPerArea : ℝ
  unitCost : ℝ
  efficient : 0 < efficiency
  bounded : efficiency ≤ 1
  source : 0 < density
  duration : 0 < lifetime
  mass : 0 < massPerArea
  cost : 0 < unitCost

namespace Collector
variable (a b : Collector)

def areaCost := a.unitCost * a.massPerArea
def ratio := a.efficiency * a.density * a.lifetime / a.areaCost
def intensity := a.massPerArea / (a.efficiency * a.density * a.lifetime)

theorem areaCost_pos : 0 < a.areaCost := mul_pos a.cost a.mass
theorem ratio_pos : 0 < a.ratio :=
  div_pos (mul_pos (mul_pos a.efficient a.source) a.duration) a.areaCost_pos

theorem from_area {A : ℝ} (hA : 0 < A) :
    a.efficiency * a.density * A / (a.areaCost * A / a.lifetime) = a.ratio := by
  rw [ratio, div_div_eq_mul_div, mul_right_comm _ A, mul_div_mul_right _ _ hA.ne']

theorem upper_bound : a.ratio ≤ a.density * a.lifetime / a.areaCost := by
  apply div_le_div_of_nonneg_right _ a.areaCost_pos.le
  rw [mul_assoc]
  exact mul_le_of_le_one_left (mul_pos a.source a.duration).le a.bounded

theorem common_cost (h : a.unitCost = b.unitCost) :
    a.ratio / b.ratio = b.intensity / a.intensity := by
  unfold ratio intensity areaCost
  rw [h]
  have hc := b.cost
  conv_rhs => rw [← mul_one (b.massPerArea / _ / _), ← mul_inv_cancel₀ hc.ne']
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem ranking :
    b.ratio / a.ratio = b.density / a.density * (b.efficiency / a.efficiency) *
      (a.areaCost / b.areaCost) * (b.lifetime / a.lifetime) := by
  simp only [ratio, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem poorer (hj : a.density ≤ b.density) (he : a.efficiency ≤ b.efficiency)
    (ht : a.lifetime ≤ b.lifetime) (hc : b.areaCost ≤ a.areaCost)
    (strict : a.density < b.density ∨ a.efficiency < b.efficiency ∨
      a.lifetime < b.lifetime ∨ b.areaCost < a.areaCost) : 1 < b.ratio / a.ratio := by
  rw [one_lt_div a.ratio_pos, ratio, ratio, div_lt_div_iff₀ a.areaCost_pos b.areaCost_pos]
  have hp := mul_pos a.efficient a.source
  have hq := mul_le_mul he hj a.source.le b.efficient.le
  have hu := mul_le_mul hq ht a.duration.le (mul_pos b.efficient b.source).le
  have hv := mul_pos (mul_pos b.efficient b.source) b.duration
  rcases strict with h | h | h | h
  · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
      (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
        ((mul_lt_mul_of_pos_left h a.efficient).trans_le
          (mul_le_mul_of_nonneg_right he b.source.le)) ht hp.le b.duration) hc
          (mul_pos hp a.duration).le a.areaCost_pos
  · have hs := (mul_lt_mul_of_pos_right h a.source).trans_le
      (mul_le_mul_of_nonneg_left hj b.efficient.le)
    exact (mul_lt_mul_of_pos_right ((mul_lt_mul_of_pos_right hs a.duration).trans_le
      (mul_le_mul_of_nonneg_left ht (mul_pos b.efficient b.source).le)) b.areaCost_pos).trans_le
        (mul_le_mul_of_nonneg_left hc hv.le)
  · exact (mul_lt_mul_of_pos_right ((mul_lt_mul_of_pos_left h hp).trans_le
      (mul_le_mul_of_nonneg_right hq b.duration.le)) b.areaCost_pos).trans_le
        (mul_le_mul_of_nonneg_left hc hv.le)
  · exact (mul_le_mul_of_nonneg_right hu b.areaCost_pos.le).trans_lt (mul_lt_mul_of_pos_left h hv)

end Collector

theorem added_cost {J h d : ℝ} (hj : 0 < J) (hh : 0 < h) (hd : 0 ≤ d) :
    J / (h + d) = (J / h) / (1 + (J / h) * d / J) ∧ J / (h + d) ≤ J / h := by
  refine ⟨?_, div_le_div_of_nonneg_left hj.le hh (le_add_of_nonneg_right hd)⟩
  have hp := add_pos_of_pos_of_nonneg hh hd
  have hq : 0 < 1 + J / h * d / J := by positivity
  field_simp
  ring

open Filter Topology in
theorem added_cost_limit (J h : ℝ) :
    Tendsto (fun d : ℝ => J / (h + d)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)

end ExergyHarvestRatio
