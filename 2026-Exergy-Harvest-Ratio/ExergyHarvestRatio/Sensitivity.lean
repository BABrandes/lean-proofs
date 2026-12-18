import ExergyHarvestRatio.Labor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! S3.3–4 and S3.7.8. Differentials are derivatives along arbitrary real paths. -/
noncomputable section
namespace ExergyHarvestRatio

def atFlux (κ J b r : ℝ) := κ * (J * (1 - 1 / r) - b)

theorem slope {r : ℝ} (hr : 0 < r) (κ J b : ℝ) :
    HasDerivAt (atFlux κ J b) (κ * J / r ^ 2) r := by
  have inv := (hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_id' r) hr.ne'
  convert ((((inv.const_sub 1).const_mul J).sub_const b).const_mul κ) using 1
  ring

/-- S93. The derivative with respect to log r is r times the ordinary derivative. -/
theorem elasticity {κ J b r : ℝ} (hk : 0 < κ) (hj : 0 < J) (hb : b < J)
    (hr : 0 < r) (above : threshold J b < r) :
    r * deriv (fun x => Real.log (atFlux κ J b x)) r = 1 / (r / threshold J b - 1) := by
  have hp : 0 < atFlux κ J b r := (above_threshold hk hj hb hr).mpr above
  rw [((slope hr κ J b).log hp.ne').deriv]
  have ht : 0 < threshold J b := one_div_pos.mpr (sub_pos.mpr ((div_lt_one hj).mpr hb))
  have hd := sub_pos.mpr ((one_lt_div ht).mpr above)
  rw [← mul_div_assoc, div_eq_div_iff hp.ne' hd.ne', one_mul, threshold, div_div_eq_mul_div, div_one, atFlux]
  field_simp
  ring

/-- The loss from r to r-d exceeds the loss from r+d to r. -/
theorem accelerating_loss {κ J r d : ℝ} (b : ℝ) (hk : 0 < κ) (hj : 0 < J)
    (hd : 0 < d) (low : d < r) :
    atFlux κ J b (r + d) - atFlux κ J b r < atFlux κ J b r - atFlux κ J b (r - d) := by
  have hr := hd.trans low
  have hm := sub_pos.mpr low
  have hp := add_pos hr hd
  have h : 0 < 2 * κ * J * d ^ 2 / ((r - d) * r * (r + d)) := by positivity
  apply sub_pos.mp
  convert h using 1
  unfold atFlux
  field_simp
  ring

theorem marginal (κ r other b x : ℝ) :
    HasDerivAt (fun y => κ * (other + y * (1 - 1 / r) - b)) (κ * (1 - 1 / r)) x := by
  simpa using (((((hasDerivAt_id' x).mul_const (1 - 1 / r)).const_add other).sub_const b).const_mul κ)

theorem Mix.euler {ι : Type*} [Fintype ι] (m : Mix ι) (κ b : ℝ) :
    m.prosperity κ b + κ * b = ∑ i, m.flux i * (κ * (1 - 1 / m.ratio i)) := by
  rw [Mix.prosperity, m.net_sum, mul_sub, sub_add_cancel, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem exchange (κ J b C d incoming outgoing : ℝ) :
    κ * (J * (1 - (C + d / incoming - d / outgoing)) - b) - κ * (J * (1 - C) - b) =
      κ * J * (1 / outgoing - 1 / incoming) * d := by ring

variable {ι : Type*} [Fintype ι] {t : ℝ}

theorem cost_deriv {s r : ι → ℝ → ℝ} {ds dr : ι → ℝ}
    (hs : ∀ i, HasDerivAt (s i) (ds i) t) (hr : ∀ i, HasDerivAt (r i) (dr i) t)
    (hp : ∀ i, 0 < r i t) :
    HasDerivAt (fun x => ∑ i, s i x / r i x)
      ((∑ i, ds i / r i t) - ∑ i, s i t / r i t ^ 2 * dr i) t := by
  rw [← Finset.sum_sub_distrib]
  apply HasDerivAt.sum
  intro i _
  convert (hs i).div (hr i) (hp i).ne' using 1
  field_simp [(hp i).ne']
  ring

theorem differential {J C : ℝ → ℝ} {dJ dC : ℝ} (κ b : ℝ)
    (hj : HasDerivAt J dJ t) (hc : HasDerivAt C dC t) :
    HasDerivAt (fun x => κ * (J x * (1 - C x) - b))
      (κ * (1 - C t) * dJ - κ * J t * dC) t := by
  convert (((hj.mul (hc.const_sub 1)).sub_const b).const_mul κ) using 1
  ring

theorem labor_differential {B C W : ℝ → ℝ} {dB dC dW : ℝ} (κ b : ℝ)
    (budget : HasDerivAt B dB t) (cost : HasDerivAt C dC t) (labor : HasDerivAt W dW t)
    (hd : 0 < 1 - C t + W t) :
    HasDerivAt (fun x => atLabor κ (B x) b (C x) (W x))
      (κ * ((1 - C t) / (1 - C t + W t)) * dB -
       κ * B t * (W t * dC + (1 - C t) * dW) / (1 - C t + W t)^2) t := by
  have n := cost.const_sub 1
  have q := n.div (n.add labor) hd.ne'
  convert (((budget.mul q).sub_const b).const_mul κ) using 1
  field_simp
  ring

/-- S209. All three inputs can vary along the same path. -/
theorem labor_cost_deriv {s r w : ι → ℝ → ℝ} {ds dr dw : ι → ℝ}
    (hs : ∀ i, HasDerivAt (s i) (ds i) t) (hr : ∀ i, HasDerivAt (r i) (dr i) t)
    (hw : ∀ i, HasDerivAt (w i) (dw i) t) (hp : ∀ i, 0 < r i t) :
    HasDerivAt (fun x => ∑ i, w i x * (s i x / r i x))
      (∑ i, (w i t / r i t * ds i + s i t / r i t * dw i -
        w i t * s i t / r i t ^ 2 * dr i)) t := by
  apply HasDerivAt.sum
  intro i _
  convert (hw i).mul ((hs i).div (hr i) (hp i).ne') using 1
  field_simp [(hp i).ne']
  ring

theorem labor_slopes {κ B C W : ℝ} (b : ℝ) (hk : 0 < κ) (hb : 0 < B)
    (hc : C < 1) (hw : 0 < W) :
    deriv (fun x => atLabor κ B b x W) C < 0 ∧
    deriv (fun x => atLabor κ B b C x) W < 0 := by
  have hn := sub_pos.mpr hc
  have hd := add_pos hn hw
  have h := labor_differential κ b (hasDerivAt_const C B) (hasDerivAt_id' C)
    (hasDerivAt_const C W) hd
  have g := labor_differential κ b (hasDerivAt_const W B) (hasDerivAt_const W C)
    (hasDerivAt_id' W) hd
  rw [h.deriv, g.deriv]
  simp only [mul_zero, mul_one, add_zero, zero_add, sub_neg]
  constructor <;> positivity

theorem common_slope {r w : ℝ} (κ B b : ℝ) (hr : 1 < r) (hw : 0 < w) :
    HasDerivAt (fun x => κ * (B * ((x - 1) / (x - 1 + w)) - b))
      (κ * B * w / (r - 1 + w)^2) r := by
  have h := (hasDerivAt_id' r).sub_const 1
  have hd := add_pos (sub_pos.mpr hr) hw
  have q := h.div (h.add_const w) hd.ne'
  convert (((q.const_mul B).sub_const b).const_mul κ) using 1
  ring

end ExergyHarvestRatio
