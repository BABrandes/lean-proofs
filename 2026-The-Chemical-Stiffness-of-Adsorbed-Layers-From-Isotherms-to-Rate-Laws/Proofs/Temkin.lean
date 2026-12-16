import Proofs.Endpoints

/-! S7. The complete Temkin curve is distinct from its linear middle range.
Use ℓ = log(Kmax/Kmin), K = Kmax and fractional coverage x. -/
noncomputable section
namespace Proofs.Temkin
open Real Filter Topology

def logActivity (ℓ K x : ℝ) :=
  log (exp (ℓ*x) - 1) - log K - log (1 - exp (-ℓ*(1-x)))

/-- S270, inverting the complete isotherm. -/
theorem inverse {ℓ K a x : ℝ} (hl : 0 < ℓ) (hk : 0 < K) (ha : 0 < a)
    (hx : 0 < x) (hv : x < 1)
    (curve : x = log ((1+K*a)/(1+K*exp (-ℓ)*a)) / ℓ) :
    log a = logActivity ℓ K x := by
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hl hx))
  have hm := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hl) (sub_pos.mpr hv)))
  have ht : 0 < 1+K*exp (-ℓ)*a := by positivity
  have g : exp (ℓ*x) = (1+K*a)/(1+K*exp (-ℓ)*a) := by
    rw [mul_comm, (eq_div_iff hl.ne').mp curve, Real.exp_log (by positivity)]
  rw [eq_div_iff ht.ne'] at g
  rw [logActivity, ← Real.log_div hp.ne' hk.ne', ← Real.log_div (div_pos hp hk).ne' hm.ne']
  congr 1
  rw [eq_div_iff hm.ne', eq_div_iff hk.ne', show -ℓ*(1-x) = ℓ*x + -ℓ by ring, Real.exp_add]
  linarith

/-- S271. The exponential form avoids hyperbolic functions. -/
theorem slope {ℓ x : ℝ} (K : ℝ) (hl : 0 < ℓ) (hx : 0 < x) (hv : x < 1) :
    stiffness (logActivity ℓ K) x =
      x * (ℓ * exp (ℓ*x) / (exp (ℓ*x)-1) +
        ℓ * exp (-ℓ*(1-x)) / (1 - exp (-ℓ*(1-x)))) := by
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hl hx))
  have hm := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hl) (sub_pos.mpr hv)))
  have d := hasDerivAt_id' x
  have p := ((((d.const_mul ℓ).exp).sub_const 1).log hp.ne').sub_const (log K)
  have m := ((((d.const_sub 1).const_mul (-ℓ)).exp).const_sub 1).log hm.ne'
  unfold stiffness logActivity
  rw [(p.sub m).deriv]; ring

private theorem exp_ratio (ℓ : ℝ) :
    Tendsto (fun x => (exp (ℓ*x)-1)/x) (𝓝[>] 0) (𝓝 ℓ) := by
  have d := ((hasDerivAt_id' (0:ℝ)).const_mul ℓ).exp
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
    d.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)

private theorem free_ratio (ℓ : ℝ) :
    Tendsto (fun x => (1-exp (-ℓ*x))/x) (𝓝[>] 0) (𝓝 ℓ) := by
  simpa only [← neg_div, neg_sub, neg_neg] using (exp_ratio (-ℓ)).neg

theorem unit_slope {ℓ : ℝ} (K : ℝ) (hl : 0 < ℓ) :
    unitDilute (stiffness (logActivity ℓ K)) := by
  have hm : 0 < 1 - exp (-ℓ*(1-0)) := by
    simpa using sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hl))
  have a : ContinuousAt (fun x => ℓ * exp (ℓ*x)) 0 := by fun_prop
  have b : ContinuousAt (fun x => ℓ * exp (-ℓ*(1-x)) / (1 - exp (-ℓ*(1-x)))) 0 := by
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact hm.ne'
  have id0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have g := ((a.tendsto.mono_left nhdsWithin_le_nhds).div (exp_ratio ℓ) hl.ne').add
    (id0.mul (b.tendsto.mono_left nhdsWithin_le_nhds))
  simp only [mul_zero, Real.exp_zero, mul_one, div_self hl.ne', zero_mul, add_zero] at g
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with x hx hv
  rw [Pi.div_apply, slope K hl hx hv, div_div_eq_mul_div]; ring

theorem order {ℓ : ℝ} (K : ℝ) (hl : 0 < ℓ) :
    Tendsto (fun v => logActivity ℓ K (1-v) / (-log v)) (𝓝[>] 0) (𝓝 1) := by
  have p : ContinuousAt (fun v => log (exp (ℓ*(1-v))-1) - log K) 0 := by
    apply ContinuousAt.sub _ continuousAt_const
    apply ContinuousAt.log
    · fun_prop
    · simpa using (sub_pos.mpr (Real.one_lt_exp_iff.mpr hl)).ne'
  have g := (p.tendsto.mono_left nhdsWithin_le_nhds).sub ((free_ratio ℓ).log hl.ne')
  refine ceiling_order (μ := fun v => logActivity ℓ K (1-v)) (L := log (exp (ℓ*(1-0))-1) - log K - log ℓ) ?_
  apply g.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  have h : 0 < v := hv
  have hp := sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hl) h))
  unfold logActivity
  rw [Real.log_div hp.ne' h.ne', sub_sub_cancel]; ring

end Proofs.Temkin
