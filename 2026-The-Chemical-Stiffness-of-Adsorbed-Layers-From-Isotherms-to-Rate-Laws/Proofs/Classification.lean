import Proofs.Endpoints

/-! S10. Inverse curves use log activity as the dependent variable.
All limit arguments stay on the physical side of each endpoint. -/
noncomputable section
namespace Proofs
open Real Filter Topology Set

/-- S10.2. For a chosen count, subtract its contribution and normalize the
energy at dilution. H is the finite Henry intercept. -/
def residual (μ c : ℝ → ℝ) (H x : ℝ) := μ x - log x - c x - H

theorem reconstruction {μ c : ℝ → ℝ} {H : ℝ} (hc : Tendsto c (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun x => μ x - log x) (𝓝[>] 0) (𝓝 H) ↔
    Tendsto (residual μ c H) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro h
    simpa [residual] using (h.sub hc).sub_const H
  · intro h
    have g := (h.add hc).add_const H
    rw [zero_add, zero_add] at g
    apply g.congr'
    filter_upwards with x
    unfold residual; ring

theorem residual_pressure {μ c : ℝ → ℝ} {x : ℝ} (H : ℝ)
    (hx : 0 < x) (hm : DifferentiableAt ℝ μ x) (hc : DifferentiableAt ℝ c x) :
    stiffness (residual μ c H) x = stiffness μ x - 1 - stiffness c x := by
  have h := ((hm.hasDerivAt.sub (Real.hasDerivAt_log hx.ne')).sub hc.hasDerivAt).sub_const H
  unfold stiffness residual
  rw [h.deriv]; field_simp; ring

theorem residual_ceiling (μ c : ℝ → ℝ) (H L : ℝ) :
    Tendsto (fun x => μ x - c x) (𝓝[<] 1) (𝓝 L) ↔
    Tendsto (residual μ c H) (𝓝[<] 1) (𝓝 (L-H)) := by
  have hlog : Tendsto log (𝓝[<] 1) (𝓝 0) := by
    simpa using (Real.continuousAt_log one_ne_zero).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  constructor
  · intro h
    have g := (h.sub hlog).sub_const H
    rw [sub_zero] at g
    apply g.congr'
    filter_upwards with x
    unfold residual; ring
  · intro h
    have g := (h.add hlog).add_const H
    rw [add_zero, sub_add_cancel] at g
    apply g.congr'
    filter_upwards with x
    unfold residual; ring

namespace Toth

/-- x^(1/s), written using exp on positive coverage. -/
def root (s x : ℝ) := exp (log x / s)
def activity (s K x : ℝ) := log x - s * log (1 - root s x) - log K

theorem root_deriv {x : ℝ} (s : ℝ) (hx : 0 < x) :
    HasDerivAt (root s) (root s x * (x⁻¹ / s)) x :=
  ((Real.hasDerivAt_log hx.ne').div_const s).exp

theorem root_lt {s x : ℝ} (hs : 0 < s) (hx : 0 < x) (hv : x < 1) :
    root s x < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (Real.log_neg hx hv) hs)

theorem slope {s x : ℝ} (K : ℝ) (hs : 0 < s) (hx : 0 < x) (hv : x < 1) :
    stiffness (activity s K) x = 1 / (1 - root s x) := by
  have h := sub_pos.mpr (root_lt hs hx hv)
  have g := ((root_deriv s hx).const_sub 1).log h.ne'
  have d := ((Real.hasDerivAt_log hx.ne').sub (g.const_mul s)).sub_const (log K)
  unfold stiffness activity
  rw [d.deriv]
  field_simp
  ring

theorem dilute {s : ℝ} (hs : 0 < s) : Tendsto (root s) (𝓝[>] 0) (𝓝 0) := by
  exact Real.tendsto_exp_atBot.comp (Real.tendsto_log_nhdsGT_zero.atBot_div_const hs)

theorem unit_slope {s : ℝ} (hs : 0 < s) (K : ℝ) : unitDilute (stiffness (activity s K)) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).div ((dilute hs).const_sub 1) (by norm_num)
  rw [sub_zero, div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with x hx hv
  exact (slope K hs hx hv).symm

/-- The ceiling expansion is a derivative at v = 0, not a series assumption. -/
theorem vacancy_ratio (s : ℝ) :
    Tendsto (fun v => (1 - root s (1-v))/v) (𝓝[>] 0) (𝓝 (1/s)) := by
  have h : HasDerivAt (fun v => 1 - root s (1-v)) (1/s) 0 := by
    have g := (hasDerivAt_id' (0:ℝ)).const_sub 1
    have d := (root_deriv s (show (0:ℝ) < 1-0 by norm_num)).comp 0 g
    simpa [root, Function.comp_def] using d.const_sub 1
  simpa [root, smul_eq_mul, div_eq_mul_inv, mul_comm] using
    h.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)

theorem remainder {s : ℝ} (K : ℝ) (hs : 0 < s) :
    Tendsto (fun v => activity s K (1-v) + s * log v) (𝓝[>] 0)
      (𝓝 (0 - s * log (1/s) - log K)) := by
  have h := (vacancy_ratio s).log (one_div_pos.mpr hs).ne'
  have id0 : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have g := (id0.const_sub 1).log (by norm_num)
  rw [sub_zero, Real.log_one] at g
  apply ((g.sub (h.const_mul s)).sub_const (log K)).congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with v hv h1
  have hv' : 0 < v := hv
  have h2 := root_lt hs (sub_pos.mpr (show v < 1 from h1)) (sub_lt_self 1 hv')
  rw [Real.log_div (sub_pos.mpr h2).ne' hv'.ne']
  unfold activity; ring

theorem order {s : ℝ} (K : ℝ) (hs : 0 < s) :
    Tendsto (fun v => activity s K (1-v) / (-log v)) (𝓝[>] 0) (𝓝 s) :=
  ceiling_order (μ := fun v => activity s K (1-v)) (remainder K hs)

theorem noninteger {s : ℝ} (K : ℝ) (hs : 0 < s) (frac : ∀ n : ℕ, s ≠ n)
    (n : ℕ) (L : ℝ) :
    ¬ Tendsto (fun v => activity s K (1-v) + n * log v) (𝓝[>] 0) (𝓝 L) :=
  fun h => frac n (unique_demand (μ := fun v => activity s K (1-v)) (remainder K hs) h)

end Toth

/-- S10.10. y is α a^β along z = log a. -/
theorem redlich_peterson {y : ℝ → ℝ} {t β : ℝ} (k : ℝ)
    (hy : HasDerivAt y (β * y t) t) (hp : 0 < 1 + y t) :
    1 / deriv (fun z => k + z - log (1 + y z)) t =
      (1 + y t) / (1 + (1-β)*y t) := by
  have h := ((hasDerivAt_id' t).const_add k).sub ((hy.const_add 1).log hp.ne')
  have g : 1 - β * y t / (1 + y t) = (1 + (1-β)*y t)/(1 + y t) := by field_simp; ring
  rw [h.deriv, g, one_div, inv_div]

end Proofs
