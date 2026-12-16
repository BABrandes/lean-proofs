import Proofs.Layers

/-! S3, S5, S7 and S10. Limits are one-sided on the physical domain.
A unit dilute slope is necessary. A finite Henry intercept is a separate test. -/
noncomputable section
namespace Proofs
open Real Filter Topology Set

def unitDilute (S : ℝ → ℝ) := Tendsto S (𝓝[>] 0) (𝓝 1)

theorem dilute_law {c e : ℝ → ℝ} (u : ℝ)
    (hc : ∀ᶠ x in 𝓝[>] (0:ℝ), DifferentiableAt ℝ c x)
    (he : ∀ᶠ x in 𝓝[>] (0:ℝ), DifferentiableAt ℝ e x)
    (sc : Tendsto (stiffness c) (𝓝[>] 0) (𝓝 0))
    (se : Tendsto (stiffness e) (𝓝[>] 0) (𝓝 0)) :
    unitDilute (stiffness (potential u c e)) := by
  have h := ((sc.const_add 1).add se)
  rw [add_zero, add_zero] at h
  apply h.congr'
  filter_upwards [hc, he, self_mem_nhdsWithin] with x h₁ h₂ hx
  exact (decomposition u hx h₁ h₂).symm

theorem finite_intercept {c e : ℝ → ℝ} (u : ℝ)
    (hc : Tendsto c (𝓝[>] 0) (𝓝 0)) (he : Tendsto e (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun x => potential u c e x - log x) (𝓝[>] 0) (𝓝 u) := by
  have h := (hc.const_add u).add he
  rw [add_zero, add_zero] at h
  apply h.congr'
  filter_upwards with x
  unfold potential; ring

theorem temkin_fails (w : ℝ) : ¬ unitDilute (stiffness (linear w)) := by
  have h : Tendsto (stiffness (linear w)) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [show stiffness (linear w) = fun x => w*x from funext (linear_pressure w)]
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0 : ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))).const_mul w
  exact fun g => zero_ne_one (tendsto_nhds_unique h g)

theorem virial_restores (w u : ℝ) :
    unitDilute (stiffness (potential u (fun _ => 0) (linear w))) := by
  apply dilute_law
  · exact Eventually.of_forall fun _ => differentiableAt_const _
  · exact Eventually.of_forall fun x => ((hasDerivAt_id' x).const_mul w).differentiableAt
  · simp_rw [show stiffness (fun _ => 0) = fun _ => 0 from funext henry]
    exact tendsto_const_nhds
  · rw [show stiffness (linear w) = fun x => w*x from funext (linear_pressure w)]
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0 : ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))).const_mul w

/-- S3.12 and S10.2. v is the vacancy fraction. Finite remainder fixes the order. -/
theorem ceiling_order {μ : ℝ → ℝ} {s L : ℝ}
    (finite : Tendsto (fun v => μ v + s * log v) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun v => μ v / (-log v)) (𝓝[>] 0) (𝓝 s) := by
  have top : Tendsto (fun v => -log v) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h := (finite.div_atTop top).add_const s
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [top.eventually (eventually_gt_atTop 0)] with v hv
  have hn : log v ≠ 0 := by change 0 < -log v at hv; linarith
  field_simp

theorem unique_demand {μ : ℝ → ℝ} {s t L M : ℝ}
    (hs : Tendsto (fun v => μ v + s * log v) (𝓝[>] 0) (𝓝 L))
    (ht : Tendsto (fun v => μ v + t * log v) (𝓝[>] 0) (𝓝 M)) : s = t :=
  tendsto_nhds_unique (ceiling_order hs) (ceiling_order ht)

/-- S10.4. Inverse Sips isotherm, up to a constant log activity. -/
def sips (n x : ℝ) := (log x - log (1 - x)) / n

theorem sips_slope {x : ℝ} (n : ℝ) (hx : 0 < x) (hv : x < 1) :
    stiffness (sips n) x = 1/n + (1/n)*(x/(1-x)) := by
  have h := (Real.hasDerivAt_log hx.ne').sub
    (((hasDerivAt_id' x).const_sub 1).log (sub_pos.mpr hv).ne')
  unfold stiffness sips
  rw [(h.div_const n).deriv]
  rw [sub_eq_add_neg, add_div, mul_add, ← mul_div_assoc, mul_inv_cancel₀ hx.ne']
  ring

theorem sips_fails {n : ℝ} (hn : n ≠ 1) : ¬ unitDilute (stiffness (sips n)) := by
  have h : Tendsto (fun x => 1/n + (1/n)*(x/(1-x))) (𝓝[>] (0:ℝ)) (𝓝 (1/n)) := by
    have hc : ContinuousAt (fun x : ℝ => 1/n + (1/n)*(x/(1-x))) 0 := by
      fun_prop (disch := norm_num)
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Ioi 0)
  have g : Tendsto (stiffness (sips n)) (𝓝[>] 0) (𝓝 (1/n)) := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with x hx hv
    exact (sips_slope n hx hv).symm
  intro u
  exact hn (by simpa using (tendsto_nhds_unique g u : 1/n = 1))

theorem freundlich_slope {x : ℝ} (ν : ℝ) (hx : 0 < x) :
    stiffness (fun y => log y / ν) x = 1/ν := by
  rw [stiffness, ((Real.hasDerivAt_log hx.ne').div_const ν).deriv,
    ← mul_div_assoc, mul_inv_cancel₀ hx.ne']

theorem freundlich_fails {ν : ℝ} (h : ν ≠ 1) :
    ¬ unitDilute (stiffness (fun y => log y / ν)) := by
  intro g
  have lim : Tendsto (stiffness (fun y => log y / ν)) (𝓝[>] 0) (𝓝 (1/ν)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (freundlich_slope ν hx).symm
  exact h (by simpa using (tendsto_nhds_unique lim g : 1/ν = 1))

/-- S10.15. Inverse Jovanović log activity up to an additive constant. -/
theorem jovanovic_slope {x : ℝ} (hx : 0 < x) (hv : x < 1) :
    stiffness (fun y => log (-log (1-y))) x = -x / ((1-x)*log (1-x)) := by
  have h := ((hasDerivAt_id' x).const_sub 1).log (sub_pos.mpr hv).ne'
  have hn := neg_pos.mpr (Real.log_neg (sub_pos.mpr hv) (by linarith))
  rw [stiffness, (h.neg.log hn.ne').deriv]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- S10.16. z = -log(vacancy), so log activity is log z plus a constant. -/
theorem jovanovic_order (k : ℝ) :
    Tendsto (fun z => (log z + k) / z) atTop (𝓝 0) := by
  have h : Tendsto (fun z : ℝ => log z / z) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simpa [add_div] using h.add ((tendsto_const_nhds (x := k)).div_atTop tendsto_id)

/-- S10.17. z = log(p₀/p) and c = (RT/E₀)². -/
theorem dubinin_slope {c z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    -1 / deriv (fun u : ℝ => -c*u^2) z = (1/(2*c)) / z := by
  rw [(((hasDerivAt_id' z).pow 2).const_mul (-c)).deriv]
  field_simp
  ring

theorem dubinin_dilute (c : ℝ) : Tendsto (fun z : ℝ => (1/(2*c)) / z) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

end Proofs
