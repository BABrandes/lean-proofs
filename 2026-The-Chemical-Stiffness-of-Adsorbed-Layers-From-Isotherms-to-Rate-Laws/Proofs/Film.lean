import Proofs.Model

/-! S8. Parameterize both activities by z = μᵣₛᵥ / RT along an isotherm.
At the evaluation point, x is liquid activity and y first-layer activity. -/
noncomputable section
namespace Proofs.BET
open Real Filter Topology

def partition (x y : ℝ) := 1 + y / (1 - x)
def denom (x y : ℝ) := (1 - x) * (1 - x + y)
def occupancy (x y : ℝ) := y / denom x y
def filmS (x y : ℝ) := denom x y / (1 - x^2 + x*y)
def pressure (x y : ℝ) := (y*(1-2*x) - 2*x*(1-x)) / (1 - x^2 + x*y)

theorem stack {x : ℝ} (y : ℝ) (hx : 0 ≤ x) (h : x < 1) :
    1 + (∑' n : ℕ, y * x^n) = partition x y := by
  rw [((hasSum_geometric_of_lt_one hx h).mul_left y).tsum_eq, partition, div_eq_mul_inv]

variable {X Y : ℝ → ℝ} {t : ℝ}

theorem occupancy_from_partition (hx : HasDerivAt X (X t) t) (hy : HasDerivAt Y (Y t) t)
    (hl : X t < 1) (hf : 0 < Y t) :
    HasDerivAt (fun z => log (partition (X z) (Y z))) (occupancy (X t) (Y t)) t := by
  have v := sub_pos.mpr hl
  have p := add_pos v hf
  have q := (hy.div (hx.const_sub 1) v.ne').const_add 1
  have h : 0 < 1 + Y t / (1 - X t) := add_pos one_pos (div_pos hf v)
  convert q.log h.ne' using 1
  unfold occupancy denom
  field_simp
  ring

theorem denom_pos {x y : ℝ} (hl : x < 1) (hf : 0 < y) : 0 < denom x y :=
  mul_pos (sub_pos.mpr hl) (add_pos (sub_pos.mpr hl) hf)

theorem slope_pos {x y : ℝ} (hx : 0 < x) (hl : x < 1) (hf : 0 < y) :
    0 < 1 - x^2 + x*y := by
  nlinarith [mul_pos (sub_pos.mpr hl) (add_pos one_pos hx), mul_pos hx hf]

/-- S8.7. Differentiate log occupancy, then invert its slope. -/
theorem inverse_slope (hx : HasDerivAt X (X t) t) (hy : HasDerivAt Y (Y t) t)
    (hp : 0 < X t) (hl : X t < 1) (hf : 0 < Y t) :
    1 / deriv (fun z => log (occupancy (X z) (Y z))) t = filmS (X t) (Y t) := by
  have hd := denom_pos hl hf
  have h := hx.const_sub 1
  have dn := h.mul (h.add hy)
  have dn' : HasDerivAt (fun z => denom (X z) (Y z)) _ t := dn
  have q := (hy.div dn' hd.ne').log (div_pos hf hd).ne'
  unfold occupancy filmS
  rw [q.deriv]
  have hs := slope_pos hp hl hf
  rw [one_div, inv_eq_iff_eq_inv, inv_div]
  field_simp
  unfold denom
  ring

theorem interaction {x y : ℝ} (hx : 0 < x) (hl : x < 1) (hf : 0 < y) :
    filmS x y = 1 + pressure x y := by
  have hd := slope_pos hx hl hf
  unfold filmS pressure denom
  field_simp
  ring

theorem closure {x y : ℝ} (hl : x < 1) (hf : 0 < y) :
    log (occupancy x y) + log (denom x y) = log y := by
  rw [occupancy, Real.log_div hf.ne' (denom_pos hl hf).ne', sub_add_cancel]

theorem dilute (c : ℝ) : Tendsto (fun x => filmS x (c*x)) (𝓝[>] 0) (𝓝 1) := by
  have h : ContinuousAt (fun x => filmS x (c*x)) 0 := by
    unfold filmS denom
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · norm_num
  simpa [ContinuousWithinAt, filmS, denom] using h.continuousWithinAt (s := Set.Ioi 0)

theorem saturation {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x => filmS x (c*x)) (𝓝[<] 1) (𝓝 0) := by
  have h : ContinuousAt (fun x => filmS x (c*x)) 1 := by
    unfold filmS denom
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · simpa using hc.ne'
  simpa [ContinuousWithinAt, filmS, denom] using h.continuousWithinAt (s := Set.Iio 1)

/-- S9.9. The base raised to -β is maximal at the sticking minimum. -/
theorem forward_extremum {c : ℝ} (hc : 2 < c) (x : ℝ) :
    denom x (c*x) ≤ c^2 / (4*(c-1)) ∧
    (denom x (c*x) = c^2 / (4*(c-1)) ↔ x = (c-2)/(2*(c-1))) := by
  have hp : 0 < c-1 := by linarith
  have h : c^2 - denom x (c*x) * (4*(c-1)) = (x*(2*(c-1)) - (c-2))^2 := by
    unfold denom; ring
  rw [le_div_iff₀ (by positivity), eq_div_iff (by positivity), eq_div_iff (by positivity)]
  constructor
  · linarith [sq_nonneg (x*(2*(c-1)) - (c-2))]
  constructor
  · intro he; nlinarith [sq_eq_zero_iff.mp (show (x*(2*(c-1)) - (c-2))^2 = 0 by linarith)]
  · intro he; rw [he] at h; linarith

end Proofs.BET
