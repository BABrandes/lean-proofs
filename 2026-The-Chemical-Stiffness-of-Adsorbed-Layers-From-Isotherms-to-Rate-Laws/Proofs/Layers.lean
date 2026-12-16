import Proofs.Model

/-! S3–S7. x is fractional coverage, so the vacant fraction is 1-x.
A linear excess has dimensionless coefficient w. -/
noncomputable section
namespace Proofs
open Real

def multisite (s x : ℝ) := -s * log (1 - x)
def volmer (x : ℝ) := -log (1 - x) + x / (1 - x)
def linear (w x : ℝ) := w * x

theorem henry (x : ℝ) : stiffness (fun _ => 0) x = 0 := by simp [stiffness]

/-- S5.4, partial derivative along a change in amount j. -/
theorem steric_entry {n V : ℝ} (si sj : ℝ) (hv : 0 < V - sj * n) :
    stiffness (fun y => -si * log (V - sj * y)) n = si * sj * n / (V - sj * n) := by
  have h := ((((hasDerivAt_id' n).const_mul sj).const_sub V).log hv.ne').const_mul (-si)
  rw [stiffness, h.deriv]; ring

theorem multisite_pressure {x : ℝ} (s : ℝ) (hx : x < 1) :
    stiffness (multisite s) x = s * x / (1 - x) := by
  have h := (((hasDerivAt_id' x).const_sub 1).log (sub_pos.mpr hx).ne').const_mul (-s)
  unfold stiffness multisite
  rw [h.deriv]; ring

theorem volmer_pressure {x : ℝ} (hx : x < 1) :
    stiffness volmer x = x * (2 - x) / (1 - x)^2 := by
  have hv := sub_pos.mpr hx
  have h := (hasDerivAt_id' x).const_sub 1
  have g := (h.log hv.ne').neg.add ((hasDerivAt_id' x).div h hv.ne')
  unfold stiffness volmer
  rw [g.deriv]
  field_simp
  ring

theorem linear_pressure (w x : ℝ) : stiffness (linear w) x = w * x := by
  unfold stiffness linear
  rw [((hasDerivAt_id' x).const_mul w).deriv]; ring

/-- S6.4 and S7.3. Set s=1 for Langmuir, w=0 for no interactions,
or s=0 for the first-order virial form. -/
theorem multisite_isotherm {x y : ℝ} (s w u : ℝ) (hx : 0 < x) (hy : 0 < y)
    (vx : x < 1) (vy : y < 1) :
    potential u (multisite s) (linear w) y - potential u (multisite s) (linear w) x =
      log (y / x) - s * log ((1 - y) / (1 - x)) + w * (y - x) := by
  rw [termwise u _ _ hx hy, Real.log_div (sub_pos.mpr vy).ne' (sub_pos.mpr vx).ne']
  unfold multisite linear
  ring

theorem volmer_isotherm {x y : ℝ} (e : ℝ → ℝ) (u : ℝ) (hx : 0 < x) (hy : 0 < y)
    (vx : x < 1) (vy : y < 1) :
    potential u volmer e y - potential u volmer e x =
      log (y / x) - log ((1 - y) / (1 - x)) + y / (1 - y) - x / (1 - x) + (e y - e x) := by
  rw [termwise u _ _ hx hy, Real.log_div (sub_pos.mpr vy).ne' (sub_pos.mpr vx).ne']
  unfold volmer
  ring

/-- S7.2. Energetic closure on the Henry count. -/
theorem closure {x y : ℝ} (e : ℝ → ℝ) (u : ℝ) (hx : 0 < x) (hy : 0 < y) :
    potential u (fun _ => 0) e y - potential u (fun _ => 0) e x =
      log (y / x) + (e y - e x) := by
  rw [termwise u _ _ hx hy]; ring

theorem virial_gap {x y : ℝ} (w u : ℝ) (hx : 0 < x) (hy : 0 < y) :
    potential u (fun _ => 0) (linear w) y - potential u (fun _ => 0) (linear w) x -
      w * (y - x) = log (y / x) := by
  rw [closure _ _ hx hy]; unfold linear; ring

/-- S5.8. The critical point is the unique equality case of the cubic bound. -/
theorem packing_bound {x : ℝ} (hx : x < 1) :
    x * (1 - x)^2 ≤ 4 / 27 ∧ (x * (1 - x)^2 = 4 / 27 ↔ x = 1 / 3) := by
  have h : 0 < 4 - 3*x := by linarith
  have eq : 4 - 27*x*(1-x)^2 = (4-3*x)*(3*x-1)^2 := by ring
  refine ⟨by linarith [mul_nonneg h.le (sq_nonneg (3*x-1))], ?_⟩
  constructor
  · intro g
    have z : (4-3*x)*(3*x-1)^2 = 0 := by linarith
    have := (mul_eq_zero.mp z).resolve_left h.ne'
    nlinarith
  · intro g; rw [g]; ring

theorem spinodal {x a : ℝ} (hx : 0 < x) (hv : x < 1)
    (zero : 1 + stiffness volmer x + stiffness (linear (-2*a)) x = 0) :
    27 / 8 ≤ a ∧ (a = 27 / 8 ↔ x = 1 / 3) := by
  rw [volmer_pressure hv, linear_pressure] at zero
  have v := sub_pos.mpr hv
  field_simp at zero
  have eq : a * (x * (1 - x)^2) = 1 / 2 := by linarith
  have hp := mul_pos hx (pow_pos v 2)
  have bound := packing_bound hv
  refine ⟨le_of_mul_le_mul_right (by rw [eq]; linarith [bound.1]) hp, ?_⟩
  rw [← bound.2]
  constructor
  · intro h; rw [h] at eq; linarith
  · intro h; rw [h] at eq; linarith

end Proofs
