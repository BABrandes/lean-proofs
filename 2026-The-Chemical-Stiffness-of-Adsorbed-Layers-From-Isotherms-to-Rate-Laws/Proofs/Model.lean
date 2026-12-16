import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! S4–S6. All potentials are divided by RT at a fixed positive temperature.
The amount x is measured in fixed reference units. -/
noncomputable section
namespace Proofs
open Real MeasureTheory Set

def potential (standard : ℝ) (cfg energy : ℝ → ℝ) (x : ℝ) :=
  standard + log x + cfg x + energy x

/-- Derivative with respect to the logarithm of amount. -/
def stiffness (f : ℝ → ℝ) (x : ℝ) := x * deriv f x

theorem log_coordinate {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hx : 0 < x) : HasDerivAt (fun z => f (exp z)) (stiffness f x) (log x) := by
  have h := (Real.hasDerivAt_exp (log x))
  rw [Real.exp_log hx] at h
  have g : HasDerivAt f (deriv f x) (exp (log x)) := by rw [Real.exp_log hx]; exact hf.hasDerivAt
  rw [stiffness, mul_comm]
  exact g.comp (log x) h

/-- S5.1. Differentiate row i while varying log amount j.
δ is the Kronecker entry, c and e the two excesses along this coordinate. -/
theorem row_split {c e : ℝ → ℝ} {z : ℝ} (δ offset : ℝ)
    (hc : DifferentiableAt ℝ c z) (he : DifferentiableAt ℝ e z) :
    deriv (fun u => offset + δ * u + c u + e u) z = δ + deriv c z + deriv e z := by
  simpa using (((((hasDerivAt_id' z).const_mul δ).const_add offset).add hc.hasDerivAt).add
    he.hasDerivAt).deriv

theorem decomposition {c e : ℝ → ℝ} {x : ℝ} (u : ℝ) (hx : 0 < x)
    (hc : DifferentiableAt ℝ c x) (he : DifferentiableAt ℝ e x) :
    stiffness (potential u c e) x = 1 + stiffness c x + stiffness e x := by
  have h := (((Real.hasDerivAt_log hx.ne').const_add u).add hc.hasDerivAt).add he.hasDerivAt
  unfold stiffness potential
  rw [h.deriv]
  field_simp
  ring

theorem interaction_unique {S Ξ Ψ : ℝ} (h : S = 1 + Ξ + Ψ) : Ψ = S - 1 - Ξ := by linarith

/-- S4.1. The input is symmetry of the unscaled mixed derivatives. -/
theorem maxwell {ni nj hij hji : ℝ} (hi : 0 < ni) (hj : 0 < nj) (symm : hij = hji) :
    nj * hij / nj = ni * hji / ni := by
  rw [mul_div_cancel_left₀ _ hj.ne', mul_div_cancel_left₀ _ hi.ne', symm]

theorem integral_energy {E : ℝ → ℝ} {x : ℝ} (h : DifferentiableAt ℝ E x) :
    deriv (fun n => n * E n) x - E 0 = E x + x * deriv E x - E 0 := by
  rw [((hasDerivAt_id' x).mul h.hasDerivAt).deriv, one_mul]

theorem stability {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    0 < stiffness f x ↔ 0 < deriv f x := mul_pos_iff_of_pos_left hx

theorem response {S change direct slope : ℝ} (stable : 0 < S)
    (chain : change = S * slope + direct) : slope = (change - direct) / S := by
  rw [eq_div_iff stable.ne']; linarith

/-- Eq. 31. Multiplication by a fixed calibration does not change a log increment. -/
theorem calibration {b x y : ℝ} (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    log (b * y) - log (b * x) = log y - log x := by
  rw [Real.log_mul hb.ne' hy.ne', Real.log_mul hb.ne' hx.ne']; ring

/-- S6.2 and S9.1. In amount coordinates d log x = dx/x. -/
def departure (p : ℝ → ℝ) (a b : ℝ) := ∫ x in a..b, p x / x

theorem integrate_stiffness {a b : ℝ} {f : ℝ → ℝ}
    (positive : ∀ x ∈ uIcc a b, 0 < x)
    (smooth : ∀ x ∈ uIcc a b, DifferentiableAt ℝ f x)
    (integrable : IntervalIntegrable (deriv f) volume a b) :
    departure (stiffness f) a b = f b - f a := by
  unfold departure
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => (smooth x hx).hasDerivAt) integrable]
  apply intervalIntegral.integral_congr
  intro x hx
  exact mul_div_cancel_left₀ _ (positive x hx).ne'

/-- S6.2. A reservoir need match the layer only at the two equilibria. -/
theorem isotherm {a b A B : ℝ} {f : ℝ → ℝ}
    (positive : ∀ x ∈ uIcc a b, 0 < x)
    (smooth : ∀ x ∈ uIcc a b, DifferentiableAt ℝ f x)
    (integrable : IntervalIntegrable (deriv f) volume a b)
    (start : A = f a) (finish : B = f b) :
    B - A = departure (stiffness f) a b := by
  rw [integrate_stiffness positive smooth integrable, start, finish]

theorem termwise {a b : ℝ} (u : ℝ) (c e : ℝ → ℝ) (ha : 0 < a) (hb : 0 < b) :
    potential u c e b - potential u c e a =
      log (b / a) + (c b - c a) + (e b - e a) := by
  rw [Real.log_div hb.ne' ha.ne']; unfold potential; ring

end Proofs
