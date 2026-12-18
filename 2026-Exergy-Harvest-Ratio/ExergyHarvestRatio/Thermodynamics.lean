import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! S2. Physical laws enter as hypotheses on states and rates. -/
open MeasureTheory Set
noncomputable section
namespace ExergyHarvestRatio

/-- The chemical term is the sum of environmental potentials times amounts. -/
def exergy (U T S p V chemical : ℝ) := U - T * S + p * V - chemical

/-- S16. Differentiate the exergy with fixed environmental coefficients. -/
theorem exergy_deriv {U S V M : ℝ → ℝ} {u s v m t : ℝ} (T p : ℝ)
    (hu : HasDerivAt U u t) (hs : HasDerivAt S s t)
    (hv : HasDerivAt V v t) (hm : HasDerivAt M m t) :
    HasDerivAt (fun x => exergy (U x) T (S x) p (V x) (M x))
      (exergy u T s p v m) t :=
  ((hu.sub (hs.const_mul T)).add (hv.const_mul p)).sub hm

/-- S2.2.1, one part. The equilibrium energy lies above its supporting
plane, whose constant term vanishes by the environmental Euler identity. -/
theorem part_stability {U E T S p V chemical : ℝ} (internal : E ≤ U)
    (support : T * S - p * V + chemical ≤ E) :
    0 ≤ exergy U T S p V chemical ∧
    (exergy U T S p V chemical = 0 ↔ U = E ∧ E = T * S - p * V + chemical) := by
  unfold exergy
  constructor
  · linarith
  constructor
  · intro h; constructor <;> linarith
  · rintro ⟨h, g⟩; linarith

/-- S2.2.1, aggregation. The equality cases of stability characterize each dead part. -/
theorem system_stability {ι : Type*} [Fintype ι] (X : ι → ℝ) (dead : ι → Prop)
    (hn : ∀ i, 0 ≤ X i) (hz : ∀ i, X i = 0 ↔ dead i) :
    0 ≤ ∑ i, X i ∧ ((∑ i, X i) = 0 ↔ ∀ i, dead i) := by
  refine ⟨Finset.sum_nonneg fun i _ => hn i, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)]
  simp [hz]

/-- S2.3.1. All extensive variables here denote rates. Volume and chemical
rates of the environment are the negatives of those for the parts. -/
theorem balance {ι : Type*} [Fintype ι] (Q W temp : ι → ℝ)
    {T p U S V chemical Uenv Senv σ : ℝ}
    (first : U = (∑ i, Q i) + (∑ i, W i) - Uenv)
    (reservoir : Uenv = T * Senv - p * (-V) - chemical)
    (second : S + Senv = (∑ i, Q i / temp i) + σ) :
    exergy U T S p V chemical =
      (∑ i, (1 - T / temp i) * Q i) + (∑ i, W i) - T * σ := by
  have h : (∑ i, (1 - T / temp i) * Q i) =
      (∑ i, Q i) - T * ∑ i, Q i / temp i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [exergy, first, reservoir, h]
  linarith [congrArg (T * ·) second]

theorem society_balance {total society rest supply T σ : ℝ}
    (parts : total = society + rest) (law : total = supply - T * σ) :
    society = (supply - rest) - T * σ := by linarith

/-- S2.5.3. An arbitrary state score strictly exceeds its dead-state supremum. -/
theorem away_from_equilibrium {α : Type*} (X score : α → ℝ) (dead : Set α)
    (bounded : BddAbove (score '' dead)) (hn : ∀ x, 0 ≤ X x)
    (hz : ∀ x, X x = 0 → x ∈ dead) {x : α}
    (prosperous : sSup (score '' dead) < score x) : 0 < X x := by
  exact (hn x).lt_of_ne fun h => not_le_of_gt prosperous
    (le_csSup bounded ⟨x, hz x h.symm, rfl⟩)

/-- S2.6.1. Integrate the rate law from a dead initial state. -/
theorem creation {a b T : ℝ} (order : a ≤ b) (ambient : 0 < T)
    (X input σ : ℝ → ℝ) (initial : X a = 0)
    (law : ∀ t ∈ uIcc a b, HasDerivAt X (input t - T * σ t) t)
    (entropy : ∀ t ∈ Icc a b, 0 ≤ σ t)
    (hi : IntervalIntegrable input volume a b) (hs : IntervalIntegrable σ volume a b) :
    X b ≤ ∫ t in a..b, input t := by
  have h := hi.sub (hs.const_mul T)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt law h
  rw [initial, sub_zero] at eq
  rw [← eq]
  exact intervalIntegral.integral_mono_on order h hi fun t ht =>
    sub_le_self _ (mul_nonneg ambient.le (entropy t ht))

theorem maintenance {input T σ : ℝ} (ambient : 0 < T) (relax : 0 < σ)
    (stationary : input - T * σ = 0) : input = T * σ ∧ 0 < input :=
  ⟨sub_eq_zero.mp stationary, (sub_eq_zero.mp stationary).symm ▸ mul_pos ambient relax⟩

end ExergyHarvestRatio
