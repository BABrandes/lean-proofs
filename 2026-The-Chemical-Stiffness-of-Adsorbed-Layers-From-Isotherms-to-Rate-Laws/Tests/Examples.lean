import Proofs
import Mathlib.Tactic.NormNum

/-! Exact checks in dimensionless units. No measured parameters enter. -/
open Proofs

-- Half filling: single-site Langmuir gives 2, while Volmer gives 4.
example : 1 + stiffness (multisite 1) (1/2) = 2 ∧
    1 + stiffness volmer (1/2) = 4 := by
  rw [multisite_pressure 1 (by norm_num : (1:ℝ)/2 < 1), volmer_pressure (by norm_num)]
  norm_num

-- The critical Hill–de Boer state must be included in the zero set.
example : 1 + stiffness volmer (1/3) + stiffness (linear (-2*(27/8))) (1/3) = 0 := by
  rw [volmer_pressure (by norm_num), linear_pressure]; norm_num

-- Sips with n = 2 fails the unit dilute slope, independently of any fit.
example : ¬ unitDilute (stiffness (sips 2)) := sips_fails (by norm_num)

-- Tóth can pass the dilute test while failing the independent-vacancy test.
example (K : ℝ) : unitDilute (stiffness (Toth.activity (3/2) K)) ∧
    ∀ n : ℕ, ∀ L : ℝ, ¬ Filter.Tendsto
      (fun v => Toth.activity (3/2) K (1-v) + n * Real.log v)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  refine ⟨Toth.unit_slope (by norm_num) K, Toth.noninteger K (by norm_num) ?_⟩
  intro n h
  by_cases hn : n ≤ 1
  · have : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    linarith
  · have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith

-- c = 4 at the forward-branch minimum, with liquid activity 1/3.
example : BET.occupancy (1/3) (4/3) = 1 ∧ BET.filmS (1/3) (4/3) = 1 := by
  norm_num [BET.occupancy, BET.filmS, BET.denom]

-- Equal vapour and film activities force zero net rate even away from N = 1.
example (r β : ℝ) : rate r β 2 3 (Real.log 2 - Real.log 3) = 0 := by
  rw [film_rate r β 2 (by norm_num) (by norm_num), sub_self, mul_zero, mul_zero]

-- S11.1 and S11.5 must agree when the charging current is nonzero.
example : (2:ℝ) = 1^2 * 1 * 2 / (1*(2-1*1)) ∧
    (2:ℝ) = 1^2 * 1 * 2 / (1*2) + 1*1 := by norm_num

-- Eq. 37 with normalized charges 1 and 2, w = 3 and q = 2.
example : departure (fun x => 3*x + 2*2*x^2) 1 2 = 9 := by
  rw [platinum_departure 3 2 (by norm_num) (by norm_num)]
  norm_num
