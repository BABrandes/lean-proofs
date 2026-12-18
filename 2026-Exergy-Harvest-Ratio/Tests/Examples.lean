import ExergyHarvestRatio
import Mathlib.Tactic.NormNum

/-! Exact checks for an illustrative two-technology society, with no empirical inputs. -/
open ExergyHarvestRatio
noncomputable section

private def pair : Mix Bool where
  flux := fun _ => 50
  ratio := fun i => if i then 2 else 10
  nonneg := by intro i; norm_num
  positive := by intro i; cases i <;> norm_num
  active := by norm_num

example : pair.effective = 10 / 3 := by
  norm_num [Mix.effective, Mix.cost, Mix.share, Mix.gross, pair]

example : pair.invested = 30 ∧ pair.net = 70 := by
  norm_num [Mix.net, Mix.gross, Mix.invested, pair]

example : pair.prosperity 1 70 = 0 := by
  norm_num [Mix.prosperity, Mix.net, Mix.gross, Mix.invested, pair]

example : pair.labor (fun _ => 1) 1 = 100 := by
  rw [Mix.labor_balance, Mix.common_intensity, pair.reciprocal]
  norm_num [Mix.gross, pair]
