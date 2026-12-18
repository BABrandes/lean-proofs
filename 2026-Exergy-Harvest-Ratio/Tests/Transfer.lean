import ExergyHarvestRatio.Comparisons
import Mathlib.Tactic.NormNum

/-! Section 7, lines 320–326. An illustrative transfer of half the gross share.
Keep efficiency at 1/2. Start with only the outgoing technology in use. -/
open ExergyHarvestRatio
noncomputable section

private def outgoing : Collector where
  efficiency := 1 / 2
  density := 4
  lifetime := 5
  massPerArea := 1
  unitCost := 1
  efficient := by norm_num
  bounded := by norm_num
  source := by norm_num
  duration := by norm_num
  mass := by norm_num
  cost := by norm_num

private def incoming : Collector where
  efficiency := 1 / 2
  density := 2
  lifetime := 4
  massPerArea := 2
  unitCost := 1
  efficient := by norm_num
  bounded := by norm_num
  source := by norm_num
  duration := by norm_num
  mass := by norm_num
  cost := by norm_num

-- Apply the general theorem, including its viability and positivity checks.
example :
    let C := 1 / outgoing.ratio
    let C' := C + (1 / 2) / incoming.ratio - (1 / 2) / outgoing.ratio
    let W' := fun w : ℝ => C + w * ((1 / 2) / incoming.ratio) - 1 * ((1 / 2) / outgoing.ratio)
    1 * (100 * (1 - C') - 0) < 1 * (100 * (1 - C) - 0) ∧
    atLabor 1 100 0 C' (W' 2) < atLabor 1 100 0 C C := by
  have h := Collector.transfer_loss incoming outgoing
    (by norm_num [incoming, outgoing]) (by norm_num [Collector.areaCost, incoming, outgoing])
    (by norm_num [incoming, outgoing]) (by norm_num [incoming, outgoing])
    (κ := 1) (J := 100) (B := 100) (C := 1 / outgoing.ratio) (W := 1 / outgoing.ratio)
    (d := 1 / 2) (u := 2) (v := 1) 0 (by norm_num) (by norm_num) (by norm_num)
    (one_div_pos.mpr outgoing.ratio_pos) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Collector.ratio, Collector.areaCost, incoming, outgoing])
  exact ⟨h.2.2.1, h.2.2.2.1.trans h.2.2.2.2⟩

-- Independently recompute from final shares. Doubling relative labor intensity
-- affects only the fixed-labor comparison. Here κ = 1 and subsistence is zero.
example :
    let C := 1 / outgoing.ratio
    let C' := (1 / 2) / outgoing.ratio + (1 / 2) / incoming.ratio
    let W' := (1 / 2) / outgoing.ratio + 2 * ((1 / 2) / incoming.ratio)
    outgoing.ratio = 10 ∧ incoming.ratio = 2 ∧
    100 * (1 - C) = 90 ∧ 100 * (1 - C') = 70 ∧
    atLabor 1 100 0 C C = 90 ∧ atLabor 1 100 0 C' C' = 70 ∧
    atLabor 1 100 0 C' W' = 56 := by
  norm_num [atLabor, Collector.ratio, Collector.areaCost, incoming, outgoing]
