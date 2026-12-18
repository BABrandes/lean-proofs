import ExergyHarvestRatio.Sensitivity

/-! S3.7.7–8. Here B is the normalized labor budget L/ℓ. -/
namespace ExergyHarvestRatio

/-- S202. Divide the harvested flux by the population. -/
theorem per_member_flux (L ℓ N C W : ℝ) :
    (L / ℓ / (1 - C + W)) / N = (L / N) / ℓ / (1 - C + W) := by
  ring

/-- S204. The per-member threshold decides positivity of total prosperity. -/
theorem per_member_threshold {κ B b N C W : ℝ} (hk : 0 < κ) (hn : 0 < N)
    (hb : b / N < B / N) (hc : C < 1) (hw : 0 < W) :
    0 < atLabor κ B b C W ↔ (b / N) / (B / N - b / N) < (1 - C) / W := by
  rw [← labor_threshold hk hb hc hw, ← per_member, div_pos_iff_of_pos_right hn]

/-- S210. Unit intensities give Λ = C along the path, even when costs vary. -/
theorem unit_flux_deriv {B : ℝ → ℝ} (C : ℝ → ℝ) {t dB : ℝ}
    (budget : HasDerivAt B dB t) :
    HasDerivAt (fun x => B x / (1 - C x + C x)) dB t := by
  simpa only [sub_add_cancel, div_one] using budget

end ExergyHarvestRatio
