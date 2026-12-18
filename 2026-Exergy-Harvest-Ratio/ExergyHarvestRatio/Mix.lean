import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Gross fluxes are primitive. Shares and the harmonic mean are derived. -/
noncomputable section
namespace ExergyHarvestRatio

/-- S3.1.1–2. Conversion losses are upstream of delivered energy. -/
theorem split_flux {input T loss p h : ℝ} (balance : input = T * (loss + p + h)) :
    input - T * loss = T * p + T * h := by rw [balance]; ring

/-- S3.1.3. Unused technologies may have zero output. -/
structure Mix (ι : Type*) [Fintype ι] where
  flux : ι → ℝ
  ratio : ι → ℝ
  nonneg : ∀ i, 0 ≤ flux i
  positive : ∀ i, 0 < ratio i
  active : 0 < ∑ i, flux i

namespace Mix
variable {ι : Type*} [Fintype ι] (m : Mix ι)

def gross := ∑ i, m.flux i
def share (i : ι) := m.flux i / m.gross
def invested := ∑ i, m.flux i / m.ratio i
def net := m.gross - m.invested
def cost := ∑ i, m.share i / m.ratio i
def effective := 1 / m.cost
def prosperity (κ b : ℝ) := κ * (m.net - b)

theorem gross_pos : 0 < m.gross := m.active

theorem share_nonneg (i : ι) : 0 ≤ m.share i := div_nonneg (m.nonneg i) m.gross_pos.le

theorem shares_sum : ∑ i, m.share i = 1 := by
  unfold share
  rw [← Finset.sum_div]
  exact div_self m.gross_pos.ne'

theorem used : ∃ i, 0 < m.share i := by
  by_contra! h
  have H := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
  rw [m.shares_sum] at H
  exact not_le_of_gt one_pos H

theorem cost_pos : 0 < m.cost := by
  obtain ⟨i, hi⟩ := m.used
  exact Finset.sum_pos' (fun j _ => div_nonneg (m.share_nonneg j) (m.positive j).le)
    ⟨i, Finset.mem_univ _, div_pos hi (m.positive i)⟩

theorem effective_pos : 0 < m.effective := one_div_pos.mpr m.cost_pos

theorem reciprocal : 1 / m.effective = m.cost := one_div_one_div _

theorem harvest_share : m.invested / m.gross = 1 / m.effective := by
  rw [m.reciprocal]
  unfold invested cost share
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => div_right_comm _ _ _

theorem net_eq : m.net = m.gross * (1 - m.cost) := by
  have h := m.harvest_share
  rw [m.reciprocal, div_eq_iff m.gross_pos.ne'] at h
  unfold net
  rw [h]; ring

/-- S3.2.1, equation (11). -/
theorem prosperity_law (κ b : ℝ) :
    m.prosperity κ b = κ * (m.gross * (1 - 1 / m.effective) - b) := by
  rw [prosperity, m.net_eq, m.reciprocal]

/-- Connect the entropy split to the prosperity law with explicit harvest inputs. -/
theorem stationary_law {input T loss p h : ℝ} (κ b : ℝ) (investment : ι → ℝ)
    (balance : input = T * (loss + p + h)) (delivery : m.gross = input - T * loss)
    (harvest : T * h = ∑ i, investment i)
    (technology : ∀ i, m.flux i = m.ratio i * investment i) :
    κ * (T * p - b) = κ * (m.gross * (1 - 1 / m.effective) - b) := by
  have inv : m.invested = T * h := by
    rw [invested, harvest]
    apply Finset.sum_congr rfl
    intro i _
    rw [technology, mul_div_cancel_left₀ _ (m.positive i).ne']
  have netFlux : m.net = T * p := by
    rw [net, inv, delivery, split_flux balance, add_sub_cancel_right]
  rw [← m.prosperity_law, prosperity, netFlux]

theorem net_sum : m.net = ∑ i, m.flux i * (1 - 1 / m.ratio i) := by
  unfold net gross invested
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- S3.2.4. The cap only applies to a technology in use. -/
theorem cap (i : ι) (hi : 0 < m.share i) :
    m.effective ≤ m.ratio i / m.share i := by
  have h : m.share i / m.ratio i ≤ m.cost :=
    Finset.single_le_sum (f := fun j => m.share j / m.ratio j)
      (fun j _ => div_nonneg (m.share_nonneg j) (m.positive j).le) (Finset.mem_univ i)
  rw [effective, div_le_div_iff₀ m.cost_pos hi, one_mul, mul_comm]
  exact (div_le_iff₀ (m.positive i)).mp h

/-- S3.4.4. An upper bound attained by a pure best technology. -/
theorem best_ratio {r : ℝ} (hr : ∀ i, m.ratio i ≤ r) : m.effective ≤ r := by
  obtain ⟨i, _⟩ := m.used
  have hp := (m.positive i).trans_le (hr i)
  have h : ∑ j, m.share j / r ≤ m.cost :=
    Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_left (m.share_nonneg j) (m.positive j) (hr j)
  rw [← Finset.sum_div, m.shares_sum, div_le_iff₀ hp, mul_comm] at h
  exact (div_le_iff₀ m.cost_pos).mpr h

end Mix

def threshold (J b : ℝ) := 1 / (1 - b / J)

/-- S3.2.3. Strict prosperity excludes the subsistence boundary. -/
theorem above_threshold {κ J b r : ℝ} (hk : 0 < κ) (hJ : 0 < J) (hb : b < J)
    (hr : 0 < r) :
    0 < κ * (J * (1 - 1 / r) - b) ↔ threshold J b < r := by
  have h : 0 < 1 - b / J := sub_pos.mpr ((div_lt_one hJ).mpr hb)
  rw [threshold, div_lt_iff₀ h, mul_pos_iff_of_pos_left hk, sub_pos,
    ← div_lt_iff₀' hJ, lt_sub_comm, div_lt_iff₀ hr, mul_comm r]

end ExergyHarvestRatio
