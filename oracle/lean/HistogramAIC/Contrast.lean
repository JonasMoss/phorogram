module
public import HistogramAIC.Selection
import BorelCounts.Marked
import Mathlib.Tactic

/-! Translate to ordinary integrated squared error and compete with every real split. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Linear
open Penalised Penalised.Local Information GeneralPilot
variable {n : ℕ}

def ise (X : Fin n → ℝ) (u : ℝ) :=
  binLoss 0 u (leftCDF X u) + binLoss u 1 (1-leftCDF X u)

def train (X : Fin n → ℝ) (u : ℝ) :=
  -(leftCDF X u ^ 2 / u + (1-leftCDF X u)^2/(1-u))

theorem ise_one : binLoss 0 1 1 = 1/12 := by
  rw [binLoss_eq zero_lt_one]
  norm_num [cdf]

theorem ise_eq (X : Fin n → ℝ) (t : Cut) : ise X (x t) = 1/48 + risk X t := by
  have ht : 0 < x t := by linarith [(limits t).1]
  have hu : x t < 1 := by linarith [(limits t).2]
  have hv := sub_pos.mpr hu
  rw [ise,binLoss_eq ht,binLoss_eq hu,sub_zero]
  unfold risk height drift err F cdf
  field_simp
  ring

theorem optimism_contrast (T : Fit n) (hn : 0 < n) :
    optimism T = ∫ X, (ise X (x (T.val X)) - 13/12) - train X (x (T.val X)) ∂samples n := by
  rw [optimism_eq T hn]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  dsimp only [excess,improvement,train]
  rw [ise_eq,score_eq]
  ring

theorem mise (T : ∀ n, Fit n) :
    Tendsto (fun n => widthScale n ^ 2 *
      ((∫ X, ise X (x ((T n).val X)) ∂samples n) - 1/48)) atTop (𝓝 (constant/3)) := by
  apply (linear_cic T).1.congr'
  filter_upwards with n
  simp_rw [ise_eq]
  change _ = widthScale n ^ 2 * ((∫ X, 1/48 + excess (T n) X ∂samples n) - 1/48)
  rw [integral_add (integrable_const _) (excess_int (T n)),integral_const,probReal_univ,
    one_smul,add_sub_cancel_left]
  rfl

private theorem train_left (X : Fin n → ℝ) {u : ℝ} (hu : u ∈ Icc (1/10:ℝ) (9/10)) :
    ContinuousWithinAt (train X) (Iic u) u := by
  have h1 : u ≠ 0 := by linarith [hu.1]
  have h2 : 1-u ≠ 0 := by linarith [hu.2]
  have h : ContinuousWithinAt (leftCDF X) (Iic u) u :=
    (continuousWithinAt_const (b := leftCDF X u)).congr_of_eventuallyEq (leftCDF_before X u) rfl
  exact ((h.pow 2 |>.div continuousWithinAt_id h1).add
    (((continuousWithinAt_const.sub h).pow 2).div
      (continuousWithinAt_const.sub continuousWithinAt_id) h2)).neg

/-- No loss from using the countable class, even for samples with ties. -/
theorem compete (T : Fit n) (X : Fin n → ℝ) {u : ℝ} (hu : u ∈ Icc (1/10:ℝ) (9/10)) :
    widthScale n ^ 2 * (train X (x (T.val X)) - train X u) ≤ tol n := by
  have h (t : Cut) :
      widthScale n ^ 2 * (train X (x (T.val X)) - train X (x t)) ≤ tol n := by
    have hb := (profit_le 0 X t).trans (T.property.2 X)
    rw [profit,profit,score_eq,score_eq] at hb
    unfold train
    linarith
  rcases hu.1.eq_or_lt with he|hl
  · let j : Cut := ⟨1/10, by constructor <;> norm_num⟩
    rw [← he,← show x j = 1/10 by norm_num [x,j]]
    exact h j
  by_contra! hf
  have hc : ContinuousWithinAt
      (fun v => widthScale n ^ 2 * (train X (x (T.val X)) - train X v)) (Iic u) u :=
    continuousWithinAt_const.mul (continuousWithinAt_const.sub (train_left X hu))
  obtain ⟨l,hlu,hs⟩ := (nhdsLE_basis_of_exists_lt ⟨_,hl⟩).mem_iff.mp
    (hc (Ioi_mem_nhds hf))
  obtain ⟨r,hrl,hru⟩ := exists_rat_btwn (max_lt hl hlu)
  have hr : (r:ℝ) ∈ Ioc l u := ⟨(max_lt_iff.mp hrl).2,hru.le⟩
  let j : Cut := ⟨r, Rat.cast_le (K := ℝ) |>.mp (by simpa using (max_lt_iff.mp hrl).1.le),
    Rat.cast_le (K := ℝ) |>.mp (by simpa using hru.le.trans hu.2)⟩
  exact (not_lt_of_ge (h j)) (hs hr)

end OracleCount.HistogramAIC.Linear
