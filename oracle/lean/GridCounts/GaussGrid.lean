module
public import GridCounts.GaussLaw
import Mathlib.Tactic

/-! # The finite grid of one window

For oracle/notes/ratio-one-general.md §5, (5.2). A physical cell has
length 1/G. In natural units its length is 1/Λ with Λ = G/T.
The endpoints need not be symmetric around x.
-/

open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {l r T Λ x R : ℝ}

/-- All knots of a window of radius at most R in natural units. -/
structure WindowGrid (T Λ x R : ℝ) (t : Fin (k+1) → Icc l r) : Prop where
  time : 0 < T
  mesh : 0 < Λ
  left : 0 ≤ l
  right : r ≤ 1
  lower : x - R/T ≤ l
  upper : r ≤ x + R/T
  start : (t 0).val = l
  stop : (t (Fin.last k)).val = r
  step : ∀ i : Fin k, T * ((t i.succ).val - (t i.castSucc).val) = 1/Λ

variable {t : Fin (k+1) → Icc l r}

theorem WindowGrid.increasing (h : WindowGrid T Λ x R t) : StrictMono t := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  have hp := (h.step i).symm ▸ one_div_pos.mpr h.mesh
  change (t i.castSucc).val < (t i.succ).val
  exact sub_pos.mp (pos_of_mul_pos_right hp h.time.le)

theorem WindowGrid.size (h : WindowGrid T Λ x R t) : (k:ℝ) ≤ 2*R*Λ := by
  have hw : T*(r-l) ≤ 2*R := by
    have hsub : r-l ≤ 2*R/T := by
      rw [mul_div_assoc]
      linarith only [h.lower,h.upper]
    exact (le_div_iff₀' h.time).mp hsub
  rw [← div_le_iff₀ h.mesh]
  refine le_trans (le_of_eq ?_) hw
  have hs := (Fin.sum_univ_succ (fun i => (t i).val)).symm.trans
    (Fin.sum_univ_castSucc (fun i => (t i).val))
  have hd : ∑ i : Fin k, ((t i.succ).val - (t i.castSucc).val) = r-l := by
    rw [Finset.sum_sub_distrib]
    linarith only [h.start,h.stop,hs]
  rw [← hd,Finset.mul_sum]
  simp only [h.step,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end OracleCount.GridCone
