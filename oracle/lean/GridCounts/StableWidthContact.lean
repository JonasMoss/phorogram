module
public import GridCounts.StableWidthEnergy
public import GridCounts.StableWidthCells
public import GridCounts.VisitCurveLine
import Mathlib.Tactic

/-! # Interpolation of coupled empirical contacts

For oracle/notes/ratio-one-general.md §8, zero-price stability.
At any fixed spacing, the empirical bridge error can be made
smaller than half a mesh. Each increment of the error then costs
at most the length of its time interval in the energy sum.
-/

open Set MeasureTheory Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open scoped NNReal
open OracleCount.Penalised

variable {x : ℕ → ℝ} {j m : ℕ} {a b u L R U V : ℝ} {W : ℝ≥0 → ℝ}

private theorem perturb_edge {Y B : ℝ → ℝ}
    (hL : 0 < L) (hu : u ≤ b-a) (hab : a < b)
    (ha : |Y (a/L)-B (a/L)| ≤ (u/L)/2) (hb : |Y (b/L)-B (b/L)| ≤ (u/L)/2) :
    (Y (b/L)-Y (a/L))^2/(b/L-a/L) ≤
      2*((B (b/L)-B (a/L))^2/(b/L-a/L)) + 2*(b/L-a/L) := by
  have hd : 0 < b/L-a/L := sub_pos.mpr ((div_lt_div_iff_of_pos_right hL).mpr hab)
  have he : u/L ≤ b/L-a/L := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hu hL.le
  have h : |Y (b/L)-Y (a/L) - (B (b/L)-B (a/L))| ≤ b/L-a/L := by
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith
  have h' := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  rw [div_le_iff₀ hd,add_mul,mul_assoc 2,div_mul_cancel₀ _ hd.ne']
  nlinarith only [h',sq_nonneg (Y (b/L)-Y (a/L)-2*(B (b/L)-B (a/L)))]

theorem Route.stable_contact_energy (hx : Route (latticeSites 0 u) 0 L x j)
    (hL : 0 < L) (hR : L ≤ R) (hu : 0 < u) (hW : W 0 = 0)
    (hc : pathCost (fee (widthScaled L W) id 0) x 0 j ≤ fee (widthScaled L W) id 0 0 L + 1/4)
    (Y : ℝ → ℝ) (he : ∀ t ∈ Icc (0:ℝ) 1, |Y t - bridgeAt W t| ≤ (u/L)/2) :
    ∑ i ∈ Finset.range j, (Y (x (i+1)/L)-Y (x i/L))^2/(x (i+1)/L-x i/L) ≤
      2*(R^3/12+1/4)+2 := by
  have ha (i) (hi : i ≤ j) := he (x i/L)
    ⟨div_nonneg (hx.site hi).2.1 hL.le,(div_le_one hL).mpr (hx.site hi).2.2⟩
  have h := Finset.sum_le_sum (s := Finset.range j) fun i hi =>
    perturb_edge hL (lattice_sep 0 hu _ (hx.mem i (Finset.mem_range.mp hi).le) _
      (hx.mem _ (Finset.mem_range.mp hi)) (hx.inc i (Finset.mem_range.mp hi)))
      (hx.inc i (Finset.mem_range.mp hi)) (ha i (Finset.mem_range.mp hi).le)
        (ha _ (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_range_sub (fun i => x i/L),hx.left,hx.right,zero_div,div_self hL.ne',
    sub_zero,mul_one] at h
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (hx.stable_bridge_energy hL hR hW hc) (by norm_num)) _)

theorem Route.stable_width_contact {w : Batch} (hx : Route (latticeSites 0 u) 0 L x j)
    (hL : 0 < L) (hR : L ≤ R) (hu : 0 < u) (hW : W 0 = 0)
    (hc : pathCost (fee (widthScaled L W) id 0) x 0 j ≤ fee (widthScaled L W) id 0 0 L + 1/4)
    (Y : ℝ → ℝ) (he : ∀ t ∈ Icc (0:ℝ) 1, |Y t - bridgeAt W t| ≤ (u/L)/2)
    (hy : ∀ t, √(w.1:ℝ)*Y t = before w t - (w.1:ℝ)*t)
    (hb : width (1+m) ≤ b/L)
    (h₀ : BlockVisits w 1 0 m U) (h₁ : BlockVisits w 1 1 m V) :
    ((longBins x j b).card:ℝ) ≤ (1+(2*(R^3/12+1/4)+2))*(U+V)*√((2:ℝ)^m) := by
  obtain ⟨v,hv,hk,_,_⟩ := visit_polyline (x := fun i => x i/L) (fun i => Y (x i/L))
    (j := j) (fun i hi => (div_lt_div_iff_of_pos_right hL).mpr (hx.inc i hi))
  apply hx.stable_width_bound hL hb h₀ h₁ ((hv 0 1).mono le_rfl le_rfl
    (hx.stable_contact_energy hL hR hu hW hc Y he))
  intro i hi
  simp only [VisitContact,hk i hi,hy,sub_self,abs_zero,zero_le_one]

end OracleCount.GridCone
