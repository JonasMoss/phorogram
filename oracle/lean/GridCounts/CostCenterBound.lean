module
public import GridCounts.CostCenter
public import GridCounts.CostTarget
import Mathlib.Tactic

/-! # Centred loss of an optimal chain on a window

For oracle/notes/ratio-one-general.md, §5, step 1, (5.1). On the
centred path one bin has height zero. Comparison to this bin bounds
the loss by a cubic in the window length plus the possible subsidy.
-/

open Set Real MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {M g : ℝ → ℝ} {A B D p : ℝ} {x : ℕ → ℝ} {n : ℕ}

theorem histogram_path_price (M g : ℝ → ℝ) (p : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    pathCost (histogramFee M g p) x 0 n = pathCost (histogramFee M g 0) x 0 n + n*p := by
  simp only [pathCost,histogramFee,add_zero,Finset.sum_add_distrib,Finset.sum_const,
    Nat.card_Ico,tsub_zero,nsmul_eq_mul]

private theorem center_single_bin (M : ℝ → ℝ) (hg : BoundedSlope A B D g) (hab : A < B) :
    histogramFee (costCenter M A B) (targetCenter g A) p A B ≤ D^2*(B-A)^3 + p := by
  have hw := sub_pos.mpr hab
  have hz : costCenter M A B B = costCenter M A B A := by
    simp [costCenter,chordSlope,div_mul_cancel₀ _ hw.ne']
  have h' : BoundedSlope A B D (g-0) := by simpa using hg
  have hs (t : ℝ) (ht : t ∈ uIoc A B) : ‖(0-targetCenter g A t)^2‖ ≤ (D*(B-A))^2 := by
    rw [uIoc_of_le hab.le] at ht
    have ht' : |targetCenter g A t| ≤ D*(B-A) := by
      simpa [targetCenter] using target_shift h' (Ioc_subset_Icc_self ht)
    rw [Real.norm_eq_abs,abs_pow,zero_sub,abs_neg]
    exact pow_le_pow_left₀ (abs_nonneg _) ht' 2
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hs
  rw [Real.norm_eq_abs,abs_of_pos hw] at h
  rw [histogramFee,hz,sub_self,zero_div]
  exact add_le_add_left ((le_abs_self _).trans (h.trans_eq (by ring))) _

theorem BestPath.cost_center_bound (hx : BestPath S (histogramFee M g p) x n)
    (hg : BoundedSlope A B D g) (ha : x 0 = A) (hb : x n = B) :
    pathCost (histogramFee (costCenter M A B) (targetCenter g A) 0) x 0 n ≤
      D^2*(B-A)^3 + n*max (-p) 0 := by
  by_cases hn : n = 0
  · subst n
    rw [← ha,← hb]
    simp [pathCost]
  have hn' := Nat.pos_of_ne_zero hn
  have hab : A < B := by rw [← ha,← hb]; exact hx.mono hn' le_rfl
  let y := fun i : ℕ => if i = 0 then A else B
  have hy (i : ℕ) (_ : i ≤ 1) : y i ∈ S := by
    unfold y
    split
    · rw [← ha]
      exact hx.mem 0 (Nat.zero_le _)
    · rw [← hb]
      exact hx.mem n le_rfl
  have hi (i : ℕ) (h : i < 1) : y i < y (i+1) := by
    have : i = 0 := by omega
    subst i
    exact hab
  have h := (hx.cost_center hg.cont ha hb).best y 1 ha.symm hb.symm hy hi
  rw [histogram_path_price, pathCost_single] at h
  have hp := h.trans (center_single_bin M hg hab)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hs := mul_le_mul_of_nonneg_left (le_max_left (-p) 0) (sub_nonneg.mpr hn1)
  linarith only [hp,hs,le_max_right (-p) 0]

end OracleCount.GridCone
