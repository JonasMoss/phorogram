module
public import HaarRisk.ShiftHaar
public import HaarRisk.MenuFloor
public import HaarRisk.Adaptive
public import Information.Positive
import Mathlib.Tactic

/-! The theorem on one global shift in final form, with the constants written out, and
the density 1/2 + x as an example. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open Information GeneralPilot

/-- K·E|Z|^(4/3)·∫|f f'|^(2/3) with K = 3/(2·6^(1/3)) and Z standard normal. -/
def shiftConst (f : ℝ → ℝ) : ℝ :=
  3/(2*(6:ℝ)^(1/3:ℝ)) * (∫ z, |z|^(4/3:ℝ) ∂gaussianReal 0 1) *
    ∫ x in (0:ℝ)..1, |f x * deriv f x|^(2/3:ℝ)

theorem shiftConst_eq {f : ℝ → ℝ} (hf : H1Density f) : haarK * J f = shiftConst f := by
  have h : J f = ∫ x in (0:ℝ)..1, |f x * deriv f x|^(2/3:ℝ) := by
    unfold J
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    simp only [abs_mul, abs_of_nonneg (hf.nonneg x hx)]
  rw [shiftConst, ← h]
  rfl

/-- **One global shift of the dyadic grid.** Let f be a density in H¹[0,1] and let X be a sample
of size n from f. Choose the origin θ of the grid with full knowledge of X and f. Then choose
(1) any histogram with cells of the grid cut at 0 and 1 as bins, or
(2) any histogram with cells wrapped around the circle as bins, or
(3) any finite set of empirical Haar coefficients on the cut grid.
In each case n^(2/3) times the expected squared error of the best choice has lower limit at
least K·E|Z|^(4/3)·∫|f f'|^(2/3). -/
theorem translated_haar {f : ℝ → ℝ} (hf : H1Density f) :
    ENNReal.ofReal (shiftConst f) ≤ liminf (fun n : ℕ =>
      ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * ∫⁻ X, bestCutHist f X ∂sampleLaw f n) atTop ∧
    ENNReal.ofReal (shiftConst f) ≤ liminf (fun n : ℕ =>
      ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * ∫⁻ X, bestWrapHist f X ∂sampleLaw f n) atTop ∧
    ENNReal.ofReal (shiftConst f) ≤ liminf (fun n : ℕ =>
      ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * ∫⁻ X, bestHaarFit f X ∂sampleLaw f n) atTop := by
  rw [← shiftConst_eq hf]
  exact ⟨cut_floor hf, wrap_floor hf, haarFit_floor hf⟩

/-! ### The density 1/2 + x -/

theorem line_h1 : H1Density fun x => 1/2 + x := by
  have hd : deriv (fun x : ℝ => 1/2 + x) = fun _ => 1 := by
    ext x; simp
  refine ⟨?_, ?_, fun x hx => by linarith [hx.1], ?_⟩
  · have : LipschitzWith 1 fun x : ℝ => 1/2 + x := LipschitzWith.of_dist_le_mul fun x y => by
      simp [Real.dist_eq]
    exact (this.lipschitzOnWith (s := uIcc (0:ℝ) 1)).absolutelyContinuousOnInterval
  · rw [hd]; simp
  · rw [intervalIntegral.integral_add (by simp) (by simp), integral_id]; norm_num

/-- For 1/2 + x the bound is positive, so the theorem is not empty. -/
theorem line_pos : 0 < shiftConst fun x => 1/2 + x := by
  rw [← shiftConst_eq line_h1]
  exact mul_pos (lt_trans (by norm_num) haarK_lower) (J_pos line_h1 ⟨0, by simp, by norm_num⟩)

example : 0 < ENNReal.ofReal (shiftConst fun x => 1/2 + x) ∧
    ENNReal.ofReal (shiftConst fun x => 1/2 + x) ≤ liminf (fun n : ℕ =>
      ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
        ∫⁻ X, bestCutHist (fun x => 1/2 + x) X ∂sampleLaw (fun x => 1/2 + x) n) atTop :=
  ⟨ENNReal.ofReal_pos.mpr line_pos, (translated_haar line_h1).1⟩

/-- The infima are finite: every origin allows the histogram with one bin. -/
theorem bestCutHist_lt_top (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) : bestCutHist f X < ⊤ := by
  have h : IsPart (cutBin 0) {none} := ⟨by simp, by simp [cutBin]⟩
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := sqDist (hist X (cutBin 0) {none}) f))
  exact iInf_le_of_le 0 (iInf_le_of_le {none} (iInf_le _ h))

/-- Three bins on the grid with origin 1/3: [0,1/3), [1/3,5/6) and [5/6,1), where the middle
one is a full cell of width 1/2 and the others are cut. -/
example : IsPart (cutBin (1/3)) {some (0,-1), some (1,0), some (1,1)} := by
  have e1 : cutBin (1/3) (some (0,-1)) = Ico 0 (1/3) := by
    rw [cutBin, gridCell, Ico_inter_Ico]; norm_num
  have e2 : cutBin (1/3) (some (1,0)) = Ico (1/3) (5/6) := by
    rw [cutBin, gridCell, Ico_inter_Ico]; norm_num
  have e3 : cutBin (1/3) (some (1,1)) = Ico (5/6) 1 := by
    rw [cutBin, gridCell, Ico_inter_Ico]; norm_num
  have d {a b c d : ℝ} (h : b ≤ c) : Disjoint (Ico a b) (Ico c d) :=
    Set.disjoint_left.mpr fun x h1 h2 => absurd h1.2 (not_lt.mpr (h.trans h2.1))
  refine ⟨?_, fun x hx => ?_⟩
  · intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      simp only [Function.onFun, e1, e2, e3, ne_eq, not_true_eq_false] at hab ⊢
    · exact d le_rfl
    · exact d (by norm_num)
    · exact (d le_rfl).symm
    · exact d le_rfl
    · exact (d (by norm_num)).symm
    · exact (d le_rfl).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left, e1, e2, e3, mem_union, mem_Ico]
    rcases lt_or_ge x (1/3) with h | h
    · exact .inl ⟨hx.1,h⟩
    rcases lt_or_ge x (5/6) with h' | h'
    · exact .inr (.inl ⟨h,h'⟩)
    · exact .inr (.inr ⟨h',hx.2⟩)

open scoped Classical in
/-- A menu for `menu_floor`: the n dyadic trees of depth below n. -/
example : ENNReal.ofReal (haarK * J fun x => 1/2 + x) ≤ liminf (fun n : ℕ =>
    ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
      ∫⁻ X, min (bestPruned (fun x => 1/2 + x) ((Finset.range n).image fun d => bisect d 0 1) X)
        (bestKept (fun x => 1/2 + x) ((Finset.range n).image fun d => bisect d 0 1) X)
        ∂sampleLaw (fun x => 1/2 + x) n) atTop := by
  refine menu_floor line_h1 (η := 1/2) (by norm_num) le_rfl _ ?_ ?_
  · intro n T hT
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hT
    exact bisect_valid zero_lt_one le_rfl d
  · have hl : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
    refine squeeze_zero (fun n => div_nonneg (Real.log_natCast_nonneg _) (by positivity))
      (fun n => ?_) hl
    have hc : ((Finset.range n).image fun d => bisect d 0 1).card ≤ n := by
      simpa using Finset.card_image_le (s := Finset.range n) (f := fun d => bisect d 0 1)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hp : 0 < ((Finset.range n).image fun d => bisect d 0 1).card :=
      Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)⟩
    gcongr

end OracleCount.HaarRisk
