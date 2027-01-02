module

public import BrownianC.OpenLimit
import Threshold.PinClip
import AlmostSure.Shift
import Mathlib.Tactic

/-! # Cutting an interval: free ends give lower bounds

A partition of [0,A+T) is cut at A. A bin across A becomes a last and a first bin, which pay no
noise, and two cubes sum to at most the cube of the sum. So the optimum with free ends is
superadditive, and its mean per unit length is at most the constant for every T. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianC
open AlmostSure SharpRisk PseudoRegular Threshold

variable {A T a b c d : ℝ} {B : Bins}

theorem clip_sum (hB : PartOn c d B) (φ : ℝ × ℝ → ℝ) : ∑ i ∈ clipBins a b B, φ i =
    ∑ e ∈ B, if max a e.1 < min b e.2 then φ (max a e.1, min b e.2) else 0 := by
  rw [clipBins, Finset.sum_image, clipSource, Finset.sum_filter]
  intro e he d hd hed
  obtain ⟨he, h1⟩ := Finset.mem_filter.mp he
  obtain ⟨hd, h2⟩ := Finset.mem_filter.mp hd
  simp only [Prod.mk.injEq] at hed
  rcases hB.sep e he d hd with h | h | h
  · exact h
  · have := (min_le_right b e.2).trans (h.trans (le_max_right a d.1))
    linarith [hed.1]
  · have := (min_le_right b d.2).trans (h.trans (le_max_right a e.1))
    linarith [hed.1]

/-- One bin and its two parts. -/
theorem cut_cost (hA : 0 < A) (hT : 0 < T) (w : ℝ → ℝ) {e : ℝ × ℝ} (h0 : 0 ≤ e.1)
    (h : e.1 < e.2) (h1 : e.2 ≤ A + T) :
    (if max 0 e.1 < min A e.2 then openCost A w (max 0 e.1, min A e.2) else 0) +
      (if max A e.1 < min (A+T) e.2 then
        openCost T (fun t => w (A+t)) (max A e.1 - A, min (A+T) e.2 - A) else 0) ≤
      openCost (A+T) w e := by
  rw [max_eq_right h0, min_eq_right h1]
  rcases le_or_gt e.2 A with h2 | h2
  · rw [min_eq_right h2, max_eq_left (h.le.trans h2), ite_eq_left h, ite_eq_right h2.not_gt, add_zero]
    have h3 : e.2 ≠ A + T := by linarith
    unfold openCost
    simp only [h3, or_false]
    have h4 : 0 ≤ (w e.2 - w e.1)^2 / (e.2 - e.1) := by
      have := sub_pos.2 h; positivity
    gcongr
    split_ifs with h5 h6 h6
    · exact le_rfl
    · exact h4
    · exact (h5 (Or.inl h6)).elim
    · exact le_rfl
  rw [min_eq_left h2.le]
  rcases le_or_gt A e.1 with h3 | h3
  · rw [max_eq_right h3, ite_eq_right h3.not_gt, ite_eq_left h, zero_add]
    have h4 : e.1 ≠ 0 := (hA.trans_le h3).ne'
    have h5 : e.2 - A = T ↔ e.2 = A + T := sub_eq_iff_eq_add'
    have h6 : 0 ≤ (w e.2 - w e.1)^2 / (e.2 - e.1) := by
      have := sub_pos.2 h; positivity
    unfold openCost
    simp only [h4, h5, false_or, sub_sub_sub_cancel_right, add_sub_cancel]
    gcongr
    split_ifs with h7 h8 h8
    · exact le_rfl
    · exact h6
    · exact (h7 (Or.inr h8)).elim
    · exact le_rfl
  · rw [max_eq_left h3.le, ite_eq_left h3, ite_eq_left h2]
    have h4 : 0 ≤ openCost (A+T) w e - (e.2-e.1)^3/12 := by
      have := sub_pos.2 h
      unfold openCost
      split_ifs
      · linarith
      · rw [add_sub_cancel_left]; positivity
    have h5 : 0 ≤ (A - e.1) * (e.2 - A) * (e.2 - e.1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    simp only [openCost, sub_self, true_or, or_true, ite_true, add_zero] at h4 ⊢
    nlinarith

/-- **Superadditivity on one path.** -/
theorem open_cut (hA : 0 < A) (hT : 0 < T) (w : ℝ → ℝ) :
    openOpt A w + openOpt T (fun t => w (A+t)) ≤ openOpt (A+T) w := by
  have := pathPart_nonempty (show 0 ≤ A+T by positivity)
  refine le_ciInf fun ⟨B, hB⟩ => ?_
  have h1 : PartOn 0 A (clipBins 0 A B) := clip_part hB le_rfl (by linarith)
  have h2 : PartOn A (A+T) (clipBins A (A+T) B) := clip_part hB hA.le le_rfl
  have hm : StrictMonoOn (fun x : ℝ => x - A) univ := fun x _ y _ h => sub_lt_sub_right h A
  have h3 := h2.move (by linarith) hm (mem_univ _) (mem_univ _) fun _ _ => mem_univ _
  simp only [sub_self, add_sub_cancel_left] at h3
  refine (add_le_add (openOpt_le w h1) (openOpt_le _ h3)).trans ?_
  rw [move, Finset.sum_image (move_inj (hm.mono (subset_univ _))), clip_sum hB, clip_sum hB,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e he =>
    cut_cost hA hT w (hB.proper e he).1 (hB.proper e he).2.1 (hB.proper e he).2.2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

theorem open_mean_mul (h : IsBrownianReal W P) (hT : 0 < T) (n : ℕ) :
    (n+1) * ∫ ω, openOpt T (path W ω) ∂P ≤ ∫ ω, openOpt ((n+1)*T) (path W ω) ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hA : 0 < (n+1)*T := by positivity
    obtain ⟨i1, m1⟩ := open_mean_shift h hA.le hT
    have i2 := openOpt_integrable h hA
    have h1 := integral_mono (i2.add i1) (openOpt_integrable h (add_pos hA hT))
      fun ω => open_cut hA hT (path W ω)
    simp only [Pi.add_apply] at h1
    rw [integral_add i2 i1, m1] at h1
    have h2 : ((n+1:ℕ)+1 : ℝ)*T = (n+1)*T + T := by push_cast; ring
    rw [h2]
    push_cast
    linarith

/-- Every finite interval gives a lower bound for the constant, if the ends are free. -/
theorem open_le_sharpC (h : IsBrownianReal W P) (hT : 0 < T) :
    ∫ ω, openOpt T (path W ω) ∂P ≤ sharpC * T := by
  have h1 : Tendsto (fun n : ℕ => ((n:ℝ)+1)*T) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const hT
  rw [← div_le_iff₀ hT]
  refine ge_of_tendsto' ((open_tendsto h).comp h1) fun n => ?_
  have hn : (0:ℝ) < n + 1 := by positivity
  simp only [Function.comp_apply]
  rw [div_le_div_iff₀ hT (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (open_mean_mul h hT n) hT.le]

end OracleCount.BrownianC
