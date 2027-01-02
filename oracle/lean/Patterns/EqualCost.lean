module
public import Patterns.ContrastTail
import Mathlib.Tactic

/-! # The recursion with equal pieces

See oracle/notes/split-patterns.md, §4.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Equal
open MeasureTheory ProbabilityTheory Filter Set Real HaarRisk
open scoped NNReal Topology

open Template
variable {Q : Pattern} {h : ℝ}

def Uniform (Q : Pattern) := ∀ j, Q.p j = 1 / (Q.k : ℝ)
def B (h : ℝ) := h^3/12
def price (Q : Pattern) (h : ℝ) := B h - Q.k * B (h/Q.k)
def value (Q : Pattern) (h : ℝ) (w : W) := h * best (base Q) (log h) w
def whole (h : ℝ) (w : W) := B h + w 1 ^ 2
def cuts (Q : Pattern) (h : ℝ) (w : W) := ∑ j, value Q (h/Q.k) (child Q j w)
def cost (Q : Pattern) (h : ℝ) := ∫ w, value Q h w ∂pathLaw

theorem kpos (Q : Pattern) : 0 < (Q.k : ℝ) := by exact_mod_cast Q.kpos

theorem leaf_eq (hh : 0 < h) (Q : Pattern) (w : W) :
    h * rel (S := base Q) .leaf (log h) w = whole h w := by
  rw [rel,exp_neg,Real.exp_log hh,two_mul,exp_add,Real.exp_log hh]
  unfold whole B
  field_simp

theorem split_eq (hu : Uniform Q) (hh : 0 < h) (j : Fin Q.k) (v : ℝ → ℝ) :
    h * (Q.p j * v (log h + log (Q.p j))) = (h/Q.k) * v (log (h/Q.k)) := by
  rw [← mul_assoc,← log_mul hh.ne' (Q.pos j).ne',hu j,mul_one_div]

theorem value_eq (hu : Uniform Q) (hh : 0 < h) (w : W) :
    value Q h w = min (whole h w) (cuts Q h w) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · rw [← leaf_eq hh Q]
    exact mul_le_mul_of_nonneg_left (best_le _ _ _) hh.le
  · refine (mul_le_mul_of_nonneg_left (best_cut (S := base Q) () (log h) w) hh.le).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ =>
      split_eq hu hh j (fun x => best (base Q) x (child Q j w))
  · rw [value,← div_le_iff₀' hh]
    apply le_ciInf
    intro t
    rw [div_le_iff₀' hh]
    cases t with
    | leaf => rw [leaf_eq hh]; exact min_le_left _ _
    | node i c =>
      apply min_le_of_right_le
      rw [rel,Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      refine le_trans ?_ (split_eq hu hh j (fun x => rel (c j) x (child Q j w))).ge
      exact mul_le_mul_of_nonneg_left (best_le _ _ _) (div_pos hh (kpos Q)).le

theorem value_le (Q : Pattern) (hh : 0 < h) (w : W) : value Q h w ≤ whole h w := by
  rw [← leaf_eq hh Q]
  exact mul_le_mul_of_nonneg_left (best_le _ _ _) hh.le

private theorem noise_rel (Q : Pattern) (t : PTree (base Q)) (hh : 0 < h) :
    ∀ᵐ w ∂pathLaw, w 1 ^ 2 ≤ h * rel t (log h) w := by
  induction t generalizing h with
  | leaf =>
    exact ae_of_all _ fun w => by rw [leaf_eq hh]; unfold whole B; linarith [pow_pos hh 3]
  | node i c ih =>
    have ht (j : Fin Q.k) :=
      (child_law Q j).quasiMeasurePreserving.ae (ih j (mul_pos hh (Q.pos j)))
    filter_upwards [ae_all_iff.mpr ht,(contrast_stats Q).2.2.2] with w hw hc
    rw [rel,Finset.mul_sum]
    refine (sub_nonneg.mp hc).trans (Finset.sum_le_sum fun j _ => ?_)
    simpa only [base,coord,log_mul hh.ne' (Q.pos j).ne',mul_assoc] using hw j

theorem noise_le (Q : Pattern) (hh : 0 < h) :
    ∀ᵐ w ∂pathLaw, w 1 ^ 2 ≤ value Q h w := by
  filter_upwards [ae_all_iff.mpr (fun t => noise_rel Q t hh)] with w hw
  rw [value,← div_le_iff₀' hh]
  exact le_ciInf fun t => (div_le_iff₀' hh).mpr (hw t)

theorem cuts_le (Q : Pattern) (hh : 0 < h) (w : W) :
    cuts Q h w ≤ whole h w + (contrast Q w - price Q h) := by
  have e := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    value_le Q (div_pos hh (kpos Q)) (child Q j w)
  simp only [whole,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at e
  unfold cuts whole contrast price total coord
  linarith only [e]

theorem cuts_ge (Q : Pattern) (hh : 0 < h) :
    ∀ᵐ w ∂pathLaw, total Q w ≤ cuts Q h w := by
  have ht (j : Fin Q.k) := (child_law Q j).quasiMeasurePreserving.ae
    (noise_le Q (div_pos hh (kpos Q)))
  filter_upwards [ae_all_iff.mpr ht] with w hw
  exact Finset.sum_le_sum fun j _ => hw j

theorem value_int (Q : Pattern) (h : ℝ) : Integrable (value Q h) pathLaw :=
  (best_int (base Q) _).const_mul h

theorem whole_int (h : ℝ) : Integrable (whole h) pathLaw :=
  (integrable_const _).add (sq_int unit_end)

theorem whole_mean (h : ℝ) : (∫ w, whole h w ∂pathLaw) = B h + 1 := by
  unfold whole
  rw [integral_add (integrable_const _) (sq_int unit_end),sq_mean unit_end]
  simp

theorem cuts_int (Q : Pattern) (h : ℝ) : Integrable (cuts Q h) pathLaw :=
  integrable_finsetSum _ fun j _ =>
    (child_law Q j).integrable_comp_of_integrable (value_int Q _)

theorem cuts_mean (Q : Pattern) (h : ℝ) :
    (∫ w, cuts Q h w ∂pathLaw) = Q.k * cost Q (h/Q.k) := by
  unfold cuts
  have hi (j : Fin Q.k) : Integrable (fun w => value Q (h/Q.k) (child Q j w)) pathLaw :=
    (child_law Q j).integrable_comp_of_integrable (value_int Q _)
  rw [integral_finsetSum _ (fun j _ => hi j)]
  have hm : Measurable (value Q (h/Q.k)) :=
    measurable_const.mul (best_measurable _ _)
  simp_rw [integral_child hm]
  simp [cost]

theorem cost_upper (hu : Uniform Q) (hh : 0 < h) :
    cost Q h ≤ B h + 1 - saving Q (price Q h) := by
  rw [← whole_mean,saving,← integral_sub (whole_int _) (saving_int _ _)]
  refine integral_mono (value_int _ _) ((whole_int _).sub (saving_int _ _)) fun w => ?_
  change value Q h w ≤ whole h w - max 0 (price Q h - contrast Q w)
  rw [le_sub_comm]
  refine max_le (sub_nonneg.mpr (value_le Q hh w)) ?_
  have hv := (value_eq hu hh w).le.trans (min_le_right _ _)
  linarith only [hv,cuts_le Q hh w]

theorem cost_lower (hu : Uniform Q) (hh : 0 < h) :
    Q.k - excess Q (B h) ≤ cost Q h := by
  have hi : Integrable (total Q) pathLaw := by
    have e : total Q = fun w => contrast Q w + w 1 ^ 2 := by
      ext w
      simp [contrast]
    rw [e]
    exact ((contrast_stats Q).1.integrable one_le_two).add (sq_int unit_end)
  have he : (∫ w, total Q w ∂pathLaw) = (Q.k:ℝ) := by
    have e := (contrast_stats Q).2.1
    unfold contrast at e
    rw [integral_sub hi (sq_int unit_end),sq_mean unit_end] at e
    linarith
  rw [← he,excess,← integral_sub hi (excess_int _ _)]
  refine integral_mono_ae (hi.sub (excess_int _ _)) (value_int _ _) ?_
  filter_upwards [cuts_ge Q hh] with w hw
  change total Q w - max 0 (contrast Q w - B h) ≤ value Q h w
  rw [value_eq hu hh]
  refine le_min ?_ ((sub_le_self _ (le_max_left _ _)).trans hw)
  rw [sub_le_comm]
  apply le_max_of_le_right
  unfold whole contrast
  linarith

theorem noise_lower (Q : Pattern) (hh : 0 < h) : 1 ≤ cost Q h := by
  rw [← sq_mean unit_end]
  exact integral_mono_ae (sq_int unit_end) (value_int Q h) (noise_le Q hh)

theorem step_lower (hu : Uniform Q) (hh : 0 < h) :
    Q.k * cost Q (h/Q.k) - excess Q (price Q h) ≤ cost Q h := by
  rw [← cuts_mean,excess,← integral_sub (cuts_int _ _) (excess_int _ _)]
  refine integral_mono ((cuts_int _ _).sub (excess_int _ _)) (value_int _ _) fun w => ?_
  change cuts Q h w - max 0 (contrast Q w - price Q h) ≤ value Q h w
  rw [value_eq hu hh]
  refine le_min ?_ (sub_le_self _ (le_max_left _ _))
  rw [sub_le_comm]
  exact le_max_of_le_right (sub_le_iff_le_add'.mpr (cuts_le Q hh w))

theorem step_upper (hu : Uniform Q) (hh : 0 < h) :
    cost Q h ≤ Q.k * cost Q (h/Q.k) := by
  rw [← cuts_mean]
  exact integral_mono (value_int _ _) (cuts_int _ _) fun w =>
    (value_eq hu hh w).le.trans (min_le_right _ _)

#print axioms step_lower
#print axioms cost_lower
#print axioms cost_upper

end OracleCount.Patterns.Equal
