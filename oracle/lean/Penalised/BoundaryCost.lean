module
public import Penalised.Comparison
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! Boundary repairs of empirical least squares fits. Centering both fits
at the same height cancels the linear terms by mass conservation. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {n : ℕ} {X : Fin n → ℝ} {C D : Bins} {w z v L : ℝ}

theorem boundary_dist_int (hc : FreePartition C) (hd : FreePartition D) (X : Fin n → ℝ) :
    IntervalIntegrable (fun t => (histogram X C t - histogram X D t)^2) volume 0 1 := by
  have hm {B : Bins} (h : FreePartition B) :
      MemLp (histogram X B) 2 (volume.restrict (Ioc (0:ℝ) 1)) :=
    (memLp_two_iff_integrable_sq (h.histogram_integrable X).1.aestronglyMeasurable).mpr
      (h.integrate X (fun c _ => c^2) (fun _ => continuous_const)).1.1
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ((hm hc).sub (hm hd)).integrable_sq

theorem refinement_distance (hr : Refines C D) (hc : FreePartition C) (hd : FreePartition D)
    (X : Fin n → ℝ) :
    (∫ t in (0:ℝ)..1, (histogram X C t - histogram X D t)^2) = energy X C - energy X D := by
  have hi := boundary_dist_int hc hd X
  unfold energy
  rw [← sum_integral_eq hd hi, ← hr.sum_children hd hc
    (fun e => (e.2-e.1)*sampleHeight X e.1 e.2^2), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨hl,hb',hu⟩ := hd.proper b hb
  have hi' := hi.mono_set (show uIcc b.1 b.2 ⊆ uIcc (0:ℝ) 1 by
    rw [uIcc_of_le hb'.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hl hu)
  rw [← hr.sum_integral hd hc hb hi', ← child_gain hr hd hc hb X]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨hem,h₁,h₂⟩ := Finset.mem_filter.mp he
  have het := (hc.proper e hem).2.1.le
  rw [intervalIntegral.integral_of_le het, ← integral_Ico_eq_integral_Ioc]
  calc
    _ = ∫ _t in Ico e.1 e.2, (sampleHeight X e.1 e.2 - sampleHeight X b.1 b.2)^2 := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro t ht
      simp only [hc.histogram_eq X hem ht, hd.histogram_eq X hb (Ico_subset_Ico h₁ h₂ ht)]
    _ = _ := by
      rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le het,
        intervalIntegral.integral_const,smul_eq_mul]

private theorem centered (h : FreePartition C) (X : Fin n → ℝ) (v : ℝ) :
    (∫ t in (0:ℝ)..1, (histogram X C t - v)^2) =
      energy X C - 2*v*sampleMass X 0 1 + v^2 := by
  have hu := (unit_partition (G := 1) (by decide)).free
  have hm := (refines_unit h).sum_sampleMass hu h (b := (0,1)) (by simp) X
  have hw := (refines_unit h).sum_width hu h (b := (0,1)) (by simp)
  simp only [children_unit h,sub_zero] at hw hm
  rw [(h.integrate X (fun c _ => (c-v)^2) (fun _ => continuous_const)).2]
  calc
    _ = ∑ e ∈ C, ((e.2-e.1)*sampleHeight X e.1 e.2^2 - 2*v*sampleMass X e.1 e.2 +
        v^2*(e.2-e.1)) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [intervalIntegral.integral_const,smul_eq_mul,← height_mass X (h.proper _ he).2.1]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum,hm,hw,mul_one]
      rfl

private theorem localized_integral {g : ℝ → ℝ} {M : ℝ} (hw : 0 < w)
    (hi : IntervalIntegrable g volume 0 1) (hm : 0 ≤ M)
    (hg : ∀ t ∈ Ico (0:ℝ) 1, g t = 0 ∨ t ∈ Ico (z-3*w) (z+3*w) ∧ g t ≤ M) :
    (∫ t in (0:ℝ)..1, g t) ≤ 6*w*M := by
  let u := (Ico (z-3*w) (z+3*w)).indicator (fun _ => M)
  have hu : Integrable u volume := (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const (by simp))
  have hn (t : ℝ) : 0 ≤ u t := indicator_nonneg (fun _ _ => hm) _
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Ico_eq_integral_Ioc]
  have hi' : IntegrableOn g (Ico (0:ℝ) 1) volume := by
    rw [integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    exact hi.1
  refine (integral_mono_ae hi' hu.restrict ?_).trans
    ((setIntegral_le_integral hu (Filter.Eventually.of_forall hn)).trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rcases hg t ht with h|⟨h,h'⟩
    · exact h.trans_le (hn t)
    · exact h'.trans_eq (indicator_of_mem h (fun _ => M)).symm
  · unfold u
    rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico,
      max_eq_left (by linarith), smul_eq_mul]
    ring

theorem boundary_cost (hc : Valid w C) (hd : Valid w D) (hw : 0 < w)
    (hC : ∀ e ∈ C, e ∉ D → z-3*w ≤ e.1 ∧ e.2 ≤ z+3*w)
    (hD : ∀ e ∈ D, e ∉ C → z-3*w ≤ e.1 ∧ e.2 ≤ z+3*w)
    (hlocal : ∀ l r, 0 ≤ l → r ≤ 1 → z-3*w ≤ l → r ≤ z+3*w → w ≤ r-l →
      |sampleHeight X l r - v| ≤ L) :
    energy X C - energy X D ≤ 6*w*L^2 ∧
      (∫ t in (0:ℝ)..1, (histogram X C t - histogram X D t)^2) ≤ 24*w*L^2 := by
  have hpoint (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      histogram X C t = histogram X D t ∨ t ∈ Ico (z-3*w) (z+3*w) ∧
        (histogram X C t-v)^2 ≤ L^2 ∧ (histogram X D t-v)^2 ≤ L^2 := by
    obtain ⟨e,he,h₁⟩ := hc.1.covers _ ht
    obtain ⟨b,hb,h₂⟩ := hd.1.covers _ ht
    by_cases hed : e ∈ D
    · exact .inl ((hc.1.histogram_eq X he h₁).trans (hd.1.histogram_eq X hed h₁).symm)
    by_cases hbc : b ∈ C
    · exact .inl ((hc.1.histogram_eq X hbc h₂).trans (hd.1.histogram_eq X hb h₂).symm)
    obtain ⟨el,er⟩ := hC _ he hed
    obtain ⟨bl,br⟩ := hD _ hb hbc
    have hs {A : Bins} (h : Valid w A) {d : ℝ × ℝ} (hm : d ∈ A)
        (ht' : t ∈ Ico d.1 d.2) (hl : z-3*w ≤ d.1) (hr : d.2 ≤ z+3*w) :
        (histogram X A t-v)^2 ≤ L^2 := by
      rw [h.1.histogram_eq X hm ht',←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hlocal _ _ (h.1.proper _ hm).1
        (h.1.proper _ hm).2.2 hl hr (h.2 _ hm)) 2
    exact .inr ⟨Ico_subset_Ico el er h₁,hs hc he h₁ el er,hs hd hb h₂ bl br⟩
  constructor
  · have hi {A : Bins} (h : FreePartition A) :
        IntervalIntegrable (fun t => (histogram X A t-v)^2) volume 0 1 :=
      (h.integrate X (fun c _ => (c-v)^2) (fun _ => continuous_const)).1
    have h := localized_integral (z := z) hw ((hi hc.1).sub (hi hd.1)) (sq_nonneg L) (by
      intro t ht
      rcases hpoint t ht with h|⟨hm,h,_⟩
      · left; simp [h]
      · exact .inr ⟨hm,(sub_le_self _ (sq_nonneg _)).trans h⟩)
    rw [intervalIntegral.integral_sub (hi hc.1) (hi hd.1),
      centered hc.1,centered hd.1] at h
    linarith
  · refine (localized_integral (z := z) hw (boundary_dist_int hc.1 hd.1 X)
      (by positivity : 0 ≤ 4*L^2) ?_).trans_eq (by ring)
    intro t ht
    rcases hpoint t ht with h|⟨hm,h,h'⟩
    · left; simp [h]
    · exact .inr ⟨hm,by nlinarith [sq_nonneg (histogram X C t + histogram X D t - 2*v)]⟩

end OracleCount.Penalised
