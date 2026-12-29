module
public import GridCounts.WindowAdjacent
import Mathlib.Tactic

/-! # Mean separation on a steep interval

For oracle/notes/ratio-one-general.md, §2, long bins. Subtract a line
of slope δ through the splitting point. The remainder has ordered means
on the two sides. A decreasing density is treated by changing its sign.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

structure SteepOn (A B δ : ℝ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc A B)
  diff : DifferentiableOn ℝ f (Ioo A B)
  slope : (∀ x ∈ Ioo A B, δ ≤ deriv f x) ∨ (∀ x ∈ Ioo A B, deriv f x ≤ -δ)

variable {A B δ a b c : ℝ} {f q : ℝ → ℝ}

theorem binMean_sub (hf : ContinuousOn f (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hab : a ≤ b) : binMean (q-f) a b = binMean q a b - binMean f a b := by
  simp only [binMean,Pi.sub_apply,intervalIntegral.integral_sub
    (hq.intervalIntegrable_of_Icc hab) (hf.intervalIntegrable_of_Icc hab),sub_div]

private theorem trend_mean (c δ : ℝ) (hab : a < b) :
    binMean (fun t => c+δ*t) a b = c + δ*(a+b)/2 := by
  have hi := (continuous_id' (X := ℝ)).intervalIntegrable a b (μ := volume)
  rw [binMean,intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul δ),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    integral_id,div_eq_iff (sub_pos.mpr hab).ne']
  ring

private theorem gap_of_secants (hf : ContinuousOn f (Icc A B))
    (h : ∀ x y, A ≤ x → x ≤ y → y ≤ B → δ*(y-x) ≤ f y - f x)
    (ha : A ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ B) :
    δ*(c-a)/2 ≤ binMean f b c - binMean f a b := by
  let g := fun t => f b-δ*b + δ*t
  have hg : Continuous g := by unfold g; fun_prop
  have hl : binMean f a b ≤ binMean g a b := by
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr hab).le
    refine intervalIntegral.integral_mono_on hab.le
      ((hf.mono (Icc_subset_Icc ha (hbc.le.trans hc))).intervalIntegrable_of_Icc hab.le)
      (hg.intervalIntegrable _ _) ?_
    intro t ht
    unfold g
    linarith only [h t b (ha.trans ht.1) ht.2 (hbc.le.trans hc)]
  have hr : binMean g b c ≤ binMean f b c := by
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr hbc).le
    refine intervalIntegral.integral_mono_on hbc.le (hg.intervalIntegrable _ _)
      ((hf.mono (Icc_subset_Icc (ha.trans hab.le) hc)).intervalIntegrable_of_Icc hbc.le) ?_
    intro t ht
    unfold g
    linarith only [h b t (ha.trans hab.le) ht.1 (ht.2.trans hc)]
  refine le_trans (le_of_eq ?_) (sub_le_sub hr hl)
  unfold g
  rw [trend_mean _ _ hab,trend_mean _ _ hbc]
  ring

theorem SteepOn.mean_gap (h : SteepOn A B δ f)
    (ha : A ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ B) :
    δ*(c-a)/2 ≤ |binMean f a b - binMean f b c| := by
  have sec (x y : ℝ) (hx : A ≤ x) (hxy : x < y) (hy : y ≤ B) :
      ∃ t ∈ Ioo A B, deriv f t*(y-x) = f y-f x := by
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f hxy (h.cont.mono (Icc_subset_Icc hx hy))
      (h.diff.mono (Ioo_subset_Ioo hx hy))
    exact ⟨t,Ioo_subset_Ioo hx hy ht,(eq_div_iff (sub_pos.mpr hxy).ne').mp he⟩
  rcases h.slope with hi | hd
  · rw [abs_sub_comm]
    refine (gap_of_secants h.cont ?_ ha hab hbc hc).trans (le_abs_self _)
    intro x y hx hxy hy
    rcases hxy.eq_or_lt with rfl|hlt
    · simp
    obtain ⟨t,ht,he⟩ := sec x y hx hlt hy
    exact (mul_le_mul_of_nonneg_right (hi t ht) (sub_pos.mpr hlt).le).trans_eq he
  · have hs : ∀ x y, A ≤ x → x ≤ y → y ≤ B → δ*(y-x) ≤ (-f) y - (-f) x := by
      intro x y hx hxy hy
      rcases hxy.eq_or_lt with rfl|hlt
      · simp
      obtain ⟨t,ht,he⟩ := sec x y hx hlt hy
      simp only [Pi.neg_apply]
      linarith only [he,mul_le_mul_of_nonneg_right (hd t ht) (sub_pos.mpr hlt).le]
    have hh := gap_of_secants h.cont.neg hs ha hab hbc hc
    apply le_trans _ (le_abs_self _)
    simpa only [binMean,Pi.neg_apply,intervalIntegral.integral_neg,neg_div,neg_sub_neg] using hh

end OracleCount.GridCone
