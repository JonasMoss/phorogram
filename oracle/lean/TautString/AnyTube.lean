module

public import TautString.MeanLoss

/-! # The taut string with a radius chosen from the sample

`any_tube_l1`: if the radius r(X) is between two sequences that both satisfy `Radius`, then
E|n^{2/3} ∫(h - f)² - G ∫(f|f'|)^{2/3}| → 0 for the histogram h of the string of radius r(X), and
for its slope.

`any_tube`: the loss converges in probability if n^{2/3} r(X) → ∞ in probability and
r(X) = O(n^{-1/2}) in probability. Nothing is assumed about how r depends on the sample. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {lo hi : ℕ → ℝ} {r : (n : ℕ) → (Fin n → ℝ) → ℝ}

theorem scaledLoss_eq (n : ℕ) (T : ℝ → ℝ) : scaledLoss f n T = (n:ℝ)^(2/3:ℝ) * lossOf f T := by
  rw [scaledLoss, cube_sq, lossOf_eq]

/-- **A radius chosen from the sample, within a range.** -/
theorem any_tube_l1 (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo) (hr : Radius hi)
    (hm : ∀ n, Measurable (r n)) (hin : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, r n X ∈ Icc (lo n) (hi n))
    (B : (n : ℕ) → (Fin n → ℝ) → Bins) (v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ)
    (hs : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, IsString X (r n X) (B n X) (v n X)) :
    Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ) * lossOf f (tautHist X (B n X) (v n X)) -
      tautG * roughness f| ∂sampleLaw f n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ) * lossOf f (stepFn (B n X) (v n X)) -
      tautG * roughness f| ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨S, H, m1, m2, h⟩ := exists_rule_of (r := fun n X => max (lo n) (r n X))
    (fun n => measurable_const.max (hm n))
    (hl.enough.mono fun n h X => h.trans (by gcongr; exact le_max_left _ _))
  have h1 : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, r n X ∈ Icc (lo n) (hi n) ∧
      IsString X (r n X) (B n X) (v n X) ∧
      stepFn (B n X) (v n X) = S n X ∧ tautHist X (B n X) (v n X) = H n X := by
    filter_upwards [hs, h, hin] with n h2 h3 h4
    filter_upwards [h2, good_ae hf n, h4] with X h5 h6 h7
    have h8 := (h3 X h6).2 (B n X) (v n X)
    rw [max_eq_right h7.1] at h8
    exact ⟨h7, h5, h8 h5⟩
  have hS : HistOf f lo hi S H := h1.mono fun n h2 => ⟨m1 n, m2 n, h2.mono fun X ⟨a, b, c, d⟩ =>
    ⟨r n X, a, _, _, b, fun x => congrFun c x, fun x => congrFun d x⟩⟩
  constructor
  · refine (rule_l1 hf hp hl hr hS H (.inr rfl)).congr' (h1.mono fun n h2 => ?_)
    refine integral_congr_ae (h2.mono fun X ⟨_, _, _, d⟩ => ?_)
    beta_reduce; rw [d, scaledLoss_eq]
  · refine (rule_l1 hf hp hl hr hS S (.inl rfl)).congr' (h1.mono fun n h2 => ?_)
    refine integral_congr_ae (h2.mono fun X ⟨_, _, c, _⟩ => ?_)
    beta_reduce; rw [c, scaledLoss_eq]

/-- A lower bound for a random radius that is of larger order than n^{-2/3} in probability. -/
theorem exists_lower {P : (n : ℕ) → Measure (Fin n → ℝ)} [∀ n, IsProbabilityMeasure (P n)]
    (h : ∀ K : ℝ, Tendsto (fun n : ℕ => (P n).real {X | (n:ℝ)^(2/3:ℝ) * r n X ≤ K}) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) : ∃ lo : ℕ → ℝ, Radius lo ∧ (∀ n : ℕ, lo n ≤ (n:ℝ)^(-(1/2):ℝ)) ∧
      ∀ᶠ n in atTop, (P n).real {X | r n X < lo n} ≤ η := by
  classical
  let p (n k : ℕ) : Prop := (P n).real {X | (n:ℝ)^(2/3:ℝ) * r n X ≤ k} ≤ η
  let ω (n : ℕ) : ℕ := Nat.findGreatest (p n) n
  have hω : Tendsto ω atTop atTop := tendsto_atTop.2 fun k => by
    filter_upwards [(h k).eventually_le_const hη, eventually_ge_atTop k] with n h1 h2
    exact Nat.le_findGreatest h2 h1
  have hs : ∀ᶠ n in atTop, p n (ω n) := by
    filter_upwards [(h (0:ℕ)).eventually_le_const hη] with n h1
    exact Nat.findGreatest_spec (P := p n) (Nat.zero_le n) h1
  refine ⟨fun n => min ((n:ℝ)^(-(2/3):ℝ) * ω n) ((n:ℝ)^(-(1/2):ℝ)), ⟨?_, 1, .of_forall fun n => by
    rw [one_mul]; exact min_le_right _ _⟩, fun n => min_le_right _ _, ?_⟩
  · have h6 := (tendsto_rpow_atTop (show (0:ℝ) < 1/6 by norm_num)).comp tendsto_natCast_atTop_atTop
    have h7 : Tendsto (fun n : ℕ => (ω n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hω
    have h8 : Tendsto (fun n : ℕ => min (ω n : ℝ) ((n:ℝ)^(1/6:ℝ))) atTop atTop :=
      tendsto_atTop.2 fun b => by
        filter_upwards [h7.eventually_ge_atTop b, h6.eventually_ge_atTop b] with n a1 a2
          using le_min a1 a2
    refine h8.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [mul_min_of_nonneg _ _ (by positivity), ← mul_assoc, ← Real.rpow_add hn',
      ← Real.rpow_add hn']
    norm_num
  · filter_upwards [hs, eventually_gt_atTop 0] with n h1 hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    refine (measureReal_mono fun X hX => ?_).trans h1
    have h2 : r n X < (n:ℝ)^(-(2/3):ℝ) * ω n := lt_of_lt_of_le hX (min_le_left _ _)
    have h3 := mul_le_mul_of_nonneg_left h2.le (show 0 ≤ (n:ℝ)^(2/3:ℝ) by positivity)
    rw [← mul_assoc, ← Real.rpow_add hn'] at h3
    norm_num at h3
    exact h3

/-- **Any radius chosen from the sample.** Let n^{2/3} r n X → ∞ and r n X = O(n^{-1/2}) in
probability, and let B n X and v n X be a string of radius r n X with probability tending to one.
Then n^{2/3} times the loss of its histogram, and of its slope, tends to `tautG` ∫ (f|f'|)^{2/3} in
probability. -/
theorem any_tube (hf : H1Density f) (hp : PiecewiseMonotone f) (hm : ∀ n, Measurable (r n))
    (h1 : ∀ K : ℝ, Tendsto (fun n : ℕ => (sampleLaw f n).real {X | (n:ℝ)^(2/3:ℝ) * r n X ≤ K})
      atTop (𝓝 0))
    (h2 : ∀ η : ℝ, 0 < η → ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      (sampleLaw f n).real {X | K * (n:ℝ)^(-(1/2):ℝ) < r n X} ≤ η)
    (B : (n : ℕ) → (Fin n → ℝ) → Bins) (v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ)
    (hs : Tendsto (fun n => (sampleLaw f n).real {X | ¬ IsString X (r n X) (B n X) (v n X)})
      atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | δ ≤ |(n:ℝ)^(2/3:ℝ) *
      lossOf f (tautHist X (B n X) (v n X)) - tautG * roughness f|}) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | δ ≤ |(n:ℝ)^(2/3:ℝ) *
      lossOf f (stepFn (B n X) (v n X)) - tautG * roughness f|}) atTop (𝓝 0) := by
  have hprob := hf.prob
  -- both claims up to η
  have key (η : ℝ) (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
      (sampleLaw f n).real {X | δ ≤ |(n:ℝ)^(2/3:ℝ) *
        lossOf f (tautHist X (B n X) (v n X)) - tautG * roughness f|} ≤ 5*η ∧
      (sampleLaw f n).real {X | δ ≤ |(n:ℝ)^(2/3:ℝ) *
        lossOf f (stepFn (B n X) (v n X)) - tautG * roughness f|} ≤ 5*η := by
    obtain ⟨lo, hl, hlo, hl'⟩ := exists_lower (P := fun n => sampleLaw f n) h1 hη
    obtain ⟨K, hK⟩ := h2 η hη
    let hi (n : ℕ) : ℝ := max K 1 * (n:ℝ)^(-(1/2):ℝ)
    have hlh (n) : lo n ≤ hi n := (hlo n).trans (le_mul_of_one_le_left (by positivity) (le_max_right _ _))
    have hr : Radius hi := ⟨tendsto_atTop_mono (fun n => mul_le_mul_of_nonneg_left (hlh n)
      (by positivity)) hl.large, max K 1, .of_forall fun n => le_rfl⟩
    let q (n : ℕ) (X : Fin n → ℝ) : ℝ := max (lo n) (min (hi n) (r n X))
    have hq (n X) : q n X ∈ Icc (lo n) (hi n) := ⟨le_max_left _ _, max_le (hlh n) (min_le_left _ _)⟩
    obtain ⟨S, H, m1, m2, h⟩ := exists_rule_of (r := q)
      (fun n => measurable_const.max (measurable_const.min (hm n)))
      (hl.enough.mono fun n h X => h.trans (by gcongr; exact (hq n X).1))
    have hS : HistOf f lo hi S H := by
      filter_upwards [h] with n h3
      refine ⟨m1 n, m2 n, (good_ae hf n).mono fun X hX => ?_⟩
      obtain ⟨⟨B', v', h4⟩, h5⟩ := h3 X hX
      exact ⟨q n X, hq n X, B', v', h4, fun x => congrFun (h5 B' v' h4).1 x,
        fun x => congrFun (h5 B' v' h4).2 x⟩
    -- Markov's inequality
    have small (T : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ) (hT : T = S ∨ T = H) : ∀ᶠ n : ℕ in atTop,
        (sampleLaw f n).real {X | δ ≤ |(n:ℝ)^(2/3:ℝ) * lossOf f (T n X) - tautG * roughness f|} ≤ η := by
      have h3 := rule_l1 hf hp hl hr hS T hT
      obtain ⟨h4, _⟩ := loss_risk hf hp hl hr hS hT (U := T) (.of_forall fun n => ae_of_all _ fun X => rfl)
      filter_upwards [h3.eventually_le_const (show 0 < δ*η by positivity), h4] with n h5 h6
      simp only [scaledLoss_eq] at h5
      exact le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun X => abs_nonneg _) ((h6.const_mul _).sub (integrable_const _)).abs δ).trans h5) hδ
    filter_upwards [small H (.inr rfl), small S (.inl rfl), hl', hK, hs.eventually_le_const hη, h]
      with n a1 a2 a3 a4 a5 a6
    have a7 : (sampleLaw f n).real {X | ¬ Good X} = 0 :=
      (measureReal_eq_zero_iff).2 (ae_iff.1 (good_ae hf n))
    have a4' : (sampleLaw f n).real {X | hi n < r n X} ≤ η := (measureReal_mono fun X hX =>
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left K 1) (by positivity)) hX).trans a4
    have cover {E F : Set (Fin n → ℝ)} (hF : (sampleLaw f n).real F ≤ η) (hE : ∀ X ∈ E, Good X →
        IsString X (r n X) (B n X) (v n X) → r n X ∈ Icc (lo n) (hi n) → X ∈ F) :
        (sampleLaw f n).real E ≤ 5*η := by
      have hsub : E ⊆ (({X | r n X < lo n} ∪ {X | hi n < r n X}) ∪
          ({X | ¬ IsString X (r n X) (B n X) (v n X)} ∪ {X | ¬ Good X})) ∪ F := by
        intro X hX
        by_contra hc
        simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_lt] at hc
        exact hc.2 (hE X hX hc.1.2.2 hc.1.2.1 ⟨hc.1.1.1, hc.1.1.2⟩)
      have b1 := measureReal_mono (μ := sampleLaw f n) hsub
      have b2 := measureReal_union_le (μ := sampleLaw f n) (({X | r n X < lo n} ∪ {X | hi n < r n X}) ∪
          ({X | ¬ IsString X (r n X) (B n X) (v n X)} ∪ {X | ¬ Good X})) F
      have b3 := measureReal_union_le (μ := sampleLaw f n) ({X | r n X < lo n} ∪ {X | hi n < r n X})
          ({X | ¬ IsString X (r n X) (B n X) (v n X)} ∪ {X | ¬ Good X})
      have b4 := measureReal_union_le (μ := sampleLaw f n) {X | r n X < lo n} {X | hi n < r n X}
      have b5 := measureReal_union_le (μ := sampleLaw f n)
        {X | ¬ IsString X (r n X) (B n X) (v n X)} {X | ¬ Good X}
      linarith
    have same (X : Fin n → ℝ) (g : Good X) (g1 : IsString X (r n X) (B n X) (v n X))
        (g2 : r n X ∈ Icc (lo n) (hi n)) :
        stepFn (B n X) (v n X) = S n X ∧ tautHist X (B n X) (v n X) = H n X := by
      have e : q n X = r n X := by simp only [q]; rw [min_eq_right g2.2, max_eq_right g2.1]
      exact (a6 X g).2 _ _ (e ▸ g1)
    exact ⟨cover a1 fun X hX g g1 g2 => by
        change δ ≤ _ at hX; rw [(same X g g1 g2).2] at hX; exact hX,
      cover a2 fun X hX g g1 g2 => by
        change δ ≤ _ at hX; rw [(same X g g1 g2).1] at hX; exact hX⟩
  constructor <;> refine Metric.tendsto_nhds.2 fun ε hε => ?_ <;>
    filter_upwards [key (ε/6) (by positivity)] with n h3 <;>
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  · linarith [h3.1]
  · linarith [h3.2]

end OracleCount.TautString
