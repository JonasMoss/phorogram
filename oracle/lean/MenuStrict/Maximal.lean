module

public import HaarRisk.GaussianClock
public import CountGap.UpMax
import Mathlib.Tactic

/-! # A maximal inequality without continuity

For a Gaussian path X with clock A and a countable set G of times in [u,v], the chance that
|X x - X u| ≥ ε for some x in G is at most 2048 (A v - A u)²/ε⁴ (`max_prob`). -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.MenuStrict
open HaarRisk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ} {A : ℝ → ℝ} {u v ε : ℝ}

theorem inc_tail (h : GaussianClock μ X A) (huv : u ≤ v) (hA : A u ≤ A v) (hε : 0 < ε) :
    μ.real {ω | ε ≤ |X v ω - X u ω|} ≤ 64*(A v - A u)^2/ε^4 := by
  have := h.gaussian.isProbabilityMeasure
  set d := A v - A u with hd
  have hd0 : 0 ≤ d := sub_nonneg.2 hA
  have m1 : Measurable (X v - X u) := (h.measurable v).sub (h.measurable u)
  have g1 : HasGaussianLaw (X v - X u) μ := h.gaussian.hasGaussianLaw_sub
  have hlaw : μ.map (X v - X u) = (gaussianReal 0 1).map (fun z => √d * z) := by
    rw [g1.map_eq_gaussianReal, h.increment_mean, ← covariance_self m1.aemeasurable,
      h.increment_cov, gaussianReal_map_const_mul, min_self, min_self, min_eq_right huv,
      min_eq_left huv, mul_zero]
    congr 1
    rw [mul_one]
    ext
    rw [Real.coe_toNNReal _ (by linarith)]
    change _ = √d^2
    rw [Real.sq_sqrt hd0]; ring
  have hs : MeasurableSet {y : ℝ | ε ≤ |y|} := measurableSet_le measurable_const measurable_norm
  have e1 : μ.real {ω | ε ≤ |X v ω - X u ω|} = (gaussianReal 0 1).real {z | ε ≤ |√d * z|} := by
    have := congrArg (fun m : Measure ℝ => m.real {y : ℝ | ε ≤ |y|}) hlaw
    rw [map_measureReal_apply m1 hs, map_measureReal_apply (measurable_const_mul _) hs] at this
    exact this
  obtain ⟨i1, i2⟩ := CountGap.exp_sq_quarter
  have hs2 : MeasurableSet {z : ℝ | ε ≤ |√d * z|} := measurable_const_mul (√d) hs
  rw [e1, ← integral_indicator_one hs2]
  calc _ ≤ ∫ z, 32*d^2/ε^4 * Real.exp (z^2/4) ∂gaussianReal 0 1 := by
        refine integral_mono ((integrable_const 1).indicator hs2) (i1.const_mul _) fun z => ?_
        by_cases hz : ε ≤ |√d * z|
        · rw [indicator_of_mem (show z ∈ {z : ℝ | ε ≤ |√d * z|} from hz), Pi.one_apply,
            div_mul_eq_mul_div, one_le_div (by positivity)]
          have h1 : ε^4 ≤ (√d*z)^4 := by
            rw [← Even.pow_abs (by decide) (√d*z)]
            exact pow_le_pow_left₀ hε.le hz 4
          have h2 : (√d*z)^4 = d^2*z^4 := by
            rw [mul_pow, show √d^4 = (√d^2)^2 by ring, Real.sq_sqrt hd0]
          have h3 : (z^2/4)^2/2 ≤ Real.exp (z^2/4) := by
            have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ z^2/4 by positivity)
            nlinarith [sq_nonneg z]
          calc ε^4 ≤ d^2*z^4 := h1.trans_eq h2
            _ = 32*d^2*((z^2/4)^2/2) := by ring
            _ ≤ _ := by gcongr
        · rw [indicator_of_notMem (show z ∉ {z : ℝ | ε ≤ |√d * z|} from hz)]
          positivity
    _ ≤ _ := by
        rw [integral_const_mul]
        calc _ ≤ 32*d^2/ε^4 * 2 := mul_le_mul_of_nonneg_left i2 (by positivity)
          _ = _ := by ring

/-- First passage. -/
theorem max_fin (h : GaussianClock μ X A) (F : Finset ℝ) (hF : ∀ x ∈ F, x ∈ Icc u v)
    (hh : ∀ x ∈ F, μ.real {ω | ε ≤ |X v ω - X x ω|} ≤ 1/2) :
    μ.real {ω | ∃ x ∈ F, 2*ε ≤ |X x ω - X u ω|} ≤ 2 * μ.real {ω | ε ≤ |X v ω - X u ω|} := by
  classical
  have := h.gaussian.isProbabilityMeasure
  have mi (x y : ℝ) : Measurable fun ω => |X x ω - X y ω| :=
    measurable_norm.comp ((h.measurable x).sub (h.measurable y))
  let E (x : ℝ) : Set Ω := {ω | 2*ε ≤ |X x ω - X u ω| ∧ ∀ y ∈ F, y < x → |X y ω - X u ω| < 2*ε}
  let D (x : ℝ) : Set Ω := {ω | |X v ω - X x ω| < ε}
  have mE (x : ℝ) : MeasurableSet (E x) := by
    change MeasurableSet ({ω | 2*ε ≤ |X x ω - X u ω|} ∩
      {ω | ∀ y ∈ F, y < x → |X y ω - X u ω| < 2*ε})
    refine (measurableSet_le measurable_const (mi x u)).inter ?_
    have : {ω | ∀ y ∈ F, y < x → |X y ω - X u ω| < 2*ε} =
        ⋂ y ∈ F.filter (· < x), {ω | |X y ω - X u ω| < 2*ε} := by
      ext ω; simp
    exact this ▸ Finset.measurableSet_biInter _ fun y _ => measurableSet_lt (mi y u) measurable_const
  have mD (x : ℝ) : MeasurableSet (D x) := measurableSet_lt (mi v x) measurable_const
  have half (x : ℝ) (hx : x ∈ F) : μ.real (E x) ≤ 2 * μ.real (E x ∩ D x) := by
    let G := insert x (F.filter (· < x))
    have hG : ∀ y ∈ G, y ∈ Icc u x := fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨(hF _ hx).1, le_rfl⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
        exact ⟨(hF y h1).1, h2.le⟩
    have hi := h.indep (hF x hx) G hG
    let E' : Set (G → ℝ) := {w | 2*ε ≤ |w ⟨x, Finset.mem_insert_self _ _⟩| ∧
      ∀ y : G, y.1 < x → |w y| < 2*ε}
    have mE' : MeasurableSet E' := by
      change MeasurableSet ({w : G → ℝ | 2*ε ≤ |w ⟨x, Finset.mem_insert_self _ _⟩|} ∩
        {w | ∀ y : G, y.1 < x → |w y| < 2*ε})
      refine (measurableSet_le measurable_const
        (measurable_norm.comp (measurable_pi_apply _))).inter ?_
      have : {w : G → ℝ | ∀ y : G, y.1 < x → |w y| < 2*ε} =
          ⋂ y : G, ⋂ _ : y.1 < x, {w | |w y| < 2*ε} := by ext w; simp
      exact this ▸ MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_norm.comp (measurable_pi_apply y)) measurable_const
    have eE : E x = (fun ω => fun y : G => X y.1 ω - X u ω) ⁻¹' E' := by
      ext ω
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun y hy => ?_⟩
        rcases Finset.mem_insert.1 y.2 with h3 | h3
        · exact absurd h3 hy.ne
        · exact h2 _ (Finset.mem_filter.1 h3).1 hy
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun y hy hyx => h2 ⟨y, Finset.mem_insert_of_mem
          (Finset.mem_filter.2 ⟨hy, hyx⟩)⟩ hyx⟩
    have mD' : MeasurableSet {z : ℝ | |z| < ε} := measurableSet_lt measurable_norm measurable_const
    have eD : D x = (X v - X x) ⁻¹' {z | |z| < ε} := rfl
    have h1 := congrArg ENNReal.toReal (hi.measure_inter_preimage_eq_mul E' {z | |z| < ε} mE' mD')
    rw [ENNReal.toReal_mul] at h1
    change μ.real _ = μ.real _ * μ.real _ at h1
    rw [← eE, ← eD] at h1
    have h2 : 1/2 ≤ μ.real (D x) := by
      have h3 : (D x)ᶜ = {ω | ε ≤ |X v ω - X x ω|} := by ext ω; simp [D]
      have h4 := probReal_compl_eq_one_sub (μ := μ) (mD x)
      rw [h3] at h4
      linarith [hh x hx]
    rw [h1]
    nlinarith [measureReal_nonneg (μ := μ) (s := E x)]
  have cov : {ω | ∃ x ∈ F, 2*ε ≤ |X x ω - X u ω|} ⊆ ⋃ x ∈ F, E x := by
    rintro ω ⟨x, hx, h1⟩
    have hne : (F.filter fun x => 2*ε ≤ |X x ω - X u ω|).Nonempty :=
      ⟨x, Finset.mem_filter.2 ⟨hx, h1⟩⟩
    obtain ⟨y, hy, hm⟩ := Finset.exists_min_image _ id hne
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
    refine mem_iUnion₂.2 ⟨y, hy1, hy2, fun z hz hzy => ?_⟩
    by_contra hc
    exact absurd (hm z (Finset.mem_filter.2 ⟨hz, not_lt.1 hc⟩)) (not_le.2 hzy)
  have disj : (F : Set ℝ).PairwiseDisjoint fun x => E x ∩ D x := by
    intro x hx y hy hxy
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    rcases lt_or_gt_of_ne hxy with hl | hl
    · exact absurd (h2.1.2 x hx hl) (not_lt.2 h1.1.1)
    · exact absurd (h1.1.2 y hy hl) (not_lt.2 h2.1.1)
  calc _ ≤ μ.real (⋃ x ∈ F, E x) := measureReal_mono cov (measure_ne_top _ _)
    _ ≤ ∑ x ∈ F, μ.real (E x) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ x ∈ F, 2 * μ.real (E x ∩ D x) := Finset.sum_le_sum half
    _ = 2 * μ.real (⋃ x ∈ F, E x ∩ D x) := by
        rw [← Finset.mul_sum, measureReal_biUnion_finset disj fun x _ => (mE x).inter (mD x)]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by norm_num)
        refine iUnion₂_subset fun x _ ω hω => ?_
        have h1 : 2*ε ≤ |X x ω - X u ω| := hω.1.1
        have h2 : |X v ω - X x ω| < ε := hω.2
        have h3 := abs_sub_abs_le_abs_sub (X x ω - X u ω) (X x ω - X v ω)
        rw [abs_sub_comm (X x ω) (X v ω), sub_sub_sub_cancel_left] at h3
        change ε ≤ |X v ω - X u ω|
        linarith

/-- **The maximal inequality.** -/
theorem max_prob (h : GaussianClock μ X A) (huv : u ≤ v)
    (hA : ∀ x ∈ Icc u v, A u ≤ A x ∧ A x ≤ A v) (hε : 0 < ε) {G : Set ℝ} (hG : G.Countable) :
    μ.real {ω | ∃ x ∈ G ∩ Icc u v, ε ≤ |X x ω - X u ω|} ≤ 2048*(A v - A u)^2/ε^4 := by
  classical
  have := h.gaussian.isProbabilityMeasure
  have hd := sub_nonneg.2 (hA v ⟨huv, le_rfl⟩).1
  have fin (F : Finset ℝ) (hF : ∀ x ∈ F, x ∈ Icc u v) :
      μ.real {ω | ∃ x ∈ F, ε ≤ |X x ω - X u ω|} ≤ 2048*(A v - A u)^2/ε^4 := by
    have e : 64*(A v - A u)^2/(ε/2)^4 = 1024*(A v - A u)^2/ε^4 := by field_simp; ring
    rcases le_or_gt (64*(A v - A u)^2/(ε/2)^4) (1/2) with h1 | h1
    · have h2 := max_fin (ε := ε/2) h F hF fun x hx => by
        obtain ⟨a1, a2⟩ := hA x (hF x hx)
        refine (inc_tail h (hF x hx).2 a2 (by positivity)).trans (le_trans ?_ h1)
        have : (A v - A x)^2 ≤ (A v - A u)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        gcongr
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h2
      have h3 := inc_tail h huv (hA v ⟨huv, le_rfl⟩).1 (by positivity : 0 < ε/2)
      rw [e] at h3
      calc _ ≤ _ := h2
        _ ≤ 2*(1024*(A v - A u)^2/ε^4) := by linarith
        _ = _ := by ring
    · rw [e] at h1
      have h4 : 2048*(A v - A u)^2/ε^4 = 2*(1024*(A v - A u)^2/ε^4) := by ring
      have : μ.real {ω | ∃ x ∈ F, ε ≤ |X x ω - X u ω|} ≤ 1 := measureReal_le_one
      linarith
  have hG' : (G ∩ Icc u v).Countable := hG.mono inter_subset_left
  rcases (G ∩ Icc u v).eq_empty_or_nonempty with h0 | h0
  · rw [h0]
    simp only [mem_empty_iff_false, false_and, exists_false, ofPred_false, measureReal_empty]
    positivity
  obtain ⟨f, hf⟩ := hG'.exists_eq_range h0
  have e : {ω | ∃ x ∈ G ∩ Icc u v, ε ≤ |X x ω - X u ω|} =
      ⋃ n : ℕ, {ω | ∃ x ∈ (Finset.range n).image f, ε ≤ |X x ω - X u ω|} := by
    ext ω
    rw [hf]
    simp only [mem_ofPred_eq, mem_range, mem_iUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨x, ⟨n, rfl⟩, h1⟩
      exact ⟨n+1, f n, ⟨n, by omega, rfl⟩, h1⟩
    · rintro ⟨n, x, ⟨k, -, rfl⟩, h1⟩
      exact ⟨f k, ⟨k, rfl⟩, h1⟩
  have mono : Monotone fun n : ℕ =>
      {ω | ∃ x ∈ (Finset.range n).image f, ε ≤ |X x ω - X u ω|} := by
    intro m n hmn ω
    rintro ⟨x, hx, h1⟩
    exact ⟨x, Finset.image_subset_image (Finset.range_mono hmn) hx, h1⟩
  rw [e]
  have ht := tendsto_measure_iUnion_atTop (μ := μ) mono
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht
  refine le_of_tendsto' ht' fun n => fin _ fun x hx => ?_
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
  exact (hf ▸ mem_range_self k : f k ∈ G ∩ Icc u v).2

end OracleCount.MenuStrict
