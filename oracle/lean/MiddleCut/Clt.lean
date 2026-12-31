import MiddleCut.Clock

/-! # The charge of a block is stable under small errors of the path -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace MiddleCut
open OracleCount OracleCount.HaarRisk OracleCount.Cart
open OracleCount.Penalised.Local (Path wiener wiener_brownian)

/-- The signed score of a cut at the fraction p, for any path x. -/
def scoreOf (x : ℝ → ℝ) (p : ℝ) : ℝ := √3*scale p + 2*(x p - p*x 1)/scale p

/-- What a block pays, for any path x. -/
def dueOf (N : ℕ) (x : ℝ → ℝ) : ℝ := min 12 (x 1^2) + 1 + toll (top N fun i => scoreOf x (spot i))

theorem due_eq (N : ℕ) (V : Path) : due N V = dueOf N V := rfl

theorem dueOf_mem (N : ℕ) (x : ℝ → ℝ) : dueOf N x ∈ Icc (0:ℝ) 16 := by
  have h := toll_mem (top N fun i => scoreOf x (spot i))
  have h1 : 0 ≤ min 12 (x 1^2) := le_min (by norm_num) (sq_nonneg _)
  have h2 := min_le_left 12 (x 1^2)
  unfold dueOf
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem dueOf_meas {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) {y : Ω → ℝ → ℝ} (h : ∀ p ∈ Icc (0:ℝ) 1, Measurable fun ω => y ω p) :
    Measurable fun ω => dueOf N (y ω) := by
  have sm (i : ℕ) : spot i ∈ Icc (0:ℝ) 1 := ⟨by linarith [(spot_mem i).1], by linarith [(spot_mem i).2]⟩
  have h1 := h 1 ⟨zero_le_one, le_rfl⟩
  refine ((measurable_const.min (h1.pow_const 2)).add_const 1).add (toll_cont.measurable.comp (top_meas N fun i => ?_))
  exact (((h _ (sm i)).sub (h1.const_mul _)).const_mul 2 |>.div_const _).const_add _

theorem dueOf_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (N : ℕ) {y : Ω → ℝ → ℝ}
    (h : ∀ p ∈ Icc (0:ℝ) 1, Measurable fun ω => y ω p) : Integrable (fun ω => dueOf N (y ω)) μ :=
  (integrable_const (16:ℝ)).mono' (dueOf_meas N h).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (dueOf_mem N _).1]; exact (dueOf_mem N _).2)

theorem clip_lip (a b : ℝ) : |min 12 (a^2) - min 12 (b^2)| ≤ 8*|a-b| := by
  have key (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : min 12 (b^2) - min 12 (a^2) ≤ 8*(b-a) := by
    rcases le_total 12 (a^2) with h | h
    · rw [min_eq_left h, min_eq_left (h.trans (by gcongr))]; linarith
    · rw [min_eq_right h]
      have h2 : a ≤ 4 := by nlinarith
      rcases le_total b 4 with hb | hb
      · have := min_le_right 12 (b^2); nlinarith
      · have := min_le_left 12 (b^2); nlinarith
  rw [← sq_abs a, ← sq_abs b]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) (by norm_num))
  rcases le_total (|a|) (|b|) with h | h
  · have := key _ _ (abs_nonneg a) h
    have m : min 12 (|a|^2) ≤ min 12 (|b|^2) := by gcongr
    rw [abs_sub_comm, abs_sub_comm |a|, abs_of_nonneg (sub_nonneg.mpr m), abs_of_nonneg (sub_nonneg.mpr h)]; exact this
  · have := key _ _ (abs_nonneg b) h
    have m : min 12 (|b|^2) ≤ min 12 (|a|^2) := by gcongr
    rw [abs_of_nonneg (sub_nonneg.mpr m), abs_of_nonneg (sub_nonneg.mpr h)]; exact this

/-- The distance that matters to the charge. -/
def gap (N : ℕ) (x y : ℝ → ℝ) : ℝ := (N+2)*|x 1 - y 1| + ∑ i ∈ Finset.range (N+1), |x (spot i) - y (spot i)|

theorem dueOf_lip (N : ℕ) (x y : ℝ → ℝ) : |dueOf N x - dueOf N y| ≤ 12*gap N x y := by
  have h1 := clip_lip (x 1) (y 1)
  have h2 := toll_lip (top N fun i => scoreOf x (spot i)) (top N fun i => scoreOf y (spot i))
  have h3 := top_diff N (fun i => scoreOf x (spot i)) (fun i => scoreOf y (spot i))
  have h4 : ∑ i ∈ Finset.range (N+1), |scoreOf x (spot i) - scoreOf y (spot i)| ≤
      ∑ i ∈ Finset.range (N+1), 3*(|x (spot i) - y (spot i)| + |x 1 - y 1|) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hs := spot_mem i
    have s0 := (scale_bounds hs.1 hs.2).1
    have s1 : 0 < scale (spot i) := by linarith
    have e : scoreOf x (spot i) - scoreOf y (spot i) =
        2/scale (spot i)*((x (spot i) - y (spot i)) - spot i*(x 1 - y 1)) := by unfold scoreOf; ring
    have h5 : 2/scale (spot i) ≤ 3 := by rw [div_le_iff₀ s1]; linarith
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    have h6 : |(x (spot i) - y (spot i)) - spot i*(x 1 - y 1)| ≤ |x (spot i) - y (spot i)| + |x 1 - y 1| := by
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg (by linarith [hs.1])]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.2])
    exact mul_le_mul h5 h6 (abs_nonneg _) (by norm_num)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  have e : dueOf N x - dueOf N y = (min 12 (x 1^2) - min 12 (y 1^2)) +
      (toll (top N fun i => scoreOf x (spot i)) - toll (top N fun i => scoreOf y (spot i))) := by unfold dueOf; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  unfold gap
  push_cast at h4
  linarith [abs_nonneg (x 1 - y 1)]

theorem gap_le {N : ℕ} {x y : ℝ → ℝ} {e : ℝ} (h : ∀ p ∈ Icc (0:ℝ) 1, |x p - y p| ≤ e) : gap N x y ≤ (2*N+3)*e := by
  have h1 := h 1 ⟨zero_le_one, le_rfl⟩
  have h2 : ∑ i ∈ Finset.range (N+1), |x (spot i) - y (spot i)| ≤ ∑ _i ∈ Finset.range (N+1), e :=
    Finset.sum_le_sum fun i _ => h _ ⟨by linarith [(spot_mem i).1], by linarith [(spot_mem i).2]⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have h3 : ((N:ℝ)+2)*|x 1 - y 1| ≤ (N+2)*e := by gcongr
  unfold gap
  push_cast at h2
  linarith

/-- A Brownian path moves little in a short time. -/
theorem moves {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : ∫ W : Path, |W s - W t| ∂wiener ≤ √|s-t| := by
  have hw := wiener_brownian.toIsPreBrownianReal
  have law := hw.hasLaw_sub ⟨s, hs⟩ ⟨t, ht⟩
  have e : ∫ W : Path, |W s - W t| ∂wiener = ∫ x : ℝ, |x| ∂gaussianReal 0 (nnDist (⟨s, hs⟩:NNReal) ⟨t, ht⟩) :=
    law.integral_comp (f := fun x : ℝ => |x|) (by fun_prop)
  set v := nnDist (⟨s, hs⟩:NNReal) ⟨t, ht⟩ with hv
  have hv' : (v:ℝ) = |s-t| := by rw [hv]; rfl
  rw [e, ← hv']
  have h2 : ∫ x : ℝ, x^2 ∂gaussianReal 0 v = v := by
    have h := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id.aemeasurable] at h
    simpa only [id_eq,integral_id_gaussianReal,sub_zero] using h
  have m2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) := IsGaussian.memLp_two_id
  rcases eq_or_ne v 0 with h0 | h0
  · rw [h0, gaussianReal_zero_var, integral_dirac]; simp
  have hp : 0 < √(v:ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hq : √(v:ℝ)^2 = (v:ℝ) := Real.sq_sqrt v.coe_nonneg
  have h3 : ∫ x : ℝ, |x| ∂gaussianReal 0 v ≤ ∫ x : ℝ, (√(v:ℝ)/2 + x^2/(2*√(v:ℝ))) ∂gaussianReal 0 v := by
    refine integral_mono ((m2.integrable (by norm_num)).abs) ((integrable_const _).add (m2.integrable_sq.div_const _)) fun x => ?_
    change |x| ≤ _
    rw [show √(v:ℝ)/2 + x^2/(2*√(v:ℝ)) = (√(v:ℝ)^2 + |x|^2)/(2*√(v:ℝ)) by rw [sq_abs]; field_simp, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (√(v:ℝ) - |x|)]
  have h4 : ∫ x : ℝ, (√(v:ℝ)/2 + x^2/(2*√(v:ℝ))) ∂gaussianReal 0 v = √(v:ℝ)/2 + (v:ℝ)/(2*√(v:ℝ)) := by
    have i2 : Integrable (fun x : ℝ => x^2/(2*√(v:ℝ))) (gaussianReal 0 v) := m2.integrable_sq.div_const _
    rw [integral_add (integrable_const _) i2, integral_div (2*√(v:ℝ)), h2]; simp
  refine (h3.trans_eq h4).trans_eq ?_
  have : (v:ℝ)/(2*√(v:ℝ)) = √(v:ℝ)/2 := by rw [div_eq_div_iff (by positivity) two_ne_zero]; linear_combination -2*hq
  rw [this]; ring

end MiddleCut
