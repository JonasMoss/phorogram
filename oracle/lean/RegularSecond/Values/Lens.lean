module

public import Mathlib

/-! # The profile of the peak

For u in [0,1/4] a function θ supported in [-2,2] with $\theta^2\le S$, and = S on [-1,1], where
$S(w)=w^2(3+uw)+1+uw$. Its first two derivatives are bounded uniformly in u. -/

open Set Filter Real
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Values

/-- $w^2(3+uw)+1+uw$ -/
def shape (u w : ℝ) : ℝ := w ^ 2 * (3 + u * w) + 1 + u * w

/-- Partial derivative in the second variable. -/
def dw (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (0, 1)

theorem contDiff_dw {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (dw F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem hasDerivAt_dw {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (t w : ℝ) :
    HasDerivAt (fun w => F (t, w)) (dw F (t, w)) w := by
  have h1 : HasFDerivAt F (fderiv ℝ F (t, w)) (t, w) := (hF.differentiable (by simp) _).hasFDerivAt
  have h2 : HasDerivAt (fun w : ℝ => (t, w)) ((0:ℝ), (1:ℝ)) w :=
    (hasDerivAt_const w t).prodMk (hasDerivAt_id w)
  exact h1.comp_hasDerivAt w h2

theorem dw_zero {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (h : ∀ t w, 2 < |w| → F (t, w) = 0) :
    ∀ t w, 2 < |w| → dw F (t, w) = 0 := by
  intro t w hw
  refine (hasDerivAt_dw hF t w).unique ((hasDerivAt_const w (0:ℝ)).congr_of_eventuallyEq ?_)
  have : {w : ℝ | 2 < |w|} ∈ 𝓝 w := (isOpen_lt continuous_const continuous_abs).mem_nhds hw
  filter_upwards [this] with v hv using h t v hv

theorem bounded_strip {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (h : ∀ t w, 2 < |w| → F (t, w) = 0) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 2, ∀ w, |F (t, w)| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (-2:ℝ)) (b := 2))).exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 2 ×ˢ Icc (-2) 2) hF.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht w => ?_⟩
  rcases le_or_gt |w| 2 with hw | hw
  · exact (hC (t, w) ⟨ht, abs_le.mp hw⟩).trans (le_max_left _ _)
  · rw [h t w hw, abs_zero]; exact le_max_right _ _

/-- A smooth cutoff: 1 on [-1,1], 0 outside [-2,2]. -/
def chi : ContDiffBump (0:ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- A wider one. -/
def chi' : ContDiffBump (0:ℝ) := ⟨2, 3, two_pos, by norm_num⟩

theorem under_pos (t w : ℝ) : 0 < 1 + 3 * w ^ 2 + sin t / 4 * (chi' w * (w ^ 3 + w)) := by
  have h : |sin t / 4 * (chi' w * (w ^ 3 + w))| ≤ 3 / 4 * (w ^ 2 + 1) := by
    rcases le_or_gt 3 |w| with hw | hw
    · have : chi' w = 0 := chi'.zero_of_le_dist (by simpa [chi'] using hw)
      rw [this]; simp; positivity
    · have h1 : |chi' w| ≤ 1 := by rw [abs_of_nonneg chi'.nonneg]; exact chi'.le_one
      have h2 : |sin t / 4| ≤ 1 / 4 := by
        rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith [abs_sin_le_one t]
      have h3 : |w ^ 3 + w| ≤ 3 * (w ^ 2 + 1) := by
        rw [show w ^ 3 + w = w * (w ^ 2 + 1) by ring, abs_mul,
          abs_of_pos (by positivity : 0 < w ^ 2 + 1)]
        gcongr
      rw [abs_mul, abs_mul]
      calc _ ≤ 1 / 4 * (1 * (3 * (w ^ 2 + 1))) := by gcongr
        _ = _ := by ring
  have := (abs_le.mp h).1
  nlinarith [sq_nonneg w]

/-- The profile, with u = sin t/4. -/
def lens (p : ℝ × ℝ) : ℝ :=
  chi p.2 * √(1 + 3 * p.2 ^ 2 + sin p.1 / 4 * (chi' p.2 * (p.2 ^ 3 + p.2)))

theorem contDiff_lens : ContDiff ℝ ∞ lens := by
  have c1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => chi p.2 := chi.contDiff.comp contDiff_snd
  have c2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => chi' p.2 := chi'.contDiff.comp contDiff_snd
  have c3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin p.1 := contDiff_sin.comp contDiff_fst
  have c4 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 := contDiff_snd
  refine c1.mul (ContDiff.sqrt ?_ fun p => (under_pos p.1 p.2).ne')
  exact (contDiff_const.add (contDiff_const.mul (c4.pow 2))).add
    ((c3.div_const 4).mul (c2.mul ((c4.pow 3).add c4)))

theorem lens_zero (t w : ℝ) (hw : 2 ≤ |w|) : lens (t, w) = 0 := by
  have : chi w = 0 := chi.zero_of_le_dist (by simpa [chi] using hw)
  simp [lens, this]

/-- **The profile.** -/
theorem exists_lens : ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Icc (0:ℝ) (1 / 4), ∃ θ θ₁ θ₂ : ℝ → ℝ,
    (∀ w, HasDerivAt θ (θ₁ w) w) ∧ (∀ w, HasDerivAt θ₁ (θ₂ w) w) ∧
    (∀ x y, |θ₂ x - θ₂ y| ≤ C * |x - y|) ∧ (∀ w, |θ₁ w| ≤ C) ∧ (∀ w, |θ₂ w| ≤ C) ∧
    (∀ w, 2 ≤ |w| → θ w = 0) ∧ (∀ w, 2 < |w| → θ₁ w = 0 ∧ θ₂ w = 0) ∧
    (∀ w, |w| ≤ 2 → θ w ^ 2 ≤ shape u w) ∧ ∀ w, |w| ≤ 1 → θ w ^ 2 = shape u w := by
  have c0 := contDiff_lens
  have c1 := contDiff_dw c0
  have c2 := contDiff_dw c1
  have c3 := contDiff_dw c2
  have z0 : ∀ t w, 2 < |w| → lens (t, w) = 0 := fun t w h => lens_zero t w h.le
  have z1 := dw_zero c0 z0
  have z2 := dw_zero c1 z1
  have z3 := dw_zero c2 z2
  obtain ⟨C1, p1, b1⟩ := bounded_strip c1 z1
  obtain ⟨C2, p2, b2⟩ := bounded_strip c2 z2
  obtain ⟨C3, p3, b3⟩ := bounded_strip c3 z3
  refine ⟨C1 + C2 + C3 + 1, by positivity, fun u hu => ?_⟩
  set t := arcsin (4 * u) with ht
  have hs : sin t = 4 * u := sin_arcsin (by linarith [hu.1]) (by linarith [hu.2])
  have htI : t ∈ Icc (0:ℝ) 2 := ⟨arcsin_nonneg.mpr (by linarith [hu.1]), by
    have := arcsin_le_pi_div_two (4 * u); linarith [pi_lt_four]⟩
  have key (w : ℝ) (hw : |w| ≤ 2) : lens (t, w) ^ 2 = chi w ^ 2 * shape u w := by
    have h1 : chi' w = 1 := chi'.one_of_mem_closedBall (by simpa [chi'] using hw)
    rw [lens, mul_pow, Real.sq_sqrt (under_pos t w).le, h1, hs, shape]; ring
  refine ⟨fun w => lens (t, w), fun w => dw lens (t, w), fun w => dw (dw lens) (t, w),
    hasDerivAt_dw c0 t, hasDerivAt_dw c1 t, fun x y => ?_, fun w => (b1 t htI w).trans (by linarith),
    fun w => (b2 t htI w).trans (by linarith), fun w => lens_zero t w,
    fun w h => ⟨z1 t w h, z2 t w h⟩, fun w hw => ?_, fun w hw => ?_⟩
  · have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (C := C3)
      (fun w _ => (hasDerivAt_dw c2 t w).hasDerivWithinAt) (fun w _ => b3 t htI w) convex_univ
      (mem_univ y) (mem_univ x)
    refine this.trans ?_
    rw [Real.norm_eq_abs]
    gcongr; linarith
  · rw [key w hw]
    have h1 : chi w ^ 2 ≤ 1 := pow_le_one₀ chi.nonneg chi.le_one
    have h2 : 0 ≤ shape u w := by
      have := abs_le.mp hw
      have : 0 ≤ 1 + u * w := by nlinarith [hu.1, hu.2]
      rw [shape]; nlinarith [sq_nonneg w]
    exact mul_le_of_le_one_left h2 h1
  · rw [key w (by linarith)]
    have : chi w = 1 := chi.one_of_mem_closedBall (by simpa [chi] using hw)
    rw [this]; ring

end OracleCount.RegularSecond.Values
