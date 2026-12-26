module

public import RegularSecond.Values.Lens

/-! # Profiles of the two lenses

$T(w)=3w^2+εw^3+16(1+εw)$. The squares of the profiles are $8-(T(u)-T(0))$ and $8+2(T(v/2)-T(0))$.
Their sum is at most T(v-u), with equality at v = 2u, because T is convex. -/

open Set Filter Real
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineValues
open Values (dw contDiff_dw hasDerivAt_dw dw_zero bounded_strip)

/-- The scaled risk. -/
def gap (e w : ℝ) : ℝ := 3 * w ^ 2 + e * w ^ 3 + 16 * (1 + e * w)

/-- The squares of the two profiles. -/
def sqA (e u : ℝ) : ℝ := 8 - 3 * u ^ 2 - e * (u ^ 3 + 16 * u)
def sqB (e v : ℝ) : ℝ := 8 + 3 / 2 * v ^ 2 + e * (v ^ 3 / 4 + 16 * v)

theorem sq_add (e w : ℝ) : sqA e w + sqB e (2 * w) = gap e w := by rw [sqA, sqB, gap]; ring

/-- **Convexity.** -/
theorem sq_add_le {e u v : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hv : |v| ≤ 1) :
    sqA e u + sqB e v ≤ gap e (v - u) := by
  have h : gap e (v - u) - (sqA e u + sqB e v) = 3 / 4 * ((2 * u - v) ^ 2 * (2 + e * v)) := by
    rw [sqA, sqB, gap]; ring
  have : 0 ≤ 2 + e * v := by nlinarith [(abs_le.mp hv).1]
  have : 0 ≤ (2 * u - v) ^ 2 * (2 + e * v) := by positivity
  linarith

theorem sqA_le {e u : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1 / 36) (hu : |u| ≤ 1) : 0 ≤ sqA e u ∧ sqA e u ≤ 9 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hu
  have h3 : u ^ 2 ≤ 1 := by nlinarith
  have h4 : |u ^ 3 + 16 * u| ≤ 17 := by rw [abs_le]; constructor <;> nlinarith
  obtain ⟨h5, h6⟩ := abs_le.mp h4
  rw [sqA]; constructor <;> nlinarith

theorem sqB_le {e v : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1 / 36) (hu : |v| ≤ 1) :
    0 ≤ sqB e v ∧ sqB e v ≤ 11 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hu
  have h3 : v ^ 2 ≤ 1 := by nlinarith
  have h4 : |v ^ 3 / 4 + 16 * v| ≤ 17 := by rw [abs_le]; constructor <;> nlinarith
  obtain ⟨h5, h6⟩ := abs_le.mp h4
  rw [sqB]; constructor <;> nlinarith

/-- 1 on [-1/2,1/2], 0 outside [-1,1]. -/
def chi : ContDiffBump (0:ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- 1 on [-1,1], 0 outside [-5/4,5/4]. -/
def chi' : ContDiffBump (0:ℝ) := ⟨1, 5 / 4, by norm_num, by norm_num⟩

theorem chi'_one {w : ℝ} (hw : |w| ≤ 1) : chi' w = 1 :=
  chi'.one_of_mem_closedBall (by simpa [chi'] using hw)

/-- Everything about a profile with square $χ^2q$. -/
structure Prof (C : ℝ) (q θ θ₁ θ₂ : ℝ → ℝ) : Prop where
  d1 : ∀ w, HasDerivAt θ (θ₁ w) w
  d2 : ∀ w, HasDerivAt θ₁ (θ₂ w) w
  lip : ∀ x y, |θ₂ x - θ₂ y| ≤ C * |x - y|
  b1 : ∀ w, |θ₁ w| ≤ C
  b2 : ∀ w, |θ₂ w| ≤ C
  z : ∀ w, 1 ≤ |w| → θ w = 0
  z1 : ∀ w, 1 < |w| → θ₁ w = 0 ∧ θ₂ w = 0
  sq : ∀ w, |w| ≤ 1 → θ w ^ 2 = chi w ^ 2 * q w

/-- The profile exists, with bounds that do not depend on the parameter e = sin t/36. -/
theorem exists_prof (α : ℝ) (Q : ℝ → ℝ) (hQ : ContDiff ℝ ∞ Q)
    (hpos : ∀ t w : ℝ, 0 < 8 + chi' w * (α * w ^ 2 + sin t / 36 * Q w)) :
    ∃ C : ℝ, 0 < C ∧ ∀ e ∈ Icc (0:ℝ) (1 / 36), ∃ θ θ₁ θ₂ : ℝ → ℝ,
      Prof C (fun w => 8 + α * w ^ 2 + e * Q w) θ θ₁ θ₂ := by
  let F : ℝ × ℝ → ℝ := fun p =>
    chi p.2 * √(8 + chi' p.2 * (α * p.2 ^ 2 + sin p.1 / 36 * Q p.2))
  have c0 : ContDiff ℝ ∞ F := by
    have c1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => chi p.2 := chi.contDiff.comp contDiff_snd
    have c2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => chi' p.2 := chi'.contDiff.comp contDiff_snd
    have c3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin p.1 := contDiff_sin.comp contDiff_fst
    have c4 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 := contDiff_snd
    refine c1.mul (ContDiff.sqrt ?_ fun p => (hpos p.1 p.2).ne')
    exact contDiff_const.add (c2.mul ((contDiff_const.mul (c4.pow 2)).add
      ((c3.div_const 36).mul (hQ.comp c4))))
  have hz (t w : ℝ) (hw : 1 ≤ |w|) : F (t, w) = 0 := by
    have : chi w = 0 := chi.zero_of_le_dist (by simpa [chi] using hw)
    simp [F, this]
  have far {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (h : ∀ t w, 1 < |w| → G (t, w) = 0) :
      ∀ t w, 1 < |w| → dw G (t, w) = 0 := by
    intro t w hw
    refine (hasDerivAt_dw hG t w).unique ((hasDerivAt_const w (0:ℝ)).congr_of_eventuallyEq ?_)
    have : {w : ℝ | 1 < |w|} ∈ 𝓝 w := (isOpen_lt continuous_const continuous_abs).mem_nhds hw
    filter_upwards [this] with v hv using h t v hv
  have c1 := contDiff_dw c0
  have c2 := contDiff_dw c1
  have c3 := contDiff_dw c2
  have z1 := far c0 fun t w h => hz t w h.le
  have z2 := far c1 z1
  have z3 := far c2 z2
  obtain ⟨C1, p1, b1⟩ := bounded_strip c1 fun t w h => z1 t w (by linarith)
  obtain ⟨C2, p2, b2⟩ := bounded_strip c2 fun t w h => z2 t w (by linarith)
  obtain ⟨C3, p3, b3⟩ := bounded_strip c3 fun t w h => z3 t w (by linarith)
  refine ⟨C1 + C2 + C3 + 1, by positivity, fun e he => ?_⟩
  set t := arcsin (36 * e) with ht
  have hs : sin t = 36 * e := sin_arcsin (by linarith [he.1]) (by linarith [he.2])
  have htI : t ∈ Icc (0:ℝ) 2 := ⟨arcsin_nonneg.mpr (by linarith [he.1]), by
    have := arcsin_le_pi_div_two (36 * e); linarith [pi_lt_four]⟩
  refine ⟨fun w => F (t, w), fun w => dw F (t, w), fun w => dw (dw F) (t, w),
    hasDerivAt_dw c0 t, hasDerivAt_dw c1 t, fun x y => ?_, fun w => (b1 t htI w).trans (by linarith),
    fun w => (b2 t htI w).trans (by linarith), fun w => hz t w,
    fun w h => ⟨z1 t w h, z2 t w h⟩, fun w hw => ?_⟩
  · have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (C := C3)
      (fun w _ => (hasDerivAt_dw c2 t w).hasDerivWithinAt) (fun w _ => b3 t htI w) convex_univ
      (mem_univ y) (mem_univ x)
    refine this.trans ?_
    rw [Real.norm_eq_abs]
    gcongr; linarith
  · simp only [F]
    rw [mul_pow, Real.sq_sqrt (hpos t w).le, chi'_one hw, hs]; ring

theorem Prof.le {C : ℝ} {q θ θ₁ θ₂ : ℝ → ℝ} (H : Prof C q θ θ₁ θ₂) {w : ℝ} (hw : |w| ≤ 1)
    (hq : 0 ≤ q w) : θ w ^ 2 ≤ q w := by
  rw [H.sq w hw]
  exact mul_le_of_le_one_left hq (pow_le_one₀ chi.nonneg chi.le_one)

theorem Prof.eq {C : ℝ} {q θ θ₁ θ₂ : ℝ → ℝ} (H : Prof C q θ θ₁ θ₂) {w : ℝ} (hw : |w| ≤ 1 / 2) :
    θ w ^ 2 = q w := by
  have : chi w = 1 := chi.one_of_mem_closedBall (by simpa [chi] using hw)
  rw [H.sq w (by linarith), this]; ring

theorem prof_pos {α w s y : ℝ} (hα : -3 ≤ α) (hs : |s| ≤ 1 / 36) (hy : |w| ≤ 5 / 4 → |y| ≤ 36) :
    0 < 8 + chi' w * (α * w ^ 2 + s * y) := by
  rcases le_or_gt (5 / 4) |w| with h | h
  · have : chi' w = 0 := chi'.zero_of_le_dist (by simpa [chi'] using h)
    rw [this]; norm_num
  · have h0 : 0 ≤ chi' w := chi'.nonneg
    have h1 : chi' w ≤ 1 := chi'.le_one
    have h2 : |s * y| ≤ 1 := by
      rw [abs_mul]
      calc _ ≤ 1 / 36 * (36:ℝ) := by gcongr; exact hy h.le
        _ = 1 := by norm_num
    have h3 : w ^ 2 ≤ 25 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
    have h4 : -6 ≤ α * w ^ 2 + s * y := by nlinarith [(abs_le.mp h2).1, sq_nonneg w]
    nlinarith

theorem exists_two : ∃ C : ℝ, 0 < C ∧ ∀ e ∈ Icc (0:ℝ) (1 / 36), ∃ θ θ₁ θ₂ η η₁ η₂ : ℝ → ℝ,
    Prof C (sqA e) θ θ₁ θ₂ ∧ Prof C (sqB e) η η₁ η₂ := by
  have hs (t : ℝ) : |sin t / 36| ≤ 1 / 36 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 36)]; gcongr; exact abs_sin_le_one t
  have hw3 {w : ℝ} (h : |w| ≤ 5 / 4) : |w| ^ 3 ≤ 2 := by
    calc _ ≤ (5 / 4 : ℝ) ^ 3 := by gcongr
      _ ≤ 2 := by norm_num
  obtain ⟨C, hC, h1⟩ := exists_prof (-3) (fun u => -(u ^ 3 + 16 * u)) (by fun_prop) fun t w =>
    prof_pos le_rfl (hs t) fun h => by
      rw [abs_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]; linarith [hw3 h]
  obtain ⟨D, hD, h2⟩ := exists_prof (3 / 2) (fun v => v ^ 3 / 4 + 16 * v) (by fun_prop) fun t w =>
    prof_pos (by norm_num) (hs t) fun h => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_pow, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16),
        abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith [hw3 h]
  refine ⟨C + D, by positivity, fun e he => ?_⟩
  obtain ⟨θ, θ₁, θ₂, H⟩ := h1 e he
  obtain ⟨η, η₁, η₂, K⟩ := h2 e he
  refine ⟨θ, θ₁, θ₂, η, η₁, η₂, ⟨H.d1, H.d2, fun x y => (H.lip x y).trans (by gcongr; linarith),
    fun w => (H.b1 w).trans (by linarith), fun w => (H.b2 w).trans (by linarith), H.z, H.z1,
    fun w hw => ?_⟩, ⟨K.d1, K.d2, fun x y => (K.lip x y).trans (by gcongr; linarith),
    fun w => (K.b1 w).trans (by linarith), fun w => (K.b2 w).trans (by linarith), K.z, K.z1,
    fun w hw => ?_⟩⟩
  · rw [H.sq w hw, sqA]; ring
  · rw [K.sq w hw, sqB]

end OracleCount.RegularSecond.LineValues
