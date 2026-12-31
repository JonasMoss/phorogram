import StringBins.Identity
import Mathlib.Tactic

/-! # The term with the height

The bounds for a fixed h: the term with the height is at least 2h E M up to a small loss. The limit
h → 0 is in `StringBins.RateLimit`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.StringBins
open StringShare TautString
open OracleCount.Penalised.Local (Path)

variable {a b c h t x y s K δ : ℝ} {w : Path}

/-- The fall of the slope over [-h,0]. -/
def fall (h : ℝ) (w : Path) : ℝ := StringShare.slope w (-h) - StringShare.slope w 0

theorem fall_L3 (h : ℝ) : MemLp (fall h) 3 motion := (slope_at _).1.sub slope_cube
theorem fall_meas (h : ℝ) : AEMeasurable (fall h) motion := (fall_L3 h).aestronglyMeasurable.aemeasurable

theorem fall_mean (h : ℝ) : ∫ w, fall h w ∂motion = 2*h := by
  unfold fall
  rw [integral_sub ((slope_at _).1.integrable (by norm_num)) (slope_cube.integrable (by norm_num)),
    (slope_at _).2]
  ring

theorem fall_nonneg (hh : 0 ≤ h) : ∀ᵐ w ∂motion, 0 ≤ fall h w := by
  filter_upwards [motion_tame, zero_free, free_at (-h)] with w h1 h2 h3
  exact sub_nonneg.2 (slope_anti h1 h3 h2 (by linarith))

theorem fall_le (h1 : h ≤ 1) : ∀ᵐ w ∂motion, fall h w ≤ fall 1 w := by
  filter_upwards [motion_tame, free_at (-1), free_at (-h)] with w a b c
  exact sub_le_sub_right (slope_anti a b c (by linarith)) _

/-- If the slope falls, then the height at 0 is small. -/
theorem height_small (hh : 0 < h) : ∀ᵐ w ∂motion, fall h w ≠ 0 →
    hull w 0 ≤ √h * move (stretch h w) + h*|StringShare.slope w 0| := by
  filter_upwards [motion_tame, zero_free, motion_zero] with w h1 h2 h3 h4
  obtain ⟨a1, a2, -⟩ := line_above h1 h2
  have ha : -h ≤ lft w 0 := by
    by_contra hn
    obtain ⟨e1, e2⟩ := same_bin h1 (not_le.1 hn) (show -h < rgt w 0 by linarith)
    exact h4 (by unfold fall StringShare.slope; rw [e1, e2, sub_self])
  have h5 := (le_abs_self _).trans (move_scale hh h3 ha a1.le)
  have h6 : StringShare.slope w 0 * (0 - lft w 0) ≤ h*|StringShare.slope w 0| := by
    rw [zero_sub]
    calc _ ≤ |StringShare.slope w 0| * (-lft w 0) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ |StringShare.slope w 0| * h := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = _ := mul_comm _ _
  unfold hull V
  nlinarith [sq_nonneg (lft w 0)]

/-- The points where the slope does not fall and is not cut. -/
def calm (h K : ℝ) (w : Path) : ℝ :=
  if fall h w = 0 ∧ |StringShare.slope w 0| ≤ K - 2*h then 1 else 0

theorem calm_mem (h K : ℝ) (w : Path) : 0 ≤ calm h K w ∧ calm h K w ≤ 1 := by
  unfold calm; split_ifs <;> norm_num

theorem calm_meas (h K : ℝ) : AEMeasurable (calm h K) motion := by
  have h1 : Measurable fun p : ℝ × ℝ => if p.1 = 0 ∧ |p.2| ≤ K - 2*h then (1:ℝ) else 0 := by
    refine Measurable.ite ((measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const))
      measurable_const measurable_const
  exact h1.comp_aemeasurable ((fall_meas h).prodMk slope_meas)

/-- The rest of the bound. -/
def loss (h δ : ℝ) (w : Path) : ℝ :=
  δ*fall h w + √h^3/δ^2*(fall 1 w^2 + move (stretch h w)^6) + h*(fall h w*|StringShare.slope w 0|)

theorem height_term (hh : 0 < h) (h1 : h ≤ 1) (hδ : 0 < δ) : ∀ᵐ w ∂motion,
    2*h*(hull w 0 * calm h K w) - loss h δ w ≤ hull w 0 * (clip K (StringShare.slope w 0) -
      clip K (StringShare.slope w (-h) - 2*h)) := by
  filter_upwards [height_small hh, fall_nonneg hh.le, fall_le h1, motion_tame, motion_zero]
    with w a1 a2 a3 a4 a5
  have hM : 0 ≤ hull w 0 := by
    have := hull_ge a4 0
    have h6 : V w 0 = 0 := by simp [V, a5]
    linarith
  set s := StringShare.slope w 0
  set J := fall h w
  set m := move (stretch h w)
  have hm : 0 ≤ m := move_nonneg _
  have hr : 0 ≤ √h := Real.sqrt_nonneg h
  have e : StringShare.slope w (-h) - 2*h = s + (J - 2*h) := by simp only [J, fall, s]; ring
  have hl : 0 ≤ loss h δ w := by
    unfold loss
    have := sq_nonneg (fall 1 w)
    positivity
  rw [e]
  by_cases hJ : J = 0
  · have hmono := clip_mono K (show s + (J-2*h) ≤ s by rw [hJ]; linarith)
    by_cases hs : |s| ≤ K - 2*h
    · have h2 : calm h K w = 1 := ite_eq_left ⟨hJ, hs⟩
      have h3 := abs_le.1 hs
      rw [h2, hJ, clip_eq (abs_le.2 ⟨by linarith, by linarith⟩),
        clip_eq (abs_le.2 ⟨by linarith, by linarith⟩)]
      linarith
    · have h2 : calm h K w = 0 := ite_eq_right fun h => hs h.2
      rw [h2]
      have := mul_nonneg hM (sub_nonneg.2 hmono)
      linarith
  · have h2 : calm h K w = 0 := ite_eq_right fun h => hJ h.1
    have h3 : clip K (s + (J-2*h)) - clip K s ≤ J := by
      rcases le_total s (s+(J-2*h)) with h4 | h4
      · linarith [clip_sub K h4]
      · linarith [clip_mono K h4]
    have h5 := mul_le_mul_of_nonneg_left h3 hM
    have h6 := mul_le_mul_of_nonneg_right (a1 hJ) a2
    -- the move
    have h7 : J*(√h*m) ≤ δ*J + √h^3/δ^2*(fall 1 w^2 + m^6) := by
      set T := √h*m
      have hT : 0 ≤ T := by positivity
      have b1 : T ≤ δ + T^3/δ^2 := by
        rcases le_total T δ with h | h
        · have : 0 ≤ T^3/δ^2 := by positivity
          linarith
        · have : T ≤ T^3/δ^2 := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h 2) hT]
          linarith
      have b2 : J*m^3 ≤ fall 1 w^2 + m^6 := by
        have : J^2 ≤ fall 1 w^2 := pow_le_pow_left₀ a2 a3 2
        nlinarith [sq_nonneg (J - m^3), sq_nonneg J, sq_nonneg (m^3)]
      have b3 : J*(T^3/δ^2) = √h^3/δ^2*(J*m^3) := by simp only [T]; ring
      have b4 := mul_le_mul_of_nonneg_left b1 a2
      have b5 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ √h^3/δ^2 by positivity)
      rw [mul_add, b3] at b4
      linarith
    rw [h2]
    unfold loss
    linarith

theorem loss_int (hh : 0 < h) (δ : ℝ) : Integrable (loss h δ) motion ∧
    ∫ w, loss h δ w ∂motion = 2*δ*h + √h^3/δ^2*(∫ w, fall 1 w^2 ∂motion + ∫ w, move w^6 ∂motion) +
      h*∫ w, fall h w*|StringShare.slope w 0| ∂motion := by
  have i1 : Integrable (fun w => δ*fall h w) motion := ((fall_L3 h).integrable (by norm_num)).const_mul δ
  have i2 : Integrable (fun w => fall 1 w^2) motion :=
    ((fall_L3 1).mono_exponent (show (2:ℝ≥0∞) ≤ 3 by norm_num)).integrable_sq
  have i3 := (move_law hh 6).1
  have i23 : Integrable (fun w => fall 1 w^2 + move (stretch h w)^6) motion := i2.add i3
  have i4 : Integrable (fun w => fall h w*|StringShare.slope w 0|) motion :=
    ((fall_L3 h).mono_exponent (show (2:ℝ≥0∞) ≤ 3 by norm_num)).integrable_mul slope_L2.abs
  have i5 : Integrable (fun w => δ*fall h w + √h^3/δ^2*(fall 1 w^2 + move (stretch h w)^6)) motion :=
    i1.add (i23.const_mul _)
  refine ⟨i5.add (i4.const_mul h), ?_⟩
  unfold loss
  rw [integral_add i5 (i4.const_mul h), integral_add i1 (i23.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_add i2 i3, (move_law hh 6).2, fall_mean]
  ring

end OracleCount.StringBins
