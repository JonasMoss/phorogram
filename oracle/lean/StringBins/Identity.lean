import StringBins.Tools
import Mathlib.Tactic

/-! # The slope at 0 times the increment of the path

Let s(x) be the slope of the majorant of w(t) - t² at x, and M its height above the path at 0. The
increment w(h) - w(0) is the integral of s over [0,h], plus h², minus the change of the height. By
stationarity (`clip_identity`), E g(s(0)) (w(h)-w(0)) is the sum of E g(s(0)) ∫₀ʰ s, of
E M (g(s(0)) - g(s(-h)-2h)) and of h² E g(s(0)). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.StringBins
open StringShare
open OracleCount.Penalised.Local (Path)

variable {a b c h t x y s K : ℝ} {w : Path}

/-- The slope cut at K and -K. -/
def clip (K s : ℝ) : ℝ := max (-K) (min s K)

theorem clip_meas (K : ℝ) : Measurable (clip K) := by unfold clip; fun_prop

theorem clip_mono (K : ℝ) (h : t ≤ s) : clip K t ≤ clip K s :=
  max_le_max le_rfl (min_le_min h le_rfl)

theorem clip_sub (K : ℝ) (h : t ≤ s) : clip K s - clip K t ≤ s - t := by
  unfold clip
  rcases max_cases (-K) (min s K) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases max_cases (-K) (min t K) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases min_cases s K with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rcases min_cases t K with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> linarith

theorem clip_eq (h : |s| ≤ K) : clip K s = s := by
  have := abs_le.1 h
  rw [clip, min_eq_left this.2, max_eq_right this.1]

theorem clip_le (hK : 0 ≤ K) (s : ℝ) : |clip K s| ≤ |s| ∧ |clip K s| ≤ K := by
  have h0 : clip K 0 = 0 := clip_eq (by simpa using hK)
  constructor
  · rcases le_total 0 s with h | h
    · have h1 := clip_mono K h
      have h2 := clip_sub K h
      rw [h0] at h1 h2
      rw [abs_of_nonneg h, abs_of_nonneg h1]; linarith
    · have h1 := clip_mono K h
      have h2 := clip_sub K h
      rw [h0] at h1 h2
      rw [abs_of_nonpos h, abs_of_nonpos h1]; linarith
  · exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- The increment in terms of the majorant. -/
theorem inc_eq (hh : 0 ≤ h) : ∀ᵐ w ∂motion, inc 0 h w =
    (∫ x in (0:ℝ)..h, StringShare.slope w x) - hull (see h w) 0 + hull w 0 + h^2 := by
  filter_upwards [motion_tame, not_touch, motion_zero] with w h1 h2 h3
  rw [(hull_ftc h1 h2 hh).2, see_hull h1 h]
  unfold inc V; rw [h3]; ring

/-- The slope at 0 seen from h. -/
theorem slope_back (h : ℝ) : ∀ᵐ w ∂motion,
    StringShare.slope w 0 = StringShare.slope (see h w) (-h) - 2*h := by
  filter_upwards [(see_law h).quasiMeasurePreserving.ae (slope_see (-h)), motion_zero] with w h1 h2
  have e : see (-h) (see h w) = w := by
    ext s
    change w (h + (-h+s)) - w h - (w (h + -h) - w h) = w s
    rw [add_neg_cancel, h2, show h + (-h+s) = s by ring]; ring
  rw [h1, e]; ring

theorem clip_int (hK : 0 ≤ K) {f : Path → ℝ} (hf : AEMeasurable f motion) :
    MemLp (fun w => clip K (f w)) ⊤ motion := by
  refine memLp_top_of_bound ((clip_meas K).comp_aemeasurable hf).aestronglyMeasurable K
    (ae_of_all _ fun w => (clip_le hK _).2)

theorem clip_mul (hK : 0 ≤ K) {f g : Path → ℝ} (hf : AEMeasurable f motion) (hg : Integrable g motion) :
    Integrable (fun w => clip K (f w) * g w) motion :=
  hg.bdd_mul ((clip_meas K).comp_aemeasurable hf).aestronglyMeasurable
    (ae_of_all _ fun w => (clip_le hK _).2)

theorem see_int {f : Path → ℝ} (hf : Integrable f motion) (x : ℝ) :
    Integrable (fun w => f (see x w)) motion := (see_law x).integrable_comp_of_integrable hf

/-- The integral of the slope is an integrable function of the path. -/
theorem area_int (hh : 0 ≤ h) :
    Integrable (fun w => ∫ x in (0:ℝ)..h, StringShare.slope w x) motion := by
  have h1 := ((((inc_L2 0 h).integrable one_le_two).add (see_int height_int h)).sub height_int).sub
    (integrable_const (h^2))
  refine h1.congr ((inc_eq hh).mono fun w hw => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [hw]; ring

theorem clip_identity (hh : 0 ≤ h) (hK : 0 ≤ K) :
    ∫ w, clip K (StringShare.slope w 0) * inc 0 h w ∂motion =
      ∫ w, clip K (StringShare.slope w 0) * (∫ x in (0:ℝ)..h, StringShare.slope w x) ∂motion +
      ∫ w, hull w 0 * (clip K (StringShare.slope w 0) -
        clip K (StringShare.slope w (-h) - 2*h)) ∂motion +
      h^2 * ∫ w, clip K (StringShare.slope w 0) ∂motion := by
  have m0 := slope_meas
  have mh : AEMeasurable (fun w => StringShare.slope w (-h) - 2*h) motion :=
    (slope_at (-h)).1.aestronglyMeasurable.aemeasurable.sub_const _
  let G : Path → ℝ := fun w => clip K (StringShare.slope w (-h) - 2*h) * hull w 0
  have iG : Integrable G motion := clip_mul hK mh height_int
  have i1 := clip_mul hK m0 (area_int hh)
  have i2 := clip_mul hK m0 height_int
  have i3 := clip_mul hK m0 (integrable_const (h^2))
  have iG' : Integrable (fun w => G (see h w)) motion := see_int iG h
  have e1 : ∫ w, clip K (StringShare.slope w 0) * inc 0 h w ∂motion =
      ∫ w, ((clip K (StringShare.slope w 0) * (∫ x in (0:ℝ)..h, StringShare.slope w x) - G (see h w)) +
        clip K (StringShare.slope w 0) * hull w 0 + clip K (StringShare.slope w 0) * h^2) ∂motion := by
    refine integral_congr_ae ?_
    filter_upwards [inc_eq hh, slope_back h] with w h1 h2
    have e2 : G (see h w) = clip K (StringShare.slope w 0) * hull (see h w) 0 := by
      simp only [G]; rw [← h2]
    rw [e2, h1]; ring
  have a1 : Integrable (fun w => clip K (StringShare.slope w 0) *
      (∫ x in (0:ℝ)..h, StringShare.slope w x) - G (see h w)) motion := i1.sub iG'
  have a2 : Integrable (fun w => (clip K (StringShare.slope w 0) *
      (∫ x in (0:ℝ)..h, StringShare.slope w x) - G (see h w)) +
        clip K (StringShare.slope w 0) * hull w 0) motion := a1.add i2
  have e3 : ∫ w, hull w 0 * (clip K (StringShare.slope w 0) -
      clip K (StringShare.slope w (-h) - 2*h)) ∂motion =
      ∫ w, clip K (StringShare.slope w 0) * hull w 0 ∂motion - ∫ w, G w ∂motion := by
    rw [← integral_sub i2 iG]
    exact integral_congr_ae (ae_of_all _ fun w => by simp only [G]; ring)
  rw [e1, integral_add a2 i3, integral_add a1 i2, integral_sub i1 iG', mean_see iG.aemeasurable h, e3,
    integral_mul_const]
  ring

end OracleCount.StringBins
