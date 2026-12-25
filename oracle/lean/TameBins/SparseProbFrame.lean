module

public import TameBins.SparseInterface
public import TameBins.NearGlobal
import Mathlib.Tactic

/-!
# The sparse law, probability: the places of the observations

`place f n r₀` maps a far region onto `(0, Y)`, and there the image law has the mass `|I| / n` on
each Borel set `I` (P0 of the note). So everything can be proved for a sample from the image law.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sparse
open OracleCount
open TameBins.Exhaust (seg)

namespace Prob

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {δ z r₀ Y : ℝ} {r₁ : EReal}

/-- On `(0, Y)` the law `ν` has the mass `|I| / n`. -/
def Spread (ν : Measure ℝ) (n : ℕ) (Y : ℝ) : Prop :=
  ∀ I ⊆ Ioo 0 Y, MeasurableSet I → (n : ℝ≥0∞) * ν I = volume I

/-- The observations in `(0, Y)`. -/
def pts (Y : ℝ) (Z : Fin n → ℝ) : Set ℝ := range Z ∩ Ioo 0 Y

theorem place_eq (hf : Density f) (x : ℝ) :
    place f n r₀ x = n * cdf (tailLaw f) x - n * cdf (tailLaw f) r₀ := by
  rw [place, ← hf.cdf_diff]; ring

theorem place_cont (hf : Density f) : Continuous (place f n r₀) := by
  have h := hf.cdf_cont
  have : place f n r₀ = fun x => n * cdf (tailLaw f) x - n * cdf (tailLaw f) r₀ :=
    funext fun x => place_eq hf x
  rw [this]; fun_prop

theorem place_mono (hf : Density f) : Monotone (place f n r₀) := fun a b hab => by
  rw [place_eq hf, place_eq hf]
  have := mul_le_mul_of_nonneg_left (monotone_cdf (tailLaw f) hab) n.cast_nonneg
  linarith

theorem place_self : place f n r₀ r₀ = 0 := by simp [place]

/-- The mass between two places of the region is positive. -/
theorem place_lt (h : Frame f D n δ z r₀ r₁ Y) {a b : ℝ} (ha : r₀ ≤ a) (hab : a < b)
    (hb : (b : EReal) ≤ r₁) : place f n r₀ a < place f n r₀ b := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.one_le
  have hi := h.density.integrable
  have h1 : 0 < ∫ t in a..b, f t := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hi.intervalIntegrable
      (fun x hx => h.pos x ⟨?_, ?_⟩) hab
    · exact EReal.coe_lt_coe_iff.2 (ha.trans_lt hx.1)
    · exact (EReal.coe_lt_coe_iff.2 hx.2).trans_le hb
  rw [← h.density.cdf_diff] at h1
  rw [place_eq h.density, place_eq h.density]
  nlinarith

/-- No place in the region reaches `Y`, and every place to the right of it does. -/
theorem place_top (h : Frame f D n δ z r₀ r₁ Y) (x : ℝ) :
    ((x : EReal) < r₁ → place f n r₀ x < Y) ∧ (r₁ ≤ (x : EReal) → Y ≤ place f n r₀ x) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast h.one_le
  have hi := h.density.integrable
  induction r₁ using EReal.rec with
  | bot => exact absurd h.lt (by simp)
  | coe r =>
    have hY : Y = place f n r₀ r := by
      have h1 : r₀ ≤ r := (EReal.coe_lt_coe_iff.1 h.lt).le
      have h2 : seg r₀ r = Ioo r₀ r := by
        ext x; simp [seg]
      rw [h.total, place, h2, ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le h1]
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases le_total r₀ x with h1 | h1
      · rw [hY]; exact place_lt h h1 (EReal.coe_lt_coe_iff.1 hx) le_rfl
      · rw [hY]
        exact (place_mono h.density h1).trans_lt
          (place_lt h le_rfl (EReal.coe_lt_coe_iff.1 h.lt) le_rfl)
    · rw [hY]; exact place_mono h.density (EReal.coe_le_coe_iff.1 hx)
  | top =>
    refine ⟨fun _ => ?_, fun hx => absurd hx (by simp)⟩
    have h2 : seg r₀ ⊤ = Ioi r₀ := by ext x; simp [seg]
    have h3 : place f n r₀ (max x r₀) < place f n r₀ (max x r₀ + 1) :=
      place_lt h (le_max_right _ _) (by linarith) le_top
    refine (place_mono h.density (le_max_left x r₀)).trans_lt (h3.trans_le ?_)
    rw [h.total, place, h2,
      intervalIntegral.integral_of_le ((le_max_right x r₀).trans (by linarith))]
    refine mul_le_mul_of_nonneg_left ?_ hn.le
    exact setIntegral_mono_set hi.integrableOn (ae_of_all _ fun t => h.density.nonneg t)
      (ae_of_all _ fun t ht => ht.1)

/-- The region is the preimage of `(0, Y)`. -/
theorem place_mem (h : Frame f D n δ z r₀ r₁ Y) (x : ℝ) :
    place f n r₀ x ∈ Ioo 0 Y ↔ x ∈ seg r₀ r₁ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨EReal.coe_lt_coe_iff.2 (not_le.1 fun h3 => ?_), not_le.1 fun h3 => ?_⟩
    · have h4 := place_mono (n := n) (r₀ := r₀) h.density h3
      rw [place_self] at h4; exact absurd h1 (not_lt.2 h4)
    · exact absurd ((place_top h x).2 h3) (not_le.2 h2)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, (place_top h x).1 h2⟩
    have := place_lt h le_rfl (EReal.coe_lt_coe_iff.1 h1) h2.le
    rwa [place_self] at this

theorem marks_eq (h : Frame f D n δ z r₀ r₁ Y) (X : Fin n → ℝ) :
    marks f r₀ r₁ X = pts Y fun i => place f n r₀ (X i) := by
  have h1 : seg r₀ r₁ = place f n r₀ ⁻¹' Ioo 0 Y := by ext x; exact (place_mem h x).symm
  rw [marks, h1, image_inter_preimage, pts, ← range_comp]; rfl

/-- **P0.** The mass of a set of places. -/
theorem spread (h : Frame f D n δ z r₀ r₁ Y) :
    Spread ((tailLaw f).map (place f n r₀)) n Y := by
  intro I hI hIm
  have hf := h.density
  have := hf.tail
  have hn : (0 : ℝ≥0) < n := by exact_mod_cast h.one_le
  have hs : NullSingletonClass (tailLaw f) := ⟨fun x => by
    rw [tailLaw]; exact withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩
  obtain ⟨h1, h2⟩ := Greedy.map_scaled_cdf hn (tailLaw f)
  have hG : (fun x => ((n : ℝ≥0) : ℝ) * CLT.lawTime (tailLaw f) x) =
      fun x => n * cdf (tailLaw f) x := by
    funext x; simp [CLT.lawTime, cdf_eq_real]
  rw [hG] at h1 h2
  set a := n * cdf (tailLaw f) r₀ with ha
  have ha0 : 0 ≤ a := mul_nonneg n.cast_nonneg (cdf_nonneg _ _)
  have haY : ∀ v ∈ Ioo 0 Y, v + a ≤ n := by
    intro v hv
    have hd : Disjoint (Iic r₀) (seg r₀ r₁) := Set.disjoint_left.2 fun x hx h3 =>
      absurd (EReal.coe_lt_coe_iff.1 h3.1) (not_lt.2 hx)
    have h3 := measureReal_union (μ := tailLaw f) hd (Exhaust.measurableSet_seg r₀ r₁)
    have h4 : (tailLaw f).real (Iic r₀ ∪ seg r₀ r₁) ≤ 1 := measureReal_le_one
    rw [h3, hf.real_eq (Exhaust.measurableSet_seg r₀ r₁), ← cdf_eq_real] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 n.cast_nonneg
    rw [mul_add, ← h.total] at h5
    linarith [hv.2]
  have e1 : (tailLaw f).map (place f n r₀) I =
      (tailLaw f).map (fun x => n * cdf (tailLaw f) x) ((· - a) ⁻¹' I) := by
    rw [Measure.map_apply (place_cont hf).measurable hIm,
      Measure.map_apply h1 (measurable_sub_const a hIm)]
    congr 1; ext x; simp [place_eq hf, ha]
  have e2 : (· - a) ⁻¹' I ∩ Ioc 0 (n : ℝ) = (· - a) ⁻¹' I := by
    refine inter_eq_left.2 fun x hx => ?_
    have h3 := hI hx
    exact ⟨by linarith [h3.1], by have := haY _ h3; linarith⟩
  rw [e1, h2, Greedy.unif, smul_apply, Measure.restrict_apply (measurable_sub_const a hIm)]
  simp only [NNReal.coe_natCast, e2, smul_eq_mul, ENNReal.coe_natCast]
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by simpa using hn.ne') (by simp), one_mul]
  simp only [sub_eq_add_neg]
  exact measure_preimage_add_right _ _ _

end Prob
end TameBins.Sparse
