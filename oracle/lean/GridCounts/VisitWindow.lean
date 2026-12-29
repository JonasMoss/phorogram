module
public import GridCounts.VisitCount
public import GridCounts.VisitCellMoment
public import GridCounts.VisitSlope
public import GridCounts.WindowComparison
public import GridCounts.ConeSampleLemma
import Mathlib.Tactic

/-! # Cell moments and the sample window comparison

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i) and Corollary 3.
The cell bound is uniform in the reference slope. The comparison also
uses Lemma 1, which requires a positive lower bound on its magnitude.
-/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open Asymptotics

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {T G : ℕ → ℝ} {β₀ δ : ℝ}

theorem sample_window_rms
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (h : SampleRegime T G)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    (hβ : 0 ≤ β₀) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ n in atTop, ∀ {a A B L U σ : ℝ} {r : ℕ},
      0 ≤ A → A ≤ L → U ≤ B → B ≤ 1 → L < U → PhysicalSlope A B σ f →
      windowRMS (densLaw f) n r (T n) (G n) β₀ a A B L U σ ≤ H*(G n/T n)^((1:ℝ)/5) := by
  have hc := hf.continuousOn
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc
  obtain ⟨M,hmax⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  have hl : ∀ y ∈ Icc (0:ℝ) 1, f x ≤ f y := fun _ hy => hmin hy
  have hu : ∀ y ∈ Icc (0:ℝ) 1, f y ≤ M := fun _ hy => hmax (mem_image_of_mem f hy)
  obtain ⟨D,hD,hbound⟩ := visit_slope_bound hf 0
  obtain ⟨C,hC,hcount⟩ := sample_count_second h hsmall hc (hp x hx) hl hu hD hD hβ le_rfl
  refine ⟨max 1 C,le_max_of_le_right hC,?_⟩
  filter_upwards [h.root,h.size,h.fine.eventually_ge_atTop 1,hcount,
    h.visit_mass hc (fun y hy => (hp y hy).le) hu] with n ht hg hfine hm hmass
  intro a A B L U σ r ha hL hU hb hlu hs
  have hd := hbound ha ((hL.trans_lt hlu).trans_le hU) hb (abs_nonneg σ) hs
  have hq : 1 ≤ (G n/T n)^((1:ℝ)/5) := one_le_rpow hfine (by norm_num)
  apply windowRMS_le_visitMax ht hg hL hU hd (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hq)
  intro l N hN hl hu hlen
  have hpos : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hN
  have hlt : l < l+N/G n := lt_add_of_pos_right _ (by positivity)
  obtain ⟨hi,he⟩ := hm hN (ha.trans hl) (hu.trans hb) hlen
    (hmass _ _ (ha.trans hl) hlt.le (hu.trans hb) hlen) (hd f hs _ _ hl hlt hu)
  exact ⟨hi,he.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hq)) _)⟩

theorem sample_windows
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hδ : 0 < δ) (h : SampleRegime T G)
    (hsmall : (fun n => (G n/T n)^((4:ℝ)/5)*log (G n/T n)) =o[atTop] T)
    (hβ : 0 ≤ β₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ {k : ℕ} {a R D : ℝ}
      (W : Fin k → SampleWindow n (T n) (G n) a δ R f) (b : (Fin n → ℝ) → ℝ),
      0 < R → (∀ i j, i < j → (W i).U ≤ (W j).L) →
      (∀ z, 0 ≤ b z) → Integrable b (iidLaw (densLaw f) n) →
      (∫ z, b z ∂iidLaw (densLaw f) n) ≤ D →
      ∃ err, WindowComparison W β₀ b err ∧ Integrable err (iidLaw (densLaw f) n) ∧
        (∫ z, |err z| ∂iidLaw (densLaw f) n) ≤
          K/(2*R) * (T n * (G n/T n)^((1:ℝ)/5)) + D := by
  obtain ⟨C,c,_,hc,hrate⟩ := sample_common_rate hf hp hδ
  obtain ⟨H,hH,hrms⟩ := sample_window_rms hf hp h hsmall hβ
  refine ⟨windowConstant (max 1 (2*C)) c 4 * H + 1,
    add_nonneg (mul_nonneg (windowConstant_nonneg _ _ _) hH) zero_le_one,?_⟩
  filter_upwards [hrate.windows hc h hβ,hrms] with n hw hm
  intro k a R D W b hR hsep hb hint hD
  exact hw W b hR hH hsep hb hint hD fun i =>
    hm (W i).lower (W i).left (W i).right (W i).upper (W i).ordered (W i).slope

end OracleCount.GridCone
