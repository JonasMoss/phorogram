module

public import PseudoRegular.PairSaving
import HaarRisk.Normal
import Mathlib.Tactic

/-! A clipped Haar contrast detects a gain uniformly over pairs in a positive patch. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk HaarRisk

private theorem cap_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hm : Measurable Y) (hn : ∀ w, 0 ≤ Y w)
    {C : ℝ} (hc : 0 ≤ C) : Integrable (fun w => min C (Y w)) P := by
  apply Integrable.of_bound (by fun_prop) C
  exact ae_of_all _ fun w => by
    rw [Real.norm_of_nonneg (le_min hc (hn w))]
    exact min_le_left _ _

private theorem cap_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hm : Measurable Y) (hn : ∀ w, 0 ≤ Y w)
    {C : ℝ} (hc : 0 ≤ C) :
    (∫ w, min (C+1) (Y w) ∂P) - (∫ w, min C (Y w) ∂P) ≤ P.real {w | C ≤ Y w} := by
  have hi := cap_int (P := P) hm hn (show 0 ≤ C+1 by positivity)
  have hj := cap_int (P := P) hm hn hc
  have hs : MeasurableSet {w | C ≤ Y w} := measurableSet_le measurable_const hm
  rw [← integral_sub hi hj]
  have he := integral_indicator_const (μ := P) (1:ℝ) hs
  rw [smul_eq_mul,mul_one] at he
  refine (integral_mono (hi.sub hj) ((integrable_const _).indicator hs) ?_).trans_eq he
  intro w
  simp only [Pi.sub_apply]
  by_cases hw : C ≤ Y w
  · rw [indicator_of_mem (show w ∈ {w | C ≤ Y w} from hw),min_eq_left hw]
    linarith [min_le_left (C+1) (Y w)]
  · rw [indicator_of_notMem (show w ∉ {w | C ≤ Y w} from hw),
      min_eq_right (by linarith : Y w ≤ C+1),min_eq_right (not_le.mp hw).le,sub_self]

private theorem cap_lower {C d y : ℝ} (hc : 0 < C) (hd : 0 < d) (hy : d ≤ y) :
    (gaussianReal 0 1).real (Ioi √((C+1)/d)) ≤
    (∫ z, min (C+1) (y*z^2) ∂gaussianReal 0 1) -
    (∫ z, min C (y*z^2) ∂gaussianReal 0 1) := by
  have hp := hd.trans_le hy
  have hm : Measurable (fun z : ℝ => y*z^2) := by fun_prop
  have hn (z : ℝ) : 0 ≤ y*z^2 := by positivity
  have hi := cap_int (P := gaussianReal 0 1) hm hn (show 0 ≤ C+1 by positivity)
  have hj := cap_int (P := gaussianReal 0 1) hm hn hc.le
  rw [← integral_sub hi hj]
  have he := integral_indicator_const (μ := gaussianReal 0 1) (1:ℝ)
    (measurableSet_Ioi (a := √((C+1)/d)))
  rw [smul_eq_mul,mul_one] at he
  refine he.symm.trans_le (integral_mono ((integrable_const _).indicator measurableSet_Ioi)
    (hi.sub hj) ?_)
  intro z
  dsimp only
  by_cases hz : z ∈ Ioi √((C+1)/d)
  · rw [indicator_of_mem hz]
    have h1 := (div_le_iff₀ hd).mp ((sq_sqrt (by positivity : 0 ≤ (C+1)/d)).symm.trans_le
      (pow_le_pow_left₀ (sqrt_nonneg _) (mem_Ioi.mp hz).le 2))
    have h2 : C+1 ≤ y*z^2 := by nlinarith [mul_le_mul_of_nonneg_right hy (sq_nonneg z)]
    rw [min_eq_left h2,min_eq_left (by linarith : C ≤ y*z^2)]
    linarith
  · rw [indicator_of_notMem hz]
    exact sub_nonneg.mpr (min_le_min (by linarith) le_rfl)

set_option maxHeartbeats 700000 in
/-- A uniform lower bound on the chance that a single pair pays for a merge.
Use two clips one unit apart so that the CLT only needs bounded observables. -/
theorem pair_probability {f : ℝ → ℝ} (h : H1Density f) {a b d D : ℝ}
    (ha : 0 < a) (_hb : 0 < b) (hd : 0 < d) (hD : 0 < D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ l t r : ℝ,
      0 ≤ l → l < t → t < r → r ≤ 1 → t-l = r-t →
      scale n * (t-l) ∈ Icc a b → (∀ x ∈ Icc l r, d ≤ f x) →
      δ ≤ (sampleLaw f n).real {X | D+1 ≤ noiseEnergy (ext f) X l t r} := by
  let C := D+1
  have hc : 0 < C := by unfold C; positivity
  let p := (gaussianReal 0 1).real (Ioi √((C+1)/d))
  have hp : 0 < p := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro h0
    have h1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    rw [Real.volume_Ioi] at h1
    exact ENNReal.top_ne_zero h1
  refine ⟨p/2,by positivity,?_⟩
  by_contra hh
  obtain ⟨N,hN,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
  push Not at hbad
  choose l t r hl hlt htr hr he hw hf hsmall using hbad
  let U k := scale (N k)*(t k-l k)
  have mem (k) : (l k,U k) ∈ Icc ((0:ℝ),a) (1,b) :=
    ⟨⟨hl k,(hw k).1⟩,⟨(hlt k).le.trans ((htr k).le.trans (hr k)),(hw k).2⟩⟩
  obtain ⟨⟨x,u⟩,hu,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq (x := fun k => (l k,U k)) mem
  have hU : Tendsto (U ∘ φ) atTop (𝓝 u) := hlim.snd_nhds
  have hL : Tendsto (l ∘ φ) atTop (𝓝 x) := hlim.fst_nhds
  have hpos : 0 < u := ha.trans_le hu.1.2
  have hn := hN.comp hφ
  have hm := scale_limit.comp hn.tendsto_atTop
  have hW : Tendsto (fun k => t (φ k) - l (φ k)) atTop (𝓝 0) := by
    refine (hU.div_atTop hm).congr' ?_
    filter_upwards [hm.eventually_gt_atTop 0] with k hk
    exact mul_div_cancel_left₀ _ hk.ne'
  have hT : Tendsto (t ∘ φ) atTop (𝓝 x) := by
    simpa [Function.comp_def] using hW.add hL
  have hR : Tendsto (r ∘ φ) atTop (𝓝 x) := by
    simp_rw [he] at hW
    simpa [Function.comp_def] using hW.add hT
  have hV : Tendsto (fun k => scale (N (φ k))*(r (φ k)-t (φ k))) atTop (𝓝 u) := by
    simpa only [Function.comp_def,U,he] using hU
  have hx : d ≤ ext f x := by
    apply ge_of_tendsto (h.dens.cont.continuousAt.tendsto.comp hL)
    exact Eventually.of_forall fun k => by
      change d ≤ ext f (l (φ k))
      rw [ext_eq ⟨hl _,(hlt _).le.trans ((htr _).le.trans (hr _))⟩]
      exact hf _ _ ⟨le_rfl,(hlt _).le.trans (htr _).le⟩
  have hcap (A : ℝ) (hA : 0 ≤ A) := noise_limit h.dens hn
    (l := l ∘ φ) (t := t ∘ φ) (r := r ∘ φ)
    (fun k => ⟨hl _,hlt _,htr _,hr _⟩) hL hT hR hpos hpos hU hV
    (tendsto_const_nhds (x := A)) hA
  have hle := le_of_tendsto ((hcap (C+1) (by positivity)).sub (hcap C hc.le))
    (Eventually.of_forall (fun k => show _ ≤ p/2 from by
      have := h.dens.prob
      let Y (X : Fin (N (φ k)) → ℝ) := noiseEnergy (ext f) X (l (φ k)) (t (φ k)) (r (φ k))
      have hmeas (u v : ℝ) : Measurable (fun X : Fin (N (φ k)) → ℝ => massErr (ext f) X u v) :=
        (measurable_sampleMass _ u v).sub_const _
      have hY : Measurable Y := by unfold Y noiseEnergy; fun_prop
      refine (cap_upper (P := iidLaw (densLaw (ext f)) (N (φ k))) hY
        (fun X => noiseEnergy_nonneg _ _ (hlt _) (htr _)) hc.le).trans ?_
      rw [h.law_ext]
      exact (hsmall _).le))
  have hlow : p ≤ _ := cap_lower hc hd hx
  linarith only [hp,hlow,hle]

end OracleCount.PseudoRegular
