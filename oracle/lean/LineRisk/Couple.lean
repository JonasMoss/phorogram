module

public import LineRisk.Embed
public import LineUpper.Compare
public import Mathlib.Probability.ConditionalProbability

/-! # The sample on the line and a sample on [0,1]

Let φ on [1/8,7/8] be a rescaled copy of f. An observation in the window is moved by the affine map.
An observation outside is replaced by an independent draw from φ outside [1/8,7/8). The result is a
sample from φ, and on the window it is a rescaled copy of the sample on the line. In this way
statements about expectations pass from [0,1] to the line. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineRisk
open SharpRisk
variable {f φ γ : ℝ → ℝ} {o W : ℝ} {n : ℕ}

/-- The window on [0,1]. -/
abbrev unitWin : Set ℝ := Ico (1/8) (7/8)

/-- The window on the line. -/
def lineWin (o W : ℝ) : Set ℝ := Ico (o+W*(1/8)) (o+W*(7/8))

theorem mem_lineWin (hW : 0 < W) {x : ℝ} : x ∈ lineWin o W ↔ (x-o)/W ∈ unitWin := by
  rw [lineWin, mem_Ico, mem_Ico, le_div_iff₀ hW, div_lt_iff₀ hW]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Lengths on the line in terms of lengths on [0,1]. -/
theorem lintegral_affine (o : ℝ) (hW : 0 < W) {u : ℝ → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x, u x = ENNReal.ofReal W * ∫⁻ y, u (o+W*y) := by
  have h1 := lintegral_add_left_eq_self (μ := volume) u o
  have h2 := Real.smul_map_volume_mul_left hW.ne'
  rw [← h1]
  conv_lhs => rw [← h2]
  have h3 : Measurable fun x => u (o+x) := hu.comp (measurable_const_add o)
  rw [lintegral_smul_measure, lintegral_map h3 (measurable_const_mul W), abs_of_pos hW, smul_eq_mul]

/-- The two laws agree on the window. -/
theorem law_window (h : LineH1 f) (hW : 0 < W)
    (hφ : ∀ y ∈ Icc (1/8:ℝ) (7/8), φ y = W*f (o+W*y)) {E : Set ℝ} (hE : MeasurableSet E) :
    tailLaw f (lineWin o W ∩ (fun x => (x-o)/W) ⁻¹' E) = densLaw φ (unitWin ∩ E) := by
  have hA : Measurable fun x : ℝ => (x-o)/W := by fun_prop
  have hs : MeasurableSet (lineWin o W) := measurableSet_Ico
  have ht : MeasurableSet unitWin := measurableSet_Ico
  have hf : Measurable fun x => ENNReal.ofReal (f x) := (lineH1_cont h).measurable.ennreal_ofReal
  have h1 := hs.inter (hA hE)
  have h2 := ht.inter hE
  rw [tailLaw, withDensity_apply _ h1, ← lintegral_indicator h1,
    lintegral_affine o hW (hf.indicator h1), ← lintegral_const_mul _ (by
      exact (hf.indicator h1).comp (by fun_prop : Measurable fun y : ℝ => o+W*y)),
    densLaw, withDensity_apply _ h2, Measure.restrict_restrict h2, inter_eq_left.mpr
      (show unitWin ∩ E ⊆ Ioc 0 1 from fun y hy => ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩),
    ← lintegral_indicator h2]
  refine lintegral_congr fun y => ?_
  have h3 : (o+W*y-o)/W = y := by field_simp; ring
  have h4 : o+W*y ∈ lineWin o W ∩ (fun x => (x-o)/W) ⁻¹' E ↔ y ∈ unitWin ∩ E := by
    rw [mem_inter_iff, mem_lineWin hW, mem_preimage, h3, mem_inter_iff]
  by_cases hy : y ∈ unitWin ∩ E
  · rw [indicator_of_mem (h4.mpr hy), indicator_of_mem hy, hφ y (Ico_subset_Icc_self hy.1),
      ENNReal.ofReal_mul hW.le]
  · rw [indicator_of_notMem (fun h => hy (h4.mp h)), indicator_of_notMem hy, mul_zero]

open scoped Classical in
/-- One observation: moved if it is in the window, replaced otherwise. -/
def mixOne (o W : ℝ) (p : ℝ × ℝ) : ℝ := if p.1 ∈ lineWin o W then (p.1-o)/W else p.2

theorem mixOne_measurable (o W : ℝ) : Measurable (mixOne o W) := by
  unfold mixOne
  exact Measurable.ite (measurable_fst measurableSet_Ico) (by fun_prop) measurable_snd

/-- The law of the replacements. -/
theorem exists_rest (hD : Dens φ γ) : ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
    (∀ᵐ v ∂ρ, v ∉ unitWin) ∧
    ∀ E, MeasurableSet E → densLaw φ unitWinᶜ * ρ E = densLaw φ (unitWinᶜ ∩ E) := by
  have := hD.prob
  have ht : MeasurableSet unitWinᶜ := (measurableSet_Ico (a := (1/8:ℝ)) (b := 7/8)).compl
  by_cases h0 : densLaw φ unitWinᶜ = 0
  · refine ⟨Measure.dirac 0, inferInstance, ?_, fun E _ => ?_⟩
    · rw [ae_dirac_eq]; exact fun h => by linarith [h.1]
    · rw [h0, zero_mul, measure_inter_null_of_null_left _ h0]
  · refine ⟨(densLaw φ)[|unitWinᶜ], cond_isProbabilityMeasure h0, ae_cond_mem ht, fun E _ => ?_⟩
    rw [mul_comm, cond_mul_eq_inter ht]

/-- The replaced observation has law φ. -/
theorem mixOne_law (h : LineH1 f) (hD : Dens φ γ) (hW : 0 < W)
    (hφ : ∀ y ∈ Icc (1/8:ℝ) (7/8), φ y = W*f (o+W*y)) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ E, MeasurableSet E → densLaw φ unitWinᶜ * ρ E = densLaw φ (unitWinᶜ ∩ E)) :
    MeasurePreserving (mixOne o W) ((tailLaw f).prod ρ) (densLaw φ) := by
  have := hD.prob
  have := h.density.prob
  refine ⟨mixOne_measurable o W, Measure.ext fun E hE => ?_⟩
  have hs : MeasurableSet (lineWin o W) := measurableSet_Ico
  have ht : MeasurableSet unitWin := measurableSet_Ico
  have hA : Measurable fun x : ℝ => (x-o)/W := by fun_prop
  have h1 : mixOne o W ⁻¹' E = ((lineWin o W ∩ (fun x => (x-o)/W) ⁻¹' E) ×ˢ univ) ∪
      ((lineWin o W)ᶜ ×ˢ E) := by
    ext ⟨x, v⟩
    by_cases hx : x ∈ lineWin o W <;> simp [mixOne, hx]
  have h2 : Disjoint ((lineWin o W ∩ (fun x => (x-o)/W) ⁻¹' E) ×ˢ (univ : Set ℝ))
      ((lineWin o W)ᶜ ×ˢ E) :=
    disjoint_left.mpr fun p hp hq => hq.1 hp.1.1
  have h3 : tailLaw f (lineWin o W) = densLaw φ unitWin := by
    simpa using law_window h hW hφ MeasurableSet.univ
  rw [Measure.map_apply (mixOne_measurable o W) hE, h1, measure_union h2 (hs.compl.prod hE),
    Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, law_window h hW hφ hE,
    prob_compl_eq_one_sub hs, h3, ← prob_compl_eq_one_sub ht, hρ E hE, inter_comm, inter_comm _ E,
    ← sdiff_eq, measure_inter_add_sdiff _ ht]

/-- All observations. -/
def mix (o W : ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) : ℝ := mixOne o W (p.1 i, p.2 i)

theorem mix_law (h : LineH1 f) (hD : Dens φ γ) (hW : 0 < W)
    (hφ : ∀ y ∈ Icc (1/8:ℝ) (7/8), φ y = W*f (o+W*y)) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ E, MeasurableSet E → densLaw φ unitWinᶜ * ρ E = densLaw φ (unitWinᶜ ∩ E)) (n : ℕ) :
    MeasurePreserving (mix o W) ((sampleLaw n (tailLaw f)).prod (sampleLaw n ρ))
      (iidLaw (densLaw φ) n) := by
  have := hD.prob
  have := h.density.prob
  have h1 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => tailLaw f)
    (fun _ => ρ)).symm
  have h2 := measurePreserving_pi (fun _ : Fin n => (tailLaw f).prod ρ) (fun _ => densLaw φ)
    fun _ => mixOne_law h hD hW hφ hρ
  exact h2.comp h1

/-- Without replacements in the window the moved sample is a copy. -/
theorem mix_copy (hW : 0 < W) (hφ : ∀ y ∈ Icc (1/8:ℝ) (7/8), φ y = W*f (o+W*y))
    {V : Fin n → ℝ} (hV : ∀ i, V i ∉ unitWin) (X : Fin n → ℝ) :
    Copy f φ X (mix o W (X, V)) o W (1/8) (7/8) := by
  refine ⟨hW, by norm_num, by norm_num, hφ, fun l r hl hlr hr => ?_⟩
  rw [sampleMass_card, sampleMass_card]
  congr 2
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  have h1 : (X i-o)/W ∈ Ico l r ↔ X i ∈ Ico (o+W*l) (o+W*r) := by
    rw [mem_Ico, mem_Ico, le_div_iff₀ hW, div_lt_iff₀ hW]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hx : X i ∈ lineWin o W
  · simp only [mix, mixOne, hx, ite_true]; exact h1
  · simp only [mix, mixOne, hx, ite_false]
    refine ⟨fun h => absurd ⟨hl.trans h.1, h.2.trans_le hr⟩ (hV i), fun h => ?_⟩
    refine absurd ?_ hx
    rw [mem_lineWin hW]
    have h2 := h1.mpr h
    exact ⟨hl.trans h2.1, h2.2.trans_le hr⟩

/-- **Coupling.** V are the replacements. For almost every V the image of every X is a copy. -/
theorem exists_couple (h : LineH1 f) (hD : Dens φ γ) (hW : 0 < W)
    (hφ : ∀ y ∈ Icc (1/8:ℝ) (7/8), φ y = W*f (o+W*y)) (n : ℕ) :
    ∃ (Q : Measure (Fin n → ℝ)) (_ : IsProbabilityMeasure Q)
      (Φ : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ),
      MeasurePreserving Φ ((sampleLaw n (tailLaw f)).prod Q) (iidLaw (densLaw φ) n) ∧
      ∀ᵐ V ∂Q, ∀ X, Copy f φ X (Φ (X, V)) o W (1/8) (7/8) := by
  obtain ⟨ρ, hρ, hout, hE⟩ := exists_rest hD
  refine ⟨sampleLaw n ρ, by unfold sampleLaw; infer_instance, mix o W, mix_law h hD hW hφ hE n, ?_⟩
  have h1 : ∀ᵐ V ∂sampleLaw n ρ, ∀ i, V i ∉ unitWin := ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => ρ) i).quasiMeasurePreserving.ae hout
  filter_upwards [h1] with V hV X using mix_copy hW hφ hV X

/-- **Averaging over the replacements.** A variable G on [0,1] gives a variable on the line with
the same mean. It is at least c whenever G is at least c for almost all replacements. -/
theorem couple_avg {μ Q ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    {Φ : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ} (hΦ : MeasurePreserving Φ (μ.prod Q) ν)
    {G : (Fin n → ℝ) → ℝ} (hG : Integrable G ν) : ∃ H : (Fin n → ℝ) → ℝ, Integrable H μ ∧
      (∫ X, H X ∂μ) = (∫ Y, G Y ∂ν) ∧
      ∀ᵐ X ∂μ, ∀ c, (∀ᵐ V ∂Q, c ≤ G (Φ (X, V))) → c ≤ H X := by
  have hi : Integrable (fun p => G (Φ p)) (μ.prod Q) := hΦ.integrable_comp_of_integrable hG
  refine ⟨fun X => ∫ V, G (Φ (X, V)) ∂Q, hi.integral_prod_left, ?_, ?_⟩
  · rw [← integral_prod _ hi, ← hΦ.map_eq, integral_map hΦ.measurable.aemeasurable]
    rw [hΦ.map_eq]; exact hG.aestronglyMeasurable
  · filter_upwards [hi.prod_right_ae] with X hX c hc
    have h1 := integral_mono_ae (integrable_const c) hX hc
    rwa [integral_const, probReal_univ, one_smul] at h1

/-- Almost sure statements on [0,1] hold for almost all samples and replacements. -/
theorem couple_ae {μ Q ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    {Φ : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ} (hΦ : MeasurePreserving Φ (μ.prod Q) ν)
    {p : (Fin n → ℝ) → Prop} (hp : ∀ᵐ Y ∂ν, p Y) : ∀ᵐ X ∂μ, ∀ᵐ V ∂Q, p (Φ (X, V)) :=
  Measure.ae_ae_of_ae_prod (hΦ.quasiMeasurePreserving.ae hp)

end OracleCount.LineRisk
