module

public import Rigid.GapAgree
public import Rigid.SharedSmall
public import TameBins.LinksUnit
public import TameBins.Measurable
public import FreeCuts.WiggleLaw
import Mathlib.Tactic

/-!
# The mean of the gap

`small_gap_of`: from `Agreement` and `FewHard` to `SmallGap`. In the Poisson model the count of
the hard intervals is at most `Y`, up to a small probability. By Markov's inequality `Y` exceeds
`n^(1/2-2ε)` with a probability of order `n^(-3)`. For a fixed sample size this costs a factor √n.
On this event the gap is at most `n`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts
open OracleCount (draw densLaw iidLaw poissonSample Batch)

variable {n : ℕ} {f f' f'' : ℝ → ℝ}

/-- The gap is integrable, and it lies between 0 and n. -/
theorem gap_integrable (hf : IsDensity f) (n : ℕ) :
    Integrable (fun X : Fin n → ℝ => (mMax f X : ℝ) - mMin f X) (sampleLaw f n) := by
  have h := TameBins.integrable_counts (TameBins.unit_density hf) (TameBins.unit_domain hf) n
  refine (h.2.sub h.1).congr ?_
  filter_upwards [TameBins.ae_unit hf n] with X hX
  simp only [Pi.sub_apply, hX.1, hX.2]

theorem gap_le (f : ℝ → ℝ) (X : Fin n → ℝ) : (mMax f X : ℝ) - mMin f X ≤ n := by
  have h : mMax f X ≤ n := by
    refine csSup_le' ?_
    rintro _ ⟨s, hs, rfl⟩; exact hs.1.bins_le
  have : (mMax f X : ℝ) ≤ n := by exact_mod_cast h
  linarith [(Nat.cast_nonneg (mMin f X) : (0 : ℝ) ≤ _)]

/-- A bounded variable that is rarely large has a small mean. -/
theorem mean_le_of_rare {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Ω → ℝ} (hD : Integrable D μ) {t M : ℝ} (ht : 0 ≤ t) (h1 : ∀ ω, D ω ≤ M) :
    ∫ ω, D ω ∂μ ≤ t + M * μ.real {ω | t < D ω} := by
  have hS : NullMeasurableSet {ω | t < D ω} μ :=
    nullMeasurableSet_lt aemeasurable_const hD.aemeasurable
  set S := toMeasurable μ {ω | t < D ω}
  have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
  have e : μ.real S = μ.real {ω | t < D ω} := by
    rw [measureReal_def, measureReal_def, measure_toMeasurable]
  have hi : Integrable (S.indicator fun _ => M) μ := (integrable_const M).indicator hSm
  calc ∫ ω, D ω ∂μ ≤ ∫ ω, t + S.indicator (fun _ => M) ω ∂μ := by
        refine integral_mono hD ((integrable_const t).add hi) fun ω => ?_
        by_cases hω : ω ∈ S
        · simp only [indicator_of_mem hω]; linarith [h1 ω]
        · simp only [indicator_of_notMem hω, add_zero]
          exact not_lt.1 fun h => hω (subset_toMeasurable _ _ h)
    _ = _ := by
        rw [integral_add (integrable_const t) hi, integral_indicator_const _ hSm, e]
        simp [mul_comm]

/-- Markov's inequality for a power, with the numbers of this proof. -/
theorem markov_pow {μ : Measure Batch} [IsProbabilityMeasure μ] {Y : Batch → ℝ} {q : ℕ}
    {A t : ℝ} (ht : 0 < t) (hY : ∀ w, 0 ≤ Y w) (hi : Integrable (fun w => Y w ^ q) μ)
    (h : ∫ w, Y w ^ q ∂μ ≤ A ^ q) : μ.real {w | t < Y w} ≤ (|A| / t) ^ q := by
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun w => pow_nonneg (hY w) q) hi (t ^ q)
  have h2 : μ.real {w | t < Y w} ≤ μ.real {w | t ^ q ≤ Y w ^ q} :=
    measureReal_mono fun w (hw : t < Y w) => pow_le_pow_left₀ ht.le hw.le q
  rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
  have h3 : A ^ q ≤ |A| ^ q := by rw [← abs_pow]; exact le_abs_self _
  calc _ ≤ t ^ q * μ.real {w | t ^ q ≤ Y w ^ q} := by gcongr
    _ ≤ _ := h1.trans (h.trans h3)

/-- **The gap theorem** from parts D and E. -/
theorem small_gap_of (hD : Agreement) (hE : FewHard) : SmallGap := by
  intro f f' f'' hf ha
  obtain ⟨g, hg, hgf, hl, hd⟩ := hf.exists_ext
  have := hd.prob
  obtain ⟨δ, hδ, hD⟩ := hD f f' f'' hf
  obtain ⟨e, he, hE⟩ := hE g hg (ha.congr hgf)
  obtain ⟨A, hA, htr⟩ := outer_transfer (densLaw g)
  -- the numbers
  set ε := min e 1 / 4 with hε
  have hm : 0 < min e 1 := lt_min he one_pos
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1/4 := by have := min_le_right e 1; linarith
  have hεe : 4 * ε ≤ e := by have := min_le_left e 1; linarith
  obtain ⟨q, hq⟩ := exists_nat_gt (max 3 (3 / (2 * ε)))
  have hq3 : (3 : ℝ) < q := (le_max_left _ _).trans_lt hq
  have hqε : 3 ≤ 2 * ε * q := by
    have := (le_max_right _ _).trans_lt hq
    rw [div_lt_iff₀ (by positivity)] at this; linarith
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := by linarith
    exact_mod_cast this
  obtain ⟨C, hC⟩ := hE δ hδ q hq0
  set B := A * (|C| ^ q + 1) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨ε, hε0, ?_⟩
  have hlim := ((tendsto_rpow_atTop hε0).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 + B)
  filter_upwards [hC, hlim, eventually_gt_atTop 0] with n ⟨Y, _, hY0, hYi, hYq, hbad⟩ hlim hn
  have hi := gap_integrable hf.density n
  refine ⟨hi, ?_⟩
  simp only [Function.comp] at hlim
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set t := (n : ℝ) ^ (1/2 - 2 * ε : ℝ) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hn1 (by linarith)
  -- the Poisson model
  have p1 : (poissonSample (densLaw g) n).real {w | t < Y w} ≤ |C| ^ q * ((n : ℝ) ^ 3)⁻¹ := by
    refine (markov_pow (by linarith) hY0 hYi hYq).trans ?_
    have h1 : |C * (n : ℝ) ^ (1/2 - e : ℝ)| / t ≤ |C| * (n : ℝ) ^ (-(2 * ε) : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (1/2 - e : ℝ)), mul_div_assoc,
        ht, ← Real.rpow_sub hn0]
      gcongr
      linarith
    refine (pow_le_pow_left₀ (by positivity) h1 q).trans ?_
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(2 * ε) : ℝ)), ← Real.rpow_mul hn0.le]
    gcongr
    rw [← Real.rpow_natCast, ← Real.rpow_neg hn0.le]
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    push_cast; linarith
  have p2 : ((n : ℝ) ^ q)⁻¹ ≤ ((n : ℝ) ^ 3)⁻¹ := by
    gcongr
    have : 3 < q := by exact_mod_cast hq3
    omega
  set E : Set Batch := {w | ¬ ∃ K, CutList g n w K ∧ hardCount g n δ w K ≤ Y w} ∪ {w | t < Y w}
  have p3 : (poissonSample (densLaw g) n).real E ≤ (|C| ^ q + 1) * ((n : ℝ) ^ 3)⁻¹ := by
    refine (measureReal_union_le _ _).trans ?_
    linarith [hbad.trans p2]
  -- fixed sample size
  have hP : sampleLaw f n = iidLaw (densLaw g) n := by rw [sampleLaw_eq hf.density, hl]
  have hprob : IsProbabilityMeasure (sampleLaw f n) := by rw [hP]; infer_instance
  have p4 : (sampleLaw f n).real {X | t < (mMax f X : ℝ) - mMin f X} ≤ B * ((n : ℝ) ^ 2)⁻¹ := by
    have hsub : ({X | t < (mMax f X : ℝ) - mMin f X} : Set (Fin n → ℝ))
        ≤ᵐ[sampleLaw f n] draw n ⁻¹' E := by
      filter_upwards [ae_injective f n, hf.density.sample_ae n, hD n hn] with X x1 x2 x3
        (x4 : t < _)
      by_contra hne
      simp only [E, preimage_union, Set.mem_union, not_or] at hne
      obtain ⟨⟨K, hK, hK'⟩, hy⟩ := And.intro (not_not.1 hne.1) 
        (not_lt.1 (show ¬ t < Y (draw n X) from hne.2))
      have := gap_le_hardCount hf.density hg hgf hn x1 x2.1 x3 hK
      linarith
    calc _ ≤ (sampleLaw f n).real (draw n ⁻¹' E) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
      _ ≤ A * √n * ((|C| ^ q + 1) * ((n : ℝ) ^ 3)⁻¹) := by
          rw [hP]; exact (htr n hn E).trans (by gcongr)
      _ ≤ A * n * ((|C| ^ q + 1) * ((n : ℝ) ^ 3)⁻¹) := by
          gcongr; exact Real.sqrt_le_self_iff.2 (.inr hn1)
      _ = _ := by rw [hB]; field_simp
  calc _ ≤ t + n * (sampleLaw f n).real {X | t < (mMax f X : ℝ) - mMin f X} :=
        mean_le_of_rare hi (by linarith) (gap_le f)
    _ ≤ t + n * (B * ((n : ℝ) ^ 2)⁻¹) := by gcongr
    _ = t + B * (n : ℝ)⁻¹ := by field_simp
    _ ≤ t + B * t := by
        gcongr; exact (inv_le_one_of_one_le₀ hn1).trans ht1
    _ = (1 + B) * t := by ring
    _ ≤ (n : ℝ) ^ ε * t := by gcongr
    _ = _ := by rw [ht, ← Real.rpow_add hn0]; congr 1; ring

end Rigid
