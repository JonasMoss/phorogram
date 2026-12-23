module

public import AlmostSure.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # Events of one infinite iid sequence (package S1)

The first n terms of the infinite sequence have the law of a sample of size n. So failure
probabilities of order 1/n² give almost sure statements for all large n. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ} {n : ℕ}

theorem measurable_first (n : ℕ) : Measurable (first n) :=
  Measurable.of_eval fun i => measurable_pi_apply (i:ℕ)

/-- The law of the first n observations. -/
theorem first_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ).map (first n) = iidLaw μ n := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  let t (i : ℕ) : Set ℝ := if h : i < n then s ⟨i, h⟩ else univ
  have ht (i : ℕ) (_ : i ∈ Finset.range n) : MeasurableSet (t i) := by
    simp only [t]; split_ifs
    · exact hs _
    · exact .univ
  have h1 : first n ⁻¹' (univ.pi s) = Set.pi (Finset.range n) t := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_imp_iff, first, Finset.coe_range,
      mem_Iio, t]
    constructor
    · intro h i hi; rw [dite_eq_left (mem_Iio.mp hi)]; exact h ⟨i, hi⟩
    · intro h i
      have := h i i.isLt
      rwa [dite_eq_left i.isLt] at this
  rw [Measure.map_apply (measurable_first n) (MeasurableSet.univ_pi hs), h1,
    Measure.infinitePi_pi _ ht, ← Fin.prod_univ_eq_prod_range (fun i => μ (t i)) n]
  exact Finset.prod_congr rfl fun i _ => by simp [t]

theorem Sure.mono {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hP : Sure f P)
    (h : ∀ᶠ n : ℕ in atTop, ∀ X, P n X → Q n X) : Sure f Q := by
  obtain ⟨C, hC⟩ := hP
  refine ⟨C, ?_⟩
  filter_upwards [hC, h] with n ⟨E, h1, h2, h3⟩ h4
  exact ⟨E, h1, h2, fun X hX => h4 X (h3 X hX)⟩

theorem Sure.and {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hP : Sure f P) (hQ : Sure f Q) :
    Sure f fun n X => P n X ∧ Q n X := by
  obtain ⟨C, hC⟩ := hP
  obtain ⟨D, hD⟩ := hQ
  refine ⟨C+D, ?_⟩
  filter_upwards [hC, hD] with n ⟨E, h1, h2, h3⟩ ⟨F, k1, k2, k3⟩
  refine ⟨E ∩ F, h1.inter k1, ?_, fun X hX => ⟨h3 X hX.1, k3 X hX.2⟩⟩
  rw [compl_inter, add_div]
  exact (measureReal_union_le _ _).trans (add_le_add h2 k2)

/-- Events of probability one can be added. -/
theorem Sure.ae_and {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hP : Sure f P)
    (hQ : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, Q n X) :
    Sure f fun n X => P n X ∧ Q n X := by
  refine hP.and ⟨0, ?_⟩
  filter_upwards [hQ] with n hn
  refine ⟨(toMeasurable (sampleLaw f n) {X | ¬ Q n X})ᶜ, (measurableSet_toMeasurable _ _).compl,
    ?_, fun X hX => ?_⟩
  · rw [compl_compl, measureReal_def, measure_toMeasurable, ae_iff.mp hn]; simp
  · by_contra hq
    exact hX (subset_toMeasurable _ _ hq)

theorem Sure.mostly {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hP : Sure f P) {δ : ℝ} (hδ : 0 < δ) :
    Mostly f δ P := by
  obtain ⟨C, hC⟩ := hP
  have h1 : Tendsto (fun n : ℕ => C / (n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hC, h1.eventually_le_const hδ] with n ⟨E, h2, h3, h4⟩ h5
  exact ⟨E, h2, h3.trans h5, h4⟩

/-- **From failure probabilities to almost every sequence.** -/
theorem Sure.ae (h : H1Density f) {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hP : Sure f P) :
    ∀ᵐ ω ∂seqLaw f, ∀ᶠ n in atTop, P n (first n ω) := by
  have : IsProbabilityMeasure (densLaw f) := by rw [← h.law_ext]; exact h.dens.prob
  obtain ⟨C, hC⟩ := hP
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  choose! E h1 h2 h3 using hN
  let S (n : ℕ) : Set (ℕ → ℝ) := if N ≤ n then first n ⁻¹' (E n)ᶜ else ∅
  have hS (n : ℕ) : seqLaw f (S n) ≤ ENNReal.ofReal (C / (n:ℝ)^2) := by
    by_cases hn : N ≤ n
    · simp only [S, ite_eq_left hn]
      rw [← Measure.map_apply (measurable_first n) (h1 n hn).compl, first_law]
      have := h2 n hn
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal this
    · simp [S, hn]
  have h4 : ∑' n, seqLaw f (S n) ≠ ⊤ := by
    have h5 : Summable fun n : ℕ => C / (n:ℝ)^2 := by
      simpa [div_eq_mul_inv] using ((Real.summable_nat_pow_inv (p := 2)).mpr one_lt_two).mul_left C
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hS)
    by_cases hC0 : 0 ≤ C
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h5]
      exact ENNReal.ofReal_ne_top
    · have (n : ℕ) : ENNReal.ofReal (C / (n:ℝ)^2) = 0 :=
        ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (not_le.mp hC0).le (by positivity))
      simp [this]
  filter_upwards [ae_eventually_notMem h4] with ω hω
  filter_upwards [hω, eventually_ge_atTop N] with n hn hNn
  simp only [S, ite_eq_left hNn, mem_preimage, notMem_compl_iff] at hn
  exact h3 n hNn _ hn

end OracleCount.AlmostSure
