module

public import TameBins.SparseProbCount
public import Count.Atoms
import Mathlib.Tactic

/-!
# The sparse law, probability: from a fixed number of observations to exponential gaps

P5 of the note. Any property of the points in `(0, r]` is for `n` observations at most a constant
times as likely as for the partial sums of exponential gaps, if `r ≤ n / 2`. All measures are outer
measures.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Prob
open OracleCount

variable {n : ℕ} {ν : Measure ℝ} {Y : ℝ} {r : ℝ≥0}

/-- The observations with index in `A`, in the order of the indices. -/
def part (A : Finset (Fin n)) (Z : Fin n → ℝ) : Fin A.card → ℝ :=
  fun j => Z (A.orderEmbOfFin rfl j)

theorem measurable_part (A : Finset (Fin n)) : Measurable (part A) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem range_part (A : Finset (Fin n)) (Z : Fin n → ℝ) (S : Set ℝ) (h : Z ∈ slice S A) :
    range (part A Z) = range Z ∩ S := by
  have h1 : ∀ i, Z i ∈ S ↔ i ∈ A := fun i => by rw [← mem_inside, show inside Z S = A from h]
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨⟨_, rfl⟩, (h1 _).2 (A.orderEmbOfFin_mem rfl j)⟩
  · rintro ⟨⟨i, rfl⟩, hi⟩
    have : i ∈ range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact (h1 i).1 hi
    obtain ⟨j, rfl⟩ := this
    exact ⟨j, rfl⟩

/-- The law of the observations in `S`, given their indices. -/
theorem part_law [IsProbabilityMeasure ν] {S : Set ℝ} {u : Measure ℝ} [IsProbabilityMeasure u]
    {q : ℝ≥0∞} (hq : q ≠ ∞) (hu : ∀ t, MeasurableSet t → ν (S ∩ t) = q * u t) (A : Finset (Fin n))
    {H : Set (Fin A.card → ℝ)} (hH : MeasurableSet H) :
    sampleLaw n ν (part A ⁻¹' H ∩ slice S A) =
      q ^ A.card * ν Sᶜ ^ (n - A.card) * iidLaw u A.card H := by
  classical
  set μ := sampleLaw n ν
  set e := A.orderEmbOfFin rfl
  have val (t : Fin A.card → Set ℝ) (ht : ∀ j, MeasurableSet (t j)) :
      μ (part A ⁻¹' univ.pi t ∩ slice S A) =
        (∏ j, q * u (t j)) * ∏ _i ∈ Aᶜ, ν Sᶜ := by
    have h1 : part A ⁻¹' univ.pi t ∩ slice S A =
        univ.pi fun i => {x | x ∈ (if i ∈ A then S else Sᶜ) ∧ ∀ j, e j = i → x ∈ t j} := by
      ext X
      rw [slice_eq]
      simp only [mem_inter_iff, mem_preimage, mem_univ_pi, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ i
        refine ⟨?_, fun j hj => hj ▸ h1 j⟩
        have := h2 i
        split_ifs at this ⊢ <;> exact this
      · intro h
        refine ⟨fun j => (h (e j)).2 j rfl, fun i => ?_⟩
        have := (h i).1
        split_ifs at this ⊢ <;> exact this
    have hre (H : Fin n → ℝ≥0∞) : ∏ i ∈ A, H i = ∏ j, H (e j) := by
      conv_lhs => rw [← Finset.map_orderEmbOfFin_univ A rfl]
      rw [Finset.prod_map]; rfl
    rw [h1, Measure.pi_pi, ← Finset.prod_mul_prod_compl A, hre]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [← hu _ (ht j)]
      congr 1
      ext x
      have h3 : e j ∈ A := A.orderEmbOfFin_mem rfl j
      simp only [h3, ite_true, mem_ofPred_eq, mem_inter_iff]
      refine and_congr_right fun _ => ⟨fun h => h j rfl, fun h k hk => ?_⟩
      rw [e.injective hk]; exact h
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := Finset.mem_compl.mp hi
      congr 1
      ext x
      simp only [hi', ite_false, mem_ofPred_eq, and_iff_left_iff_imp]
      rintro - j rfl
      exact (hi' (A.orderEmbOfFin_mem rfl j)).elim
  set c := q ^ A.card * ν Sᶜ ^ (n - A.card)
  have hcard : Aᶜ.card = n - A.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hct : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top hq) (ENNReal.pow_ne_top (by simp))
  have hmap (t : Fin A.card → Set ℝ) (ht : ∀ j, MeasurableSet (t j)) :
      ((μ.restrict (slice S A)).map (part A)) (univ.pi t) = c * ∏ j, u (t j) := by
    have hpt : MeasurableSet (univ.pi t) := MeasurableSet.univ_pi ht
    rw [Measure.map_apply (measurable_part A) hpt, Measure.restrict_apply (measurable_part A hpt),
      val t ht, Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard, c]
    ring
  have key : ((μ.restrict (slice S A)).map (part A)) H = c * iidLaw u A.card H := by
    by_cases h0 : c = 0
    · have h1 := hmap (fun _ => univ) fun _ => MeasurableSet.univ
      rw [h0, zero_mul, pi_univ] at h1
      rw [h0, zero_mul]
      exact measure_mono_null (subset_univ _) h1
    · have h1 : iidLaw u A.card = c⁻¹ • ((μ.restrict (slice S A)).map (part A)) := by
        refine Measure.pi_eq fun t ht => ?_
        rw [smul_apply, hmap t ht, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel h0 hct, one_mul]
      rw [h1, smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 hct, one_mul]
  rw [← key, Measure.map_apply (measurable_part A) hH,
    Measure.restrict_apply (measurable_part A hH)]

/-- The binomial weights are at most a constant times the Poisson weights. -/
theorem weight_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ r : ℝ≥0, (r : ℝ) ≤ n / 2 → ∀ k ≤ n,
    n.choose k * ((r / n : ℝ) ^ k * (1 - r / n) ^ (n - k)) ≤ C * (poissonMeasure r).real {k} := by
  obtain ⟨C, hC, h⟩ := poisson_atom_bounds
  refine ⟨C, by linarith, fun n hn r hr k hk => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hrn : r ≤ n := by
    rw [← NNReal.coe_le_coe]; push_cast; linarith
  have h1 := (h n hn).2 (n - r) (by rw [NNReal.coe_sub hrn]; push_cast; linarith) (n - k)
  have hpos : 0 < (poissonMeasure (n : ℝ≥0)).real {n} := by
    rw [poissonMeasure_real_singleton]; positivity
  have e : n.choose k * ((r / n : ℝ) ^ k * (1 - r / n) ^ (n - k)) *
      (poissonMeasure (n : ℝ≥0)).real {n} =
        (poissonMeasure r).real {k} * (poissonMeasure (n - r : ℝ≥0)).real {n - k} := by
    simp only [poissonMeasure_real_singleton, NNReal.coe_sub hrn, NNReal.coe_natCast]
    have e1 : (1 - r / n : ℝ) = (n - r) / n := by field_simp
    have e2 : (n : ℝ) ^ n = n ^ k * n ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
    have e3 : Real.exp (-(n : ℝ)) = Real.exp (-r) * Real.exp (-(n - r : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2, e3, Nat.cast_choose ℝ hk, div_pow, div_pow]
    have := Nat.factorial_pos n
    have := Nat.factorial_pos k
    have := Nat.factorial_pos (n - k)
    field_simp
  refine le_of_mul_le_mul_right ?_ hpos
  rw [e]
  refine (mul_le_mul_of_nonneg_left h1 measureReal_nonneg).trans_eq ?_
  ring

/-- **P5.** -/
theorem sample_le : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (n : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (Y : ℝ)
    (r : ℝ≥0), Spread ν n Y → 0 < r → (r : ℝ) < Y → (r : ℝ) ≤ n / 2 → ∀ p : Set ℝ → Prop,
    sampleLaw n ν {Z | p (pts Y Z ∩ Ioc 0 (r : ℝ))} ≤
      C * Greedy.gapLaw {w | p (Greedy.points w ∩ Ioc 0 (r : ℝ))} := by
  classical
  obtain ⟨C, hC, hw⟩ := weight_le
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun n ν _ Y r h hr hrY hrn p => ?_⟩
  have hr' : (0 : ℝ) < r := hr
  have hn : 0 < n := by
    rcases n.eq_zero_or_pos with rfl | h1
    · simp at hrn; exact absurd hrn (not_le.2 hr)
    · exact h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := Greedy.isProbabilityMeasure_unif hr
  refine le_trans ?_ (mul_le_mul_right (Greedy.poissonSample_le hr p) _)
  set S := Ioc 0 (r : ℝ)
  have hSY : S ⊆ Ioo 0 Y := fun x hx => ⟨hx.1, hx.2.trans_lt hrY⟩
  set q : ℝ≥0∞ := ENNReal.ofReal (r / n)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hq : q * (r : ℝ≥0∞)⁻¹ = (n : ℝ≥0∞)⁻¹ := by
    simp only [q]
    rw [ENNReal.ofReal_div_of_pos hn', ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast,
      div_eq_mul_inv, mul_comm, ← mul_assoc,
      ENNReal.inv_mul_cancel (by simpa using hr.ne') ENNReal.coe_ne_top, one_mul]
  have hu : ∀ t, MeasurableSet t → ν (S ∩ t) = q * Greedy.unif r t := fun t ht => by
    have h1 := h (S ∩ t) (inter_subset_left.trans hSY) (measurableSet_Ioc.inter ht)
    rw [Greedy.unif, smul_apply, Measure.restrict_apply ht, smul_eq_mul, ← mul_assoc, hq,
      inter_comm t, ← h1, ← mul_assoc, ENNReal.inv_mul_cancel hn0 (by simp), one_mul]
  have hS : ν S = q := by simpa using hu univ MeasurableSet.univ
  have hSc : ν Sᶜ = ENNReal.ofReal (1 - r / n) := by
    rw [prob_compl_eq_one_sub measurableSet_Ioc, hS, ENNReal.ofReal_sub _ (by positivity),
      ENNReal.ofReal_one]
  -- a measurable cover for the Poisson sample
  set H : Set Batch := toMeasurable (poissonSample (Greedy.unif r) r) {x | p (range x.2)}
  have hHm : MeasurableSet H := measurableSet_toMeasurable _ _
  let Hk (k : ℕ) : Set (Fin k → ℝ) := draw k ⁻¹' H
  have hHk : ∀ k, MeasurableSet (Hk k) := fun k => measurable_draw k hHm
  have hcov : {Z : Fin n → ℝ | p (pts Y Z ∩ S)} ⊆
      ⋃ A ∈ (Finset.univ : Finset (Fin n)).powerset, part A ⁻¹' Hk A.card ∩ slice S A := by
    intro Z hZ
    have h1 : Z ∈ slice S (inside Z S) := rfl
    refine mem_iUnion₂.2 ⟨inside Z S, by simp, ?_, h1⟩
    refine subset_toMeasurable _ _ ?_
    change p (range (part (inside Z S) Z))
    rw [range_part _ Z S h1]
    have h2 : pts Y Z ∩ S = range Z ∩ S := by
      rw [pts, inter_assoc, inter_eq_right.2 hSY]
    rw [← h2]; exact hZ
  calc sampleLaw n ν {Z | p (pts Y Z ∩ S)}
      ≤ ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
          sampleLaw n ν (part A ⁻¹' Hk A.card ∩ slice S A) :=
        (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
    _ = ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
          (fun k => q ^ k * ν Sᶜ ^ (n - k) * iidLaw (Greedy.unif r) k (Hk k)) A.card :=
        Finset.sum_congr rfl fun A _ => part_law ENNReal.ofReal_ne_top hu A (hHk _)
    _ = ∑ k ∈ Finset.range (n + 1),
          n.choose k • (q ^ k * ν Sᶜ ^ (n - k) * iidLaw (Greedy.unif r) k (Hk k)) := by
        rw [Finset.sum_powerset_apply_card
          (fun k => q ^ k * ν Sᶜ ^ (n - k) * iidLaw (Greedy.unif r) k (Hk k)), Finset.card_univ,
          Fintype.card_fin]
    _ ≤ ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal C *
          (poissonMeasure r {k} * iidLaw (Greedy.unif r) k (Hk k)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have h1 := hw n hn r hrn k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
        have h0 : 0 ≤ 1 - (r / n : ℝ) := by
          rw [sub_nonneg, div_le_one hn']; linarith
        have h2 := ENNReal.ofReal_le_ofReal h1
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow h0, ENNReal.ofReal_mul hC,
          ofReal_measureReal, ENNReal.ofReal_natCast] at h2
        have h3 := mul_le_mul_left h2 (iidLaw (Greedy.unif r) k (Hk k))
        rw [nsmul_eq_mul, hSc, ← mul_assoc, ← mul_assoc (ENNReal.ofReal C)]
        exact h3
    _ ≤ ∑' k, ENNReal.ofReal C * (poissonMeasure r {k} * iidLaw (Greedy.unif r) k (Hk k)) :=
        sum_le_tsum _
    _ = ENNReal.ofReal C * poissonSample (Greedy.unif r) r H := by
        rw [ENNReal.tsum_mul_left, poissonSample, Measure.sum_apply _ hHm]
        congr 1
        refine tsum_congr fun k => ?_
        rw [smul_apply, Measure.map_apply (measurable_draw k) hHm]; rfl
    _ = _ := by rw [measure_toMeasurable]

end TameBins.Sparse.Prob
