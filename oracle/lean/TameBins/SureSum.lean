module

public import TameBins.EnvelopeZone
public import AlmostSure.Hoeffding
import Mathlib.Tactic

/-!
# Sums of local numbers

Lemma 8 of `oracle/notes/tame-almost-sure.md`. `W i` depends on the observations in the interval `A i`,
and the `k`-th moment of `W i` in the Poisson model is at most `a * s i ^ k`. The sets `A i` are
disjoint. Then the sum of the `W i` is close to a number (`sum_dev`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount (Batch draw poissonSample iidLaw)
open OracleCount.CLT (countField countField_le field_iIndep)

variable {ι : Type*} {A : ι → Set ℝ} {W : ι → Batch → ℝ} {s : ι → ℝ} {a l t : ℝ} {k : ℕ}

/-- The number that belongs to the sum. -/
def centre (μ : Measure ℝ) (n : ℕ) (I : Finset ι) (W : ι → Batch → ℝ) (s : ι → ℝ) (l : ℝ) : ℝ :=
  ∑ i ∈ I, ∫ w, min (W i w) (l * s i) ∂poissonSample μ n

theorem field_meas {α : Type*} [MeasurableSpace α] {S : Set ℝ} {φ : Batch → α}
    (h : Measurable[countField S] φ) : Measurable φ := h.mono (countField_le S) le_rfl

/-- **Hoeffding's inequality** for functions of the data in disjoint sets. -/
theorem local_hoeffding (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0) (I : Finset ι)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j)) {Y : ι → Batch → ℝ} {R : ι → ℝ}
    (hm : ∀ i ∈ I, Measurable[countField (A i)] (Y i)) (hY : ∀ i ∈ I, ∀ w, |Y i w| ≤ R i) {V : ℝ}
    (hV : ∑ i ∈ I, R i ^ 2 ≤ V) (ht : 0 ≤ t) :
    (poissonSample μ r).real {w | t ≤ |∑ i ∈ I, Y i w -
      ∑ i ∈ I, ∫ w', Y i w' ∂poissonSample μ r|} ≤ 2 * Real.exp (-t^2/(2*V)) := by
  have hV0 : 0 ≤ V := (Finset.sum_nonneg fun J _ => sq_nonneg _).trans hV
  -- one side, for Y and for -Y
  have key (Z : ι → Batch → ℝ) (hZm : ∀ i ∈ I, Measurable[countField (A i)] (Z i))
      (hZ : ∀ i ∈ I, ∀ w, |Z i w| ≤ R i) : (poissonSample μ r).real {w | t ≤ ∑ i ∈ I, (Z i w -
        ∫ w', Z i w' ∂poissonSample μ r)} ≤ Real.exp (-t^2/(2*V)) := by
    have h0 : iIndepFun (fun (i : I) w => Z i w) (poissonSample μ r) :=
      (iIndepFun_iff_iIndep _ _ _).mpr (iIndep_of_iIndep_of_le
        (field_iIndep μ r (A := fun i : I => A i) fun i j hij => hd i i.2 j j.2 fun h => hij
          (Subtype.ext h)) fun i => (hZm i i.2).comap_le)
    have h1 : iIndepFun (fun (i : I) w => Z i w - ∫ w', Z i w' ∂poissonSample μ r)
        (poissonSample μ r) :=
      h0.comp (fun i x => x - ∫ w', Z i w' ∂poissonSample μ r) fun i => measurable_id.sub_const _
    have h2 (i : I) (_ : i ∈ (Finset.univ : Finset I)) := hasSubgaussianMGF_of_mem_Icc
      (μ := poissonSample μ r) (field_meas (hZm i i.2)).aemeasurable
      (Eventually.of_forall fun w => abs_le.mp (hZ i i.2 w))
    have h3 := HasSubgaussianMGF.sum_of_iIndepFun h1 h2
    have h4 : HasSubgaussianMGF (fun w => ∑ i ∈ I, (Z i w - ∫ w', Z i w' ∂poissonSample μ r))
        ⟨V, hV0⟩ (poissonSample μ r) := by
      have e : (fun w => ∑ i ∈ I, (Z i w - ∫ w', Z i w' ∂poissonSample μ r)) =
          fun w => ∑ i : I, (Z i w - ∫ w', Z i w' ∂poissonSample μ r) := by
        funext w
        exact (Finset.sum_coe_sort I fun i => Z i w - ∫ w', Z i w' ∂poissonSample μ r).symm
      rw [e]
      refine ⟨h3.1, fun x => (h3.2 x).trans (Real.exp_le_exp.mpr ?_)⟩
      have h5 : ((∑ i : I, (‖R i - -R i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) ≤ V := by
        refine le_of_eq_of_le ?_ hV
        push_cast
        rw [← Finset.sum_coe_sort I]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_of_nonneg (by
          linarith [(abs_nonneg _).trans (hZ i i.2 ⟨0, Fin.elim0⟩)])]
        ring
      change _ ≤ V * x^2 / 2
      gcongr
    exact h4.measure_ge_le ht
  have k1 := key Y hm hY
  have k2 := key (fun i w => -Y i w) (fun i hi => (hm i hi).neg)
    (fun i hi w => by rw [abs_neg]; exact hY i hi w)
  simp only [integral_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at k1 k2
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    ((add_le_add k1 k2).trans_eq (two_mul _).symm))
  refine measureReal_mono fun w hw => ?_
  rcases le_abs.mp (mem_ofPred.mp hw) with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    simp only [mem_ofPred]; linarith

/-- **Lemma 8 in the Poisson model.** -/
theorem poisson_dev (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (I : Finset ι)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j))
    (hm : ∀ i ∈ I, Measurable[countField (A i)] (W i)) (h0 : ∀ i ∈ I, ∀ w, 0 ≤ W i w)
    (hs : ∀ i ∈ I, 0 < s i) (hl : 0 < l)
    (hi : ∀ i ∈ I, Integrable (fun w => W i w ^ k) (poissonSample μ n))
    (hk : ∀ i ∈ I, ∫ w, W i w ^ k ∂poissonSample μ n ≤ a * s i ^ k) (ht : 0 ≤ t) {V : ℝ}
    (hV : l ^ 2 * ∑ i ∈ I, s i ^ 2 ≤ V) :
    (poissonSample μ n).real {w | t ≤ |∑ i ∈ I, W i w - centre μ n I W s l|} ≤
      I.card * (a * l⁻¹ ^ k) + 2 * Real.exp (-t^2/(2*V)) := by
  have hls (i) (hi : i ∈ I) : 0 < l * s i := mul_pos hl (hs i hi)
  have h1 := local_hoeffding μ n I hd (Y := fun i w => min (W i w) (l * s i))
    (R := fun i => l * s i) (fun i hi => (hm i hi).min measurable_const) (fun i hi w => by
      rw [abs_of_nonneg (le_min (h0 i hi w) (hls i hi).le)]; exact min_le_right _ _)
    (V := V) (by simpa only [mul_pow, Finset.mul_sum] using hV) ht
  have h2 (i) (hiI : i ∈ I) : (poissonSample μ n).real {w | l * s i ≤ W i w} ≤ a * l⁻¹ ^ k := by
    have h3 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun w => pow_nonneg (h0 i hiI w) k)
      (hi i hiI) ((l * s i) ^ k)
    have h4 : (poissonSample μ n).real {w | l * s i ≤ W i w} ≤
        (poissonSample μ n).real {w | (l * s i) ^ k ≤ W i w ^ k} :=
      measureReal_mono fun w (hw : _ ≤ _) => show _ ≤ _ from pow_le_pow_left₀ (hls i hiI).le hw k
    have h5 : 0 < (l * s i) ^ k := pow_pos (hls i hiI) k
    refine le_of_mul_le_mul_left ?_ h5
    calc _ ≤ _ := mul_le_mul_of_nonneg_left h4 h5.le
      _ ≤ _ := h3
      _ ≤ a * s i ^ k := hk i hiI
      _ = _ := by rw [mul_pow, inv_pow]; field_simp
  have h3 : {w | t ≤ |∑ i ∈ I, W i w - centre μ n I W s l|} ⊆
      (⋃ i ∈ I, {w | l * s i ≤ W i w}) ∪ {w | t ≤ |∑ i ∈ I, min (W i w) (l * s i) -
        ∑ i ∈ I, ∫ w', min (W i w') (l * s i) ∂poissonSample μ n|} := by
    intro w hw
    by_contra h4
    simp only [mem_union, mem_iUnion, not_or, not_exists, mem_ofPred_eq, not_le] at h4
    have h5 : ∑ i ∈ I, W i w = ∑ i ∈ I, min (W i w) (l * s i) :=
      Finset.sum_congr rfl fun i hi => (min_eq_left (h4.1 i hi).le).symm
    have hw : t ≤ |∑ i ∈ I, W i w - centre μ n I W s l| := hw
    rw [h5] at hw
    exact h4.2.not_ge hw
  refine (measureReal_mono h3).trans ((measureReal_union_le _ _).trans (add_le_add ?_ h1))
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h2).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The number is at most of the size of the sum of the `s i`. -/
theorem centre_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (I : Finset ι) {a : ℝ}
    (h0 : ∀ i ∈ I, ∀ w, 0 ≤ W i w) (hs : ∀ i ∈ I, 0 < s i) (hl : 0 < l)
    (hi : ∀ i ∈ I, Integrable (fun w => W i w ^ 2) (poissonSample μ n))
    (hk : ∀ i ∈ I, ∫ w, W i w ^ 2 ∂poissonSample μ n ≤ a * s i ^ 2) :
    centre μ n I W s l ≤ (1 + a) * ∑ i ∈ I, s i := by
  rw [centre, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hiI => ?_
  have h1 := hs i hiI
  have h2 : ∀ w, min (W i w) (l * s i) ≤ s i + W i w ^ 2 / s i := fun w => by
    refine (min_le_left _ _).trans ?_
    rw [← sub_le_iff_le_add', le_div_iff₀ h1]
    nlinarith [sq_nonneg (W i w - s i), sq_nonneg (W i w)]
  refine (integral_mono_of_nonneg (.of_forall fun w => le_min (h0 i hiI w)
    (mul_pos hl h1).le) ((integrable_const _).add ((hi i hiI).div_const _))
      (.of_forall h2)).trans ?_
  refine (integral_add (integrable_const _) ((hi i hiI).div_const _)).trans_le ?_
  rw [integral_div]
  simp only [integral_const, probReal_univ, one_smul]
  have h3 : (∫ w, W i w ^ 2 ∂poissonSample μ n) / s i ≤ a * s i := by
    rw [div_le_iff₀ h1]; exact (hk i hiI).trans_eq (by ring)
  linarith

end TameBins.Sure
