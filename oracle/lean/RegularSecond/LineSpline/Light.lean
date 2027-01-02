module

public import RegularSecond.LineFormula.Heavy
public import RegularSecond.LineSpline.Lower

/-! # The light bins never lower the loss much

A one-sided normal tail for the bins that expect fewer than l observations, all together. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.RegularSecond.Upper (coreShort short node_tail)
open OracleCount.RegularSecond.LineFormula (heavyF mem_heavyF sq2 dev_cell)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {f : ℝ → ℝ} {h l : ℝ} {n : ℕ}

theorem light_tail_at (hf : WeakDensity f) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (n : ℕ) (h a l t : ℝ), 0 < n → 0 < h → 0 < l →
    0 ≤ t → (sampleLaw f n).real {X | LineFormula.rest f h a (heavyF f n l h a) X <
        -((t + 1 + n * h * ∫ x, f x ^ 2) / (n ^ 2 * h))} ≤
      K * √n * exp (-(t ^ 2 / (2 * (6 * l * n + 2 * n)))) := by
  have hp : IsProbabilityMeasure (Upper.dlaw f) := hf.isProbability
  obtain ⟨K, hK, H⟩ := node_tail (Upper.dlaw f)
  refine ⟨K, hK, fun n h a l t hn hh hl0 ht => ?_⟩
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hR : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hs := hasSum_mass (a := a) hh hf.integrable
  rw [hf.mass] at hs
  have hm0 (j : ℤ) := mass_nonneg (h := h) (a := a) hf.nonneg j
  have hl (j : ℤ) : (Upper.dlaw f).real (cell h a j) = mass f h a j :=
    Upper.dlaw_real_weak hf (measurableSet_cell h a j)
  set I := heavyF f n l h a with hI
  obtain ⟨J, hJ, hIJ⟩ := ((hs.eventually (lt_mem_nhds (show 1 - 1 / (n:ℝ) < 1 by
    linarith [one_div_pos.mpr hn']))).and (eventually_ge_atTop I)).exists
  have hJ1 : ∑ j ∈ J, mass f h a j ≤ 1 := sum_le_hasSum J (fun j _ => hm0 j) hs
  have hsub : J \ I ⊆ J := Finset.sdiff_subset
  have hD1 : ∑ j ∈ J \ I, mass f h a j ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hm0 j).trans hJ1
  have hsq : ∑ j ∈ I, mass f h a j ^ 2 ≤ h * ∫ x, f x ^ 2 := by
    refine ((summable_mass_sq (a := a) hh hf.sq).sum_le_tsum I fun _ _ => sq_nonneg _).trans ?_
    rw [← integral_avg_sq hh hf.sq]
    exact mul_le_mul_of_nonneg_left (integral_avg_sq_le hh hf.sq) hh.le
  have hlight (j : ℤ) (hj : j ∈ J \ I) : n * mass f h a j ≤ l := by
    have := (Finset.mem_sdiff.mp hj).2
    rw [hI, mem_heavyF hf hl0 hh, hl] at this
    exact (not_le.mp this).le
  have h1 := (H (J := J \ I) (C := cell h a) (O := ∅) (w := fun _ => 1) (V := 6 * l * n + 2 * n) (t := t) hn
    (measurableSet_cell h a) MeasurableSet.empty (fun i _ j _ hij => cell_disjoint hh hij)
    (fun _ => zero_le_one) (by positivity) (by
      simp only [hl, one_pow, one_mul]
      calc _ ≤ ∑ j ∈ J \ I, (6 * l * n + 2 * n) * mass f h a j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have := mul_le_mul_of_nonneg_right (hlight j hj) (mul_nonneg hn'.le (hm0 j))
            nlinarith
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_of_le_one_right (by positivity) hD1) ht).2
  simp only [measureReal_empty, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at h1
  have hprob := hf.isProbability_sample n
  refine (measureReal_mono fun X hX => ?_).trans h1
  left
  simp only [mem_ofPred_eq] at hX ⊢
  have hnh : 0 < (n:ℝ) ^ 2 * h := by positivity
  set y : ℤ → ℝ := fun j => (count h a X j - n * mass f h a j) ^ 2 with hy
  have h2 := (hasSum_noise (a := a) hh hf.sq hn X).mul_right ((n:ℝ) ^ 2 * h)
  have h3 := sum_le_hasSum J (fun j _ => by positivity) h2
  have h4 : ∑ j ∈ J, (count h a X j - n * mass f h a j) ^ 2 / ((n:ℝ) ^ 2 * h) * ((n:ℝ) ^ 2 * h) =
      ∑ j ∈ J, y j := Finset.sum_congr rfl fun j _ => div_mul_cancel₀ _ hnh.ne'
  rw [h4, ← Finset.sum_sdiff hIJ] at h3
  have h5 : coreShort (Upper.dlaw f) n (J \ I) (cell h a) (fun _ => 1) (draw n X) =
      n * ∑ j ∈ J \ I, mass f h a j - ∑ j ∈ J \ I, y j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_mul, short, hl, ← Upper.count_eq hh]
  have h6 : sq2 (Upper.dlaw f) I (cell h a) X =
      (∑ j ∈ I, y j) - n * (∑ j ∈ I, mass f h a j) + n * ∑ j ∈ I, mass f h a j ^ 2 := by
    rw [sq2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dev_cell hf hh, hl]; simp only [hy]; ring
  have h7 := risk_le_weak (a := a) hf hh hn
  have h8 : loss f h a X - risk f n h a ≥ noise f h a X - 1 / (n * h) := by
    rw [loss_eq hh hf.sq]; linarith
  have h9 := mul_le_mul_of_nonneg_right h8 hnh.le
  have e1 : (noise f h a X - 1 / (n * h)) * (n ^ 2 * h) = noise f h a X * (n ^ 2 * h) - n := by
    field_simp
  rw [e1] at h9
  rw [LineFormula.rest, lt_neg, div_lt_iff₀ hnh] at hX
  have e2 : -(loss f h a X - risk f n h a - 1 / ((n:ℝ) ^ 2 * h) * sq2 (Upper.dlaw f) I (cell h a) X) *
      (n ^ 2 * h) = sq2 (Upper.dlaw f) I (cell h a) X - (loss f h a X - risk f n h a) * (n ^ 2 * h) := by
    field_simp; ring
  rw [e2, h6] at hX
  rw [h5]
  have h10 := mul_lt_mul_of_pos_left hJ hn'
  rw [← Finset.sum_sdiff hIJ] at h10
  have h11 : (n:ℝ) * (1 - 1 / n) = n - 1 := by field_simp
  have h12 := mul_le_mul_of_nonneg_left hsq hn'.le
  rw [h11, mul_add] at h10
  linarith

theorem light_tail (hf : WeakDensity f) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (n : ℕ) (h l t : ℝ), 0 < n → 0 < h → 0 < l →
    0 ≤ t → (sampleLaw f n).real {X | LineFormula.rest f h 0 (heavyF f n l h 0) X <
        -((t + 1 + n * h * ∫ x, f x ^ 2) / (n ^ 2 * h))} ≤
      K * √n * exp (-(t ^ 2 / (2 * (6 * l * n + 2 * n)))) := by
  obtain ⟨K,hK,h⟩ := light_tail_at hf
  exact ⟨K,hK,fun n w => h n w 0⟩

end OracleCount.RegularSecond.LineSpline
