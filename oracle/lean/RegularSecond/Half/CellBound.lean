module

public import RegularSecond.Half.CellTail

/-! # The gain in one cell of the mesh

The tail bound for the cores, and the comparison of any partition with the cores. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {ι : Type*} {μ : Measure ℝ}

/-- The size of the gain at level s, for bins with at most m expected observations each and L in
total. -/
def gainBound (s m L : ℝ) : ℝ := 4 * √(s * (m * L)) + 4 * (s * m)

theorem exists_tilt {s m L : ℝ} (hs : 0 ≤ s) (hm : 0 < m) (hL : 0 < L) :
    ∃ t, 0 ≤ t ∧ 2 * t * m ≤ 1 ∧ -t * gainBound s m L + (2 * t ^ 2 * (m * L) + 2) ≤ 2 - 2 * s := by
  have hmL : 0 < m * L := by positivity
  have hq := sq_sqrt (show 0 ≤ s * (m * L) by positivity)
  set q := √(s * (m * L))
  have hq0 : 0 ≤ q := sqrt_nonneg _
  unfold gainBound
  rcases le_total (2 * q * m) (m * L) with h | h
  · refine ⟨q / (m * L), by positivity, ?_, ?_⟩
    · rw [show 2 * (q / (m * L)) * m = 2 * q * m / (m * L) by ring]
      exact (div_le_one hmL).mpr h
    · have e1 : q / (m * L) * q = s := by field_simp; linarith
      have e2 : (q / (m * L)) ^ 2 * (m * L) = s := by field_simp; linarith
      have : 0 ≤ q / (m * L) * (s * m) := by positivity
      nlinarith
  · refine ⟨1 / (2 * m), by positivity, le_of_eq (by field_simp), ?_⟩
    have e1 : 1 / (2 * m) * (s * m) = s / 2 := by field_simp
    have e2 : (1 / (2 * m)) ^ 2 * (m * L) ≤ 1 / (2 * m) * q := by
      rw [show (1 / (2 * m)) ^ 2 * (m * L) = 1 / (2 * m) * (m * L / (2 * m)) by field_simp]
      gcongr
      rw [div_le_iff₀ (by positivity)]
      linarith
    have : 0 ≤ 1 / (2 * m) * q := by positivity
    nlinarith

/-- **One cell.** The gain of the cores exceeds the bound at level s with probability of order
$\sqrt n\,e^{-2s}$. -/
theorem core_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ι : Type} {n : ℕ} {J : Finset ι} {C : ι → Set ℝ} {O : Set ℝ} {s m L : ℝ}, 0 < n →
    (∀ j, MeasurableSet (C j)) → MeasurableSet O →
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (C i) (C j)) → (∀ j ∈ J, Disjoint (C j) O) →
    0 ≤ s → 0 < m → 0 < L →
    (∀ j ∈ J, n * μ.real (C j) ≤ m) → ∑ j ∈ J, n * μ.real (C j) ≤ L → n * μ.real O ≤ 1 →
    (iidLaw μ n).real {x | gainBound s m L ≤ coreSum μ n J C O m (draw n x)} ≤
      K * √n * exp (-2 * s) := by
  obtain ⟨K, hK, h⟩ := iid_transfer μ
  refine ⟨K * exp 2, by positivity, ?_⟩
  intro ι n J C O s m L hn hC hO hd hCO hs hm0 hL0 hm hL hOm
  obtain ⟨t, ht, htm, he⟩ := exists_tilt hs hm0 hL0
  have hmeas : MeasurableSet {w | gainBound s m L ≤ coreSum μ n J C O m w} :=
    measurableSet_le measurable_const (measurable_coreSum hC hO)
  refine ((h n hn).1 _ hmeas).trans ?_
  obtain ⟨hi, hg⟩ := coreSum_mgf (L := L) hC hO hd hCO hm0.le hm hL hOm ht htm
  have h1 := (measure_ge_le_exp_mul_mgf (gainBound s m L) ht hi).trans
    (mul_le_mul_of_nonneg_left hg (exp_pos _).le)
  rw [← exp_add] at h1
  have h2 := h1.trans (exp_le_exp.mpr he)
  calc _ ≤ K * √n * exp (2 - 2 * s) := by gcongr
    _ = _ := by rw [show 2 - 2 * s = 2 + -2 * s by ring, exp_add]; ring

theorem countIn_disjoint {J : Finset ι} {S : ι → Set ℝ} {O : Set ℝ}
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j)) (hO : ∀ j ∈ J, S j ⊆ O) (w : Batch) :
    ∑ j ∈ J, countIn (S j) w ≤ countIn O w := by
  classical
  unfold countIn
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : ∃ j ∈ J, w.2 i ∈ S j
  · obtain ⟨j, hj, hx⟩ := h
    rw [Finset.sum_eq_single_of_mem j hj fun k hk hkj =>
      ite_eq_right fun hx' => Set.disjoint_left.mp (hd k hk j hj hkj) hx' hx]
    rw [ite_eq_left hx, ite_eq_left (hO j hj hx)]
  · push Not at h
    rw [Finset.sum_eq_zero fun j hj => ite_eq_right (h j hj)]
    exact Nat.zero_le _

theorem countIn_le (S : Set ℝ) (w : Batch) : countIn S w ≤ w.1 := by
  classical
  unfold countIn
  calc _ ≤ ∑ _i : Fin w.1, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = _ := by simp

theorem countIn_diff {S T : Set ℝ} (h : S ⊆ T) (w : Batch) :
    countIn T w = countIn S w + countIn (T \ S) w := by
  classical
  unfold countIn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : w.2 i ∈ S
  · simp [h1, h h1]
  · simp [h1]

/-- **Comparison with the cores.** Every partition in the cell gains at most the core sum, up to a
term for the difference in probabilities. -/
theorem gain_le_core [IsFiniteMeasure μ] {n : ℕ} {J : Finset ι} {B C : ι → Set ℝ} {O : Set ℝ}
    {m κ : ℝ} (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j)) (hC : ∀ j ∈ J, C j ⊆ B j)
    (hO : ∀ j ∈ J, B j \ C j ⊆ O) (hm : ∀ j ∈ J, n * μ.real (B j) ≤ m) (hm0 : 0 ≤ m)
    (hκ : ∀ j ∈ J, n * μ.real (B j) - n * μ.real (C j) ≤ κ) (hκ0 : 0 ≤ κ) (x : Fin n → ℝ) :
    ∑ j ∈ J, binGain (n * μ.real (B j)) (countIn (B j) (draw n x)) ≤
      coreSum μ n J C O m (draw n x) + 2 * κ * n := by
  have h1 : ∀ j ∈ J, binGain (n * μ.real (B j)) (countIn (B j) (draw n x)) ≤
      binGain (n * μ.real (C j)) (countIn (C j) (draw n x)) +
        2 * m * countIn (B j \ C j) (draw n x) + 2 * κ * countIn (C j) (draw n x) := by
    intro j hj
    rw [countIn_diff (hC j hj)]
    refine (binGain_add_le (l' := n * μ.real (C j)) (by positivity)
      (mul_le_mul_of_nonneg_left (measureReal_mono (hC j hj)) (Nat.cast_nonneg n)) _ _).trans ?_
    have := hm j hj
    have := hκ j hj
    gcongr
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, coreSum]
  have h2 : ∑ j ∈ J, (countIn (B j \ C j) (draw n x) : ℝ) ≤ countIn O (draw n x) := by
    exact_mod_cast countIn_disjoint
      (fun i hi j hj hij => (hd i hi j hj hij).mono sdiff_subset sdiff_subset) hO (draw n x)
  have h3 : ∑ j ∈ J, (countIn (C j) (draw n x) : ℝ) ≤ n := by
    exact_mod_cast (countIn_disjoint
      (fun i hi j hj hij => (hd i hi j hj hij).mono (hC i hi) (hC j hj))
      (fun j _ => subset_univ (C j)) (draw n x)).trans (countIn_le _ _)
  gcongr

theorem count_eq {n : ℕ} {h a : ℝ} (hh : 0 < h) (X : Fin n → ℝ) (j : ℤ) :
    count h a X j = countIn (cell h a j) (draw n X) := by
  classical
  unfold count countIn draw
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by simp only [bin_eq_iff hh]

end OracleCount.RegularSecond
