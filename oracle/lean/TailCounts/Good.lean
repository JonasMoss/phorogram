module

public import TailCounts.Hits
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Relative accuracy at all scales, for a positive fraction of the centres.

Centre i carries two increasing families of sets A i s j, with s the side and j the scale.
Expected counts are at most t_j = κ(1.01)^j. Centre i fails at scale j if a count misses its
mean by t_j/50 or more. Failures beyond scale J are rare in expectation. Those below scale J are
local, so their number concentrates. Neither step needs Poisson sampling or an exponential
bound. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount
open TailCounts (hits hits_deviation)

variable {α : Type*} {n : ℕ}

def scale (κ : ℝ) (j : ℕ) : ℝ := κ * (101 / 100 : ℝ) ^ j

theorem scale_pos {κ : ℝ} (hκ : 0 < κ) (j : ℕ) : 0 < scale κ j := by unfold scale; positivity

theorem scale_mono {κ : ℝ} (hκ : 0 < κ) : Monotone (scale κ) := fun _ _ h =>
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hκ.le

theorem scale_succ (κ : ℝ) (j : ℕ) : scale κ (j + 1) = 101 / 100 * scale κ j := by
  unfold scale; ring

variable [MeasurableSpace α]

/-- One of the two counts at scale j misses its mean by at least t_j/50. -/
def failsAt (ν : Measure α) (κ : ℝ) (A : Bool → ℕ → Set α) (n j : ℕ) : Set (Fin n → α) :=
  {X | ∃ s, scale κ j / 50 ≤ |hits X (A s j) - n * ν.real (A s j)|}

/-- Some scale fails. -/
def badCentre (ν : Measure α) (κ : ℝ) (A : Bool → ℕ → Set α) (n : ℕ) : Set (Fin n → α) :=
  {X | ∃ j, X ∈ failsAt ν κ A n j}

variable (ν : Measure α) {κ : ℝ}

theorem measurableSet_failsAt {A : Bool → ℕ → Set α} (hA : ∀ s j, MeasurableSet (A s j)) (j : ℕ) :
    MeasurableSet (failsAt ν κ A n j) := by
  have : failsAt ν κ A n j =
      ⋃ s, {X | scale κ j / 50 ≤ |hits X (A s j) - n * ν.real (A s j)|} := by
    ext X; simp [failsAt]
  rw [this]
  refine MeasurableSet.iUnion fun s => measurableSet_le measurable_const ?_
  exact ((measurable_hits (hA s j)).sub_const _).norm

variable [IsProbabilityMeasure ν]

theorem failsAt_prob (hκ : 0 < κ) {A : Bool → ℕ → Set α} (hA : ∀ s j, MeasurableSet (A s j))
    (hm : ∀ s j, n * ν.real (A s j) ≤ scale κ j) (j : ℕ) :
    sampleLaw n ν (failsAt ν κ A n j) ≤ ENNReal.ofReal (10000 / scale κ j) := by
  have : failsAt ν κ A n j =
      ⋃ s, {X | scale κ j / 50 ≤ |hits X (A s j) - n * ν.real (A s j)|} := by
    ext X; simp [failsAt]
  rw [this]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype, Fintype.sum_bool]
  have ht := scale_pos hκ j
  refine (add_le_add (hits_deviation ν (hA true j) ht (hm true j))
    (hits_deviation ν (hA false j) ht (hm false j))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

theorem fails_tail_prob (hκ : 0 < κ) {A : Bool → ℕ → Set α} (hA : ∀ s j, MeasurableSet (A s j))
    (hm : ∀ s j, n * ν.real (A s j) ≤ scale κ j) (J : ℕ) :
    sampleLaw n ν (⋃ j, failsAt ν κ A n (J + j)) ≤ ENNReal.ofReal (1010000 / scale κ J) := by
  have hJ := scale_pos hκ J
  have hterm (j : ℕ) : 10000 / scale κ (J + j) = 10000 / scale κ J * (100 / 101 : ℝ) ^ j := by
    have : scale κ (J + j) = scale κ J * (101 / 100 : ℝ) ^ j := by unfold scale; ring
    rw [this, show (100 / 101 : ℝ) = (101 / 100)⁻¹ by norm_num, inv_pow]
    field_simp
  have hs : HasSum (fun j : ℕ => 10000 / scale κ (J + j)) (1010000 / scale κ J) := by
    simp_rw [hterm]
    have := (hasSum_geometric_of_lt_one (r := (100 / 101 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (10000 / scale κ J)
    convert this using 1
    norm_num; ring
  refine (measure_iUnion_le _).trans ?_
  refine (tsum_le_tsum fun j => failsAt_prob ν hκ hA hm (J + j)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by have := scale_pos hκ (J + j); positivity)
    hs.summable, hs.tsum_eq]

/-- All but half of the centres are accurate at every scale, outside an event of small probability.
H bounds how many of the local windows up to scale J contain a given point. -/
theorem many_good (hκ : 8080000 ≤ κ) {A : ℕ → Bool → ℕ → Set α}
    (hA : ∀ i s j, MeasurableSet (A i s j))
    (hm : ∀ i s j, n * ν.real (A i s j) ≤ scale κ j) (J : ℕ) {H : ℝ} {N : ℕ} (hN : 0 < N)
    (hH : ∀ y, ∑ i ∈ Finset.range N,
      (⋃ j ∈ Finset.range J, ⋃ s, A i s j).indicator (fun _ => (1 : ℝ)) y ≤ H) :
    sampleLaw n ν {X | (N : ℝ) / 2 ≤
        ∑ i ∈ Finset.range N, (badCentre ν κ (A i) n).indicator (fun _ => (1 : ℝ)) X} ≤
      ENNReal.ofReal (4040000 / scale κ J) + ENNReal.ofReal (256 * H * J * scale κ J / N) := by
  have hκ0 : 0 < κ := by linarith
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let T : ℕ → Set (Fin n → α) := fun i => ⋃ j, failsAt ν κ (A i) n (J + j)
  let G : ℕ → Set (Fin n → α) := fun i => ⋃ j ∈ Finset.range J, failsAt ν κ (A i) n j
  let W : ℕ → Set α := fun i => ⋃ j ∈ Finset.range J, ⋃ s, A i s j
  have hTm (i) : MeasurableSet (T i) :=
    MeasurableSet.iUnion fun j => measurableSet_failsAt ν (hA i) _
  have hGm (i) : MeasurableSet (G i) :=
    Finset.measurableSet_biUnion _ fun j _ => measurableSet_failsAt ν (hA i) _
  have hWm (i) : MeasurableSet (W i) :=
    Finset.measurableSet_biUnion _ fun j _ => MeasurableSet.iUnion fun s => hA i s j
  have hbad (i) (X : Fin n → α) (hX : X ∈ badCentre ν κ (A i) n) : X ∈ G i ∨ X ∈ T i := by
    obtain ⟨j, hj⟩ := hX
    rcases lt_or_ge j J with h | h
    · exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr h, hj⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨j - J, by rwa [Nat.add_sub_cancel' h]⟩)
  have h1 := count_markov (sampleLaw n ν) (N := N) hTm (a := N / 4) (by positivity)
    fun i _ => fails_tail_prob ν hκ0 (hA i) (hm i) J
  have hGp (i) : sampleLaw n ν (G i) ≤ ENNReal.ofReal (1 / 8) := by
    refine (measure_mono (t := ⋃ j, failsAt ν κ (A i) n (0 + j)) ?_).trans
      ((fails_tail_prob ν hκ0 (hA i) (hm i) 0).trans (ENNReal.ofReal_le_ofReal ?_))
    · refine iUnion₂_subset fun j _ => ?_
      exact subset_iUnion_of_subset j (by rw [zero_add])
    · rw [div_le_div_iff₀ (scale_pos hκ0 0) (by norm_num)]
      simp only [scale, pow_zero]; linarith
  have hWv (i) : n * ν.real (W i) ≤ 2 * J * scale κ J := by
    have : ν.real (W i) ≤ ∑ j ∈ Finset.range J, ∑ s, ν.real (A i s j) :=
      (measureReal_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun j _ => measureReal_iUnion_fintype_le _)
    refine (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun _ => 2 * scale κ J) fun j hj => ?_).trans (le_of_eq ?_)
    · rw [Finset.mul_sum, Fintype.sum_bool]
      have := scale_mono hκ0 (Finset.mem_range.mp hj).le
      linarith [hm i true j, hm i false j]
    · simp; ring
  have hloc (i) (X : Fin n → α) (k : Fin n) (y : α) (hx : X k ∉ W i) (hy : y ∉ W i) :
      X ∈ G i ↔ Function.update X k y ∈ G i := by
    simp only [G, mem_iUnion]
    refine exists_congr fun j => exists_congr fun hj => exists_congr fun s => ?_
    have nx : X k ∉ A i s j := fun h => hx (mem_iUnion₂.mpr ⟨j, hj, mem_iUnion.mpr ⟨s, h⟩⟩)
    have ny : y ∉ A i s j := fun h => hy (mem_iUnion₂.mpr ⟨j, hj, mem_iUnion.mpr ⟨s, h⟩⟩)
    have := hits_update X (A i s j) k y
    rw [indicator_of_notMem nx, indicator_of_notMem ny, sub_self, sub_eq_zero] at this
    rw [this]
  have h2 := count_concentrated ν hGm hWm hloc hH hWv hN hGp
  have hsub : {X | (N : ℝ) / 2 ≤
        ∑ i ∈ Finset.range N, (badCentre ν κ (A i) n).indicator (fun _ => (1 : ℝ)) X} ⊆
      {X | (N : ℝ) / 4 ≤ ∑ i ∈ Finset.range N, (T i).indicator (fun _ => (1 : ℝ)) X} ∪
      {X | (N : ℝ) / 4 ≤ ∑ i ∈ Finset.range N, (G i).indicator (fun _ => (1 : ℝ)) X} := by
    intro X hX
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hn hX
    have : ∑ i ∈ Finset.range N, (badCentre ν κ (A i) n).indicator (fun _ => (1 : ℝ)) X ≤
        ∑ i ∈ Finset.range N, (T i).indicator (fun _ => (1 : ℝ)) X +
        ∑ i ∈ Finset.range N, (G i).indicator (fun _ => (1 : ℝ)) X := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have g0 := indicator_one_nonneg (G i) X
      have t0 := indicator_one_nonneg (T i) X
      by_cases hb : X ∈ badCentre ν κ (A i) n
      · rw [indicator_of_mem hb]
        rcases hbad i X hb with h | h
        · rw [indicator_of_mem h]; linarith
        · rw [indicator_of_mem h]; linarith
      · rw [indicator_of_notMem hb]; linarith
    linarith [hn.1, hn.2]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (h1.trans ?_) (h2.trans ?_)))
  · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have := scale_pos hκ0 J
    field_simp; norm_num
  · exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end OracleCount
