module

public import EqualSpacing.Basic
public import EqualSpacing.Plancherel
import Mathlib.Tactic

/-! # The chance to visit a set

`hits B g m x` is the chance that x + S_k is in B for some k ≤ m. `hit B q g x` is its mean over a
geometric number m of steps. This function h is 1 on B, and h(x) = q E h'(x + √g_1 Z) off B, where
h' is the same function with the gaps shifted by one (`hit_step`). -/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.EqualSpacing

variable {B : Set ℝ} {m : ℕ} {q : ℝ}

/-! ### A fixed number of steps -/

/-- The pairs of a starting point and a noise for which the walk visits B. -/
def visitSet (B : Set ℝ) (g : Fin m → ℝ) : Set (ℝ × (Fin m → ℝ)) :=
  {p | ∃ k, p.1 + walk g p.2 k ∈ B}

theorem measurableSet_visit (hB : MeasurableSet B) (g : Fin m → ℝ) :
    MeasurableSet (visitSet B g) := by
  simp only [visitSet, Set.ofPred_exists]
  exact .iUnion fun k => (show Measurable fun p : ℝ × (Fin m → ℝ) => p.1 + walk g p.2 k by
    fun_prop) hB

/-- The swept set is made of m + 1 copies of B. -/
theorem visit_le (hB : MeasurableSet B) (g : Fin m → ℝ) :
    (volume.prod (noise m)) (visitSet B g) ≤ (m + 1) * volume B := by
  have h1 : ∀ k, MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 + walk g p.2 k ∈ B} := fun k =>
    (show Measurable fun p : ℝ × (Fin m → ℝ) => p.1 + walk g p.2 k by fun_prop) hB
  simp only [visitSet, Set.ofPred_exists]
  refine (measure_iUnion_le _).trans ?_
  have h2 : ∀ k, (volume.prod (noise m)) {p | p.1 + walk g p.2 k ∈ B} = volume B := fun k => by
    rw [Measure.prod_apply_symm (h1 k)]
    have (z : Fin m → ℝ) : volume ((fun x => (x, z)) ⁻¹' {p | p.1 + walk g p.2 k ∈ B}) =
        volume B := measure_preimage_add_right volume (walk g z k) B
    exact (lintegral_congr this).trans (by simp)
  simp [h2]

/-- The chance that the walk with gaps g 0, ..., g (m-1) started at x visits B. -/
def hits (B : Set ℝ) (g : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (noise m).real {z | ∃ k, x + walk (fun j : Fin m => g j) z k ∈ B}

theorem hits_nonneg (g : ℕ → ℝ) (x : ℝ) : 0 ≤ hits B g m x := measureReal_nonneg
theorem hits_le_one (g : ℕ → ℝ) (x : ℝ) : hits B g m x ≤ 1 := measureReal_le_one

theorem hits_mem (g : ℕ → ℝ) {x : ℝ} (hx : x ∈ B) : hits B g m x = 1 := by
  have : {z : Fin m → ℝ | ∃ k, x + walk (fun j : Fin m => g j) z k ∈ B} = Set.univ :=
    Set.eq_univ_of_forall fun z => ⟨0, by simpa using hx⟩
  rw [hits, this, probReal_univ]

theorem hits_zero (g : ℕ → ℝ) {x : ℝ} (hx : x ∉ B) : hits B g 0 x = 0 := by
  have : {z : Fin 0 → ℝ | ∃ k, x + walk (fun j : Fin 0 => g j) z k ∈ B} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro k
    rw [Fin.fin_one_eq_zero k]
    simpa using hx
  rw [hits, this, measureReal_empty]

/-- Off B the first step must be taken. -/
theorem hits_succ (hB : MeasurableSet B) (g : ℕ → ℝ) {x : ℝ} (hx : x ∉ B) :
    hits B g (m + 1) x = smooth (g 0) (hits B (fun j => g (j + 1)) m) x := by
  set g' : Fin (m + 1) → ℝ := fun j => g j
  have hS := measurable_prodMk_left (x := x) (measurableSet_visit hB g')
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) 0).symm
  have h1 : hits B g (m + 1) x =
      ((gaussianReal 0 1).prod (noise m)).real
        {p | ∃ k, x + √(g 0) * p.1 + walk (Fin.tail g') p.2 k ∈ B} := by
    rw [hits, measureReal_def, measureReal_def]
    congr 1
    refine (e.measure_preimage hS.nullMeasurableSet).symm.trans ?_
    congr 1
    ext p
    simp only [visitSet, Set.mem_preimage, Set.mem_ofPred_eq, Fin.exists_fin_succ, walk_zero,
      add_zero, hx, false_or, walk_succ]
    simp [MeasurableEquiv.piFinSuccAbove, add_assoc, g']
  have hT : MeasurableSet {p : ℝ × (Fin m → ℝ) |
      ∃ k, x + √(g 0) * p.1 + walk (Fin.tail g') p.2 k ∈ B} := by
    simp only [Set.ofPred_exists]
    exact .iUnion fun k => (show Measurable fun p : ℝ × (Fin m → ℝ) =>
      x + √(g 0) * p.1 + walk (Fin.tail g') p.2 k by fun_prop) hB
  rw [h1, measureReal_def, Measure.prod_apply hT, smooth, ← integral_toReal]
  · rfl
  · exact (measurable_measure_prodMk_left hT).aemeasurable
  · exact .of_forall fun y => measure_lt_top _ _

theorem measurable_hits (hB : MeasurableSet B) (g : ℕ → ℝ) (m : ℕ) : Measurable (hits B g m) :=
  (measurable_measure_prodMk_left
    (measurableSet_visit hB fun j : Fin m => g j)).ennreal_toReal

theorem visit_ne_top (hB : MeasurableSet B) (hB' : volume B ≠ ⊤) (g : Fin m → ℝ) :
    (volume.prod (noise m)) (visitSet B g) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hB') (visit_le hB g)

theorem integrable_hits (hB : MeasurableSet B) (hB' : volume B ≠ ⊤) (g : ℕ → ℝ) (m : ℕ) :
    Integrable (hits B g m) :=
  Measure.integrable_measure_prodMk_left (measurableSet_visit hB fun j : Fin m => g j)
    (visit_ne_top hB hB' _)

/-- The integral of the chance to visit B is the mean length of the swept set. -/
theorem integral_hits (hB : MeasurableSet B) (hB' : volume B ≠ ⊤) (g : ℕ → ℝ) (m : ℕ) :
    ∫ x, hits B g m x = meanSwept B fun j : Fin m => g j := by
  have hS := measurableSet_visit hB fun j : Fin m => g j
  have hT := visit_ne_top hB hB' fun j : Fin m => g j
  have h1 := hT
  rw [Measure.prod_apply hS] at h1
  have h2 := hT
  rw [Measure.prod_apply_symm hS] at h2
  have e1 : ∫ x, hits B g m x =
      ((volume.prod (noise m)) (visitSet B fun j : Fin m => g j)).toReal := by
    rw [Measure.prod_apply hS, ← integral_toReal]
    · rfl
    · exact (measurable_measure_prodMk_left hS).aemeasurable
    · exact ae_lt_top (measurable_measure_prodMk_left hS) h1
  rw [e1, Measure.prod_apply_symm hS, ← integral_toReal]
  · rfl
  · exact (measurable_measure_prodMk_right hS).aemeasurable
  · exact ae_lt_top (measurable_measure_prodMk_right hS) h2

theorem meanSwept_le (hB : MeasurableSet B) (hB' : volume B ≠ ⊤) (g : ℕ → ℝ) (m : ℕ) :
    meanSwept B (fun j : Fin m => g j) ≤ (m + 1) * volume.real B := by
  have hS := measurableSet_visit hB fun j : Fin m => g j
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) hB')
    (visit_le hB fun j : Fin m => g j)
  have hT := visit_ne_top hB hB' fun j : Fin m => g j
  rw [Measure.prod_apply_symm hS] at hT h
  rw [← integral_toReal (measurable_measure_prodMk_right hS).aemeasurable
    (ae_lt_top (measurable_measure_prodMk_right hS) hT)] at h
  refine h.trans_eq ?_
  rw [ENNReal.toReal_mul]
  norm_cast

/-! ### A geometric number of steps -/

/-- A sum of nonnegative integrable functions with a finite sum of integrals is integrable. -/
theorem integrable_tsum {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : ℕ → α → ℝ}
    (hm : ∀ n, Measurable (F n)) (h0 : ∀ n x, 0 ≤ F n x) (hs : ∀ x, Summable fun n => F n x)
    (hi : ∀ n, Integrable (F n) μ) (hsum : Summable fun n => ∫ x, F n x ∂μ) :
    Measurable (fun x => ∑' n, F n x) ∧ Integrable (fun x => ∑' n, F n x) μ := by
  have h1 : Measurable fun x => ∑' n, F n x := by
    refine measurable_of_tendsto_metrizable (f := fun N x => ∑ n ∈ range N, F n x)
      (fun N => by fun_prop) (tendsto_pi_nhds.2 fun x => (hs x).hasSum.tendsto_sum_nat)
  refine ⟨h1, h1.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => tsum_nonneg fun n => h0 n x)]
  simp_rw [ENNReal.ofReal_tsum_of_nonneg (fun n => h0 n _) (hs _)]
  rw [lintegral_tsum fun n => (hm n).ennreal_ofReal.aemeasurable]
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (.of_forall fun x => h0 _ x)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (h0 n)) hsum]
  exact ENNReal.ofReal_lt_top

/-- The mean of `hits` over a number m of steps with P(m = k) = (1-q) q^k. -/
def hit (B : Set ℝ) (q : ℝ) (g : ℕ → ℝ) (x : ℝ) : ℝ := ∑' m, (1 - q) * q ^ m * hits B g m x

theorem hasSum_weight (hq : 0 < q) (hq1 : q < 1) : HasSum (fun m => (1 - q) * q ^ m) 1 := by
  have h := (hasSum_geometric_of_lt_one hq.le hq1).mul_left (1 - q)
  rwa [mul_inv_cancel₀ (by linarith)] at h

theorem summable_weight_mul (hq : 0 < q) (hq1 : q < 1) (C : ℝ) :
    Summable fun m : ℕ => (1 - q) * q ^ m * ((m + 1) * C) := by
  have h1 : Summable fun m : ℕ => (m : ℝ) ^ 1 * q ^ m :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hq.le])
  have h2 := (summable_geometric_of_lt_one hq.le hq1)
  refine ((h1.add h2).mul_left ((1 - q) * C)).congr fun m => by ring

theorem weight_nonneg (hq : 0 < q) (hq1 : q < 1) (m : ℕ) : 0 ≤ (1 - q) * q ^ m :=
  mul_nonneg (by linarith) (by positivity)

section
variable (hq : 0 < q) (hq1 : q < 1)
include hq hq1

theorem summable_hit (g : ℕ → ℝ) (x : ℝ) : Summable fun m => (1 - q) * q ^ m * hits B g m x :=
  .of_nonneg_of_le (fun m => mul_nonneg (weight_nonneg hq hq1 m) (hits_nonneg g x))
    (fun m => mul_le_of_le_one_right (weight_nonneg hq hq1 m) (hits_le_one g x))
    (hasSum_weight hq hq1).summable

theorem hit_nonneg (g : ℕ → ℝ) (x : ℝ) : 0 ≤ hit B q g x :=
  tsum_nonneg fun m => mul_nonneg (weight_nonneg hq hq1 m) (hits_nonneg g x)

theorem hit_le_one (g : ℕ → ℝ) (x : ℝ) : hit B q g x ≤ 1 := by
  rw [← (hasSum_weight hq hq1).tsum_eq]
  exact (summable_hit hq hq1 g x).tsum_le_tsum
    (fun m => mul_le_of_le_one_right (weight_nonneg hq hq1 m) (hits_le_one g x))
    (hasSum_weight hq hq1).summable

theorem hit_mem (g : ℕ → ℝ) {x : ℝ} (hx : x ∈ B) : hit B q g x = 1 := by
  simp only [hit, hits_mem g hx, mul_one]
  exact (hasSum_weight hq hq1).tsum_eq

variable (hB : MeasurableSet B) (hB' : volume B ≠ ⊤)
include hB

/-- Off B the function h is q times the mean of the shifted h after one step. -/
theorem hit_step (g : ℕ → ℝ) {x : ℝ} (hx : x ∉ B) :
    hit B q g x = q * smooth (g 0) (hit B q fun j => g (j + 1)) x := by
  have hm := measurable_hits hB (fun j => g (j + 1))
  have hi : ∀ m, Integrable (fun y => (1 - q) * q ^ m *
      hits B (fun j => g (j + 1)) m (x + √(g 0) * y)) (gaussianReal 0 1) := fun m => by
    refine Integrable.const_mul (Integrable.of_bound (C := 1) ?_ (.of_forall fun y => ?_)) _
    · exact ((hm m).comp (by fun_prop)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hits_nonneg _ _)]
      exact hits_le_one _ _
  have hb : ∀ m, ∫ y, ‖(1 - q) * q ^ m * hits B (fun j => g (j + 1)) m (x + √(g 0) * y)‖
      ∂gaussianReal 0 1 ≤ (1 - q) * q ^ m := fun m => by
    refine (integral_mono (hi m).norm (integrable_const ((1 - q) * q ^ m))
      fun y => ?_).trans_eq (by simp)
    dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg hq hq1 m) (hits_nonneg _ _))]
    exact mul_le_of_le_one_right (weight_nonneg hq hq1 m) (hits_le_one _ _)
  have h := integral_tsum_of_summable_integral_norm hi
    (.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) hb
      (hasSum_weight hq hq1).summable)
  rw [hit, (summable_hit hq hq1 g x).tsum_eq_zero_add, hits_zero g hx, mul_zero, zero_add, smooth]
  simp only [hit]
  rw [← h, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [integral_const_mul, hits_succ hB g hx, smooth]
  ring

include hB'

theorem summable_swept (g : ℕ → ℝ) :
    Summable fun m => (1 - q) * q ^ m * meanSwept B fun j : Fin m => g j :=
  .of_nonneg_of_le
    (fun m => mul_nonneg (weight_nonneg hq hq1 m) (integral_nonneg fun _ => measureReal_nonneg))
    (fun m => mul_le_mul_of_nonneg_left (meanSwept_le hB hB' g m) (weight_nonneg hq hq1 m))
    (summable_weight_mul hq hq1 _)

theorem hit_props (g : ℕ → ℝ) : Measurable (hit B q g) ∧ Integrable (hit B q g) := by
  refine integrable_tsum (fun m => (measurable_hits hB g m).const_mul _)
    (fun m x => mul_nonneg (weight_nonneg hq hq1 m) (hits_nonneg g x))
    (summable_hit hq hq1 g) (fun m => (integrable_hits hB hB' g m).const_mul _) ?_
  simp only [integral_const_mul, integral_hits hB hB']
  exact summable_swept hq hq1 hB hB' g

/-- ∫ h is the mean length of the swept set for a geometric number of steps. -/
theorem integral_hit (g : ℕ → ℝ) :
    ∫ x, hit B q g x = ∑' m, (1 - q) * q ^ m * meanSwept B fun j : Fin m => g j := by
  simp only [hit]
  rw [← integral_tsum_of_summable_integral_norm
    fun m => (integrable_hits hB hB' g m).const_mul _]
  · simp only [integral_const_mul, integral_hits hB hB']
  · refine (summable_swept hq hq1 hB hB' g).congr fun m => ?_
    rw [← integral_hits hB hB', ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    exact (Real.norm_of_nonneg (mul_nonneg (weight_nonneg hq hq1 m) (hits_nonneg g x))).symm

end

end OracleCount.EqualSpacing
