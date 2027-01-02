import Greedy.NoiseBlock
import Penalised.FastScanReflection
import Penalised.Survival
import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw

/-!
# Reflection for Brownian motion at integer times

The law of a Brownian path at the times 0, 1, 2, ... does not depend on the probability space, so
the reflection principle can be used on the space of continuous paths. `below_flat`: the path stays
below a up to time N with probability of order a/√N. `path_large`: it leaves [-b√N, b√N] before N
with probability at most 4 e^(-b²/2).
-/

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal
noncomputable section
namespace GrownNoise

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  {X : ℝ≥0 → Ω → ℝ} {X' : ℝ≥0 → Ω' → ℝ}

theorem walk_aemeasurable (h : IsPreBrownianReal X P) : AEMeasurable (walk X) P :=
  aemeasurable_pi_iff.mpr fun j => h.aemeasurable (j:ℝ≥0)

/-- The natural numbers as times. -/
def time : ℕ ↪ ℝ≥0 := ⟨fun j => (j:ℝ≥0), Nat.cast_injective⟩

/-- Coordinates at integer times. -/
def pick (I : Finset ℕ) : ({x // x ∈ Finset.map time I} → ℝ) → (I → ℝ) :=
  fun x i => x ⟨time i, Finset.mem_map_of_mem time i.2⟩

theorem walk_finite (h : IsPreBrownianReal X P) (I : Finset ℕ) :
    (P.map (walk X)).map I.restrict =
      (BrownianReal.projectiveFamily (Finset.map time I)).map (pick I) := by
  have hr : Measurable (pick I) := measurable_pi_iff.mpr fun i => measurable_pi_apply _
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (walk_aemeasurable h),
    ← (h.hasLaw (Finset.map time I)).map_eq,
    AEMeasurable.map_map_of_aemeasurable hr.aemeasurable
      (h.hasLaw (Finset.map time I)).aemeasurable]
  rfl

/-- All Brownian paths have the same law at integer times. -/
theorem walk_law (h : IsPreBrownianReal X P) (h' : IsPreBrownianReal X' P') :
    P.map (walk X) = P'.map (walk X') := by
  have hp := h.isGaussianProcess.isProbabilityMeasure
  have hp' := h'.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map (walk X)) :=
    (Measure.isProbabilityMeasure_map_iff (walk_aemeasurable h)).mpr hp
  have : IsProbabilityMeasure (P'.map (walk X')) :=
    (Measure.isProbabilityMeasure_map_iff (walk_aemeasurable h')).mpr hp'
  exact IsProjectiveLimit.unique (P := fun I => (P.map (walk X)).map I.restrict) (fun I => rfl)
    fun I => (walk_finite h' I).trans (walk_finite h I).symm

theorem walk_prob (h : IsPreBrownianReal X P) (h' : IsPreBrownianReal X' P') {Q : Set (ℕ → ℝ)}
    (hQ : MeasurableSet Q) : P.real {ω | walk X ω ∈ Q} = P'.real {ω | walk X' ω ∈ Q} := by
  have h1 := congrArg (fun μ => (μ Q).toReal) (walk_law h h')
  simp only [Measure.map_apply_of_aemeasurable (walk_aemeasurable h) hQ,
    Measure.map_apply_of_aemeasurable (walk_aemeasurable h') hQ] at h1
  exact h1

/-! ### The path space -/

open OracleCount.Penalised.Local (wiener wiener_brownian Path)

/-- The path after time s, started at zero. -/
def later (s t : ℝ≥0) (W : Path) : ℝ := W ((s + t : ℝ≥0):ℝ) - W s

theorem later_cont (s : ℝ≥0) (W : Path) : Continuous fun t => later s t W := by
  unfold later; fun_prop

theorem later_brownian (s : ℝ≥0) : IsBrownianReal (later s) wiener := wiener_brownian.shift s

theorem later_max (s : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) {u : ℝ} (hu : 0 ≤ u) :
    wiener.real {W | u ≤ processRunningMax (later s) t W} = γ.real {x | u ≤ √(t:ℝ) * |x|} := by
  have mb (r : ℝ≥0) : Measurable (later s r) :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have h := later_brownian s
  have h1 := (h.isFilteredPreBrownianReal_natural fun t => (mb t).stronglyMeasurable
    ).measure_le_processRunningMax_eq_abs (later_cont s) (fun W => by simp [later]) ht hu
  rw [Measure.real, h1, ← Measure.real]
  have he : gaussianReal 0 t = γ.map (fun x => √(t:ℝ) * x) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt t.2).symm
  rw [(h.hasLaw_eval t).measureReal_eq (p := fun x => u ≤ |x|)
      (measurableSet_le measurable_const (show Measurable (fun x : ℝ => |x|) by fun_prop)), he,
    Measure.real, Measure.map_apply (by fun_prop)
      (measurableSet_le measurable_const (show Measurable (fun x : ℝ => |x|) by fun_prop)),
    Measure.real]
  congr 2; ext x
  simp only [mem_preimage, mem_ofPred_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem later_max_le (s : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) {b : ℝ} (hb : 0 ≤ b) :
    wiener.real {W | b * √(t:ℝ) ≤ processRunningMax (later s) t W} ≤ 2 * Real.exp (-b^2/2) := by
  rw [later_max s ht (by positivity)]
  refine le_trans (le_of_eq ?_) (abs_tail hb)
  congr 1; ext x
  have : 0 < √(t:ℝ) := Real.sqrt_pos.mpr ht
  rw [mem_ofPred_eq, mem_ofPred_eq, mul_comm b, mul_le_mul_iff_right₀ this]

/-- Staying below a at the integers up to N. The b-term pays for the times between them. -/
theorem below_flat (h : IsPreBrownianReal X P) {N : ℕ} (hN : 0 < N) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) : P.real {ω | walk X ω ∈ Below N a 0} ≤
      (a + 2*b) / √N + N * (2 * Real.exp (-b^2/2)) := by
  rw [walk_prob h (later_brownian 0).toIsPreBrownianReal (below_measurable N a 0)]
  have hN' : (0:ℝ≥0) < N := by exact_mod_cast hN
  have hr : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  let G : Set Path := {W | processRunningMax (later 0) N W < a + 2*b}
  let C (j : ℕ) : Set Path := {W | b * √((1:ℝ≥0):ℝ) ≤ processRunningMax (later j) 1 W}
  have hsub : {W | walk (later 0) W ∈ Below N a 0} ⊆ G ∪ ⋃ j ∈ Finset.range N, C j := by
    intro W hW
    by_contra hn
    simp only [mem_union, mem_iUnion, not_or, not_exists, G, C, mem_ofPred_eq, not_lt, not_le,
      Finset.mem_range, NNReal.coe_one, Real.sqrt_one, mul_one] at hn
    obtain ⟨h1, h2⟩ := hn
    obtain ⟨t, ht, e⟩ := exists_mem_Icc_eq_processRunningMax (later_cont 0 W) (N:ℝ≥0)
    rw [← e] at h1
    have step (j : ℕ) (s : ℝ≥0) (hj : j < N) (hs : s ≤ 1) : later 0 (j + s) W < a + b := by
      have a1 : later j s W < b := (le_processRunningMax_of_mem_Icc (later_cont j W)
        ⟨zero_le, hs⟩).trans_lt (h2 j hj)
      have a2 : later 0 j W ≤ a := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simpa [later] using ha
        · have := hW j hj0 hj.le
          simpa [walk] using this
      have a3 : later 0 (j + s) W = later 0 j W + later j s W := by simp [later]
      rw [a3]; linarith
    have : later 0 t W < a + b := by
      rcases ht.2.eq_or_lt with h' | h'
      · have := step (N-1) 1 (by omega) le_rfl
        rw [h']
        convert this using 2
        have : ((N-1 : ℕ):ℝ≥0) + 1 = ((N-1+1 : ℕ) : ℝ≥0) := by push_cast; rfl
        rw [this, Nat.sub_add_cancel hN]
      · have h3 := Nat.floor_le (zero_le (a := t))
        have h4 := Nat.lt_floor_add_one t
        have := step ⌊t⌋₊ (t - ⌊t⌋₊) (by exact_mod_cast h3.trans_lt h')
          (tsub_le_iff_left.mpr h4.le)
        rwa [add_tsub_cancel_of_le h3] at this
    linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · have mb (r : ℝ≥0) : Measurable (later 0 r) :=
      (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
    have hm : Measurable (processRunningMax (later 0) N) :=
      (OracleCount.Penalised.Extreme.Fast.ScanReflection.adapted_max
        ((later_brownian 0).isFilteredPreBrownianReal_natural fun t => (mb t).stronglyMeasurable)
        (later_cont 0) N).mono (Filtration.le _ _) le_rfl
    have hu : 0 ≤ a + 2*b := by linarith
    have e1 := probReal_compl_eq_one_sub (μ := wiener)
      (measurableSet_le (measurable_const (a := a+2*b)) hm)
    rw [later_max 0 hN' hu] at e1
    have e2 := probReal_compl_eq_one_sub (μ := γ) (measurableSet_le (measurable_const (a := a+2*b))
      (show Measurable (fun x : ℝ => √((N:ℝ≥0):ℝ) * |x|) by fun_prop))
    have e3 : G = {W | a + 2*b ≤ processRunningMax (later 0) N W}ᶜ := by
      ext W; simp [G]
    rw [e3, e1, ← e2]
    refine le_trans (le_of_eq ?_) (small_ball (r := (a + 2*b) / √N) (by positivity))
    congr 1; ext x
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, NNReal.coe_natCast]
    rw [lt_div_iff₀ hr, mul_comm]
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hC (j : ℕ) : wiener.real (C j) ≤ 2 * Real.exp (-b^2/2) := later_max_le j one_pos hb.le
    refine (Finset.sum_le_sum fun j _ => hC j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The largest distance from the start up to time N, over any set of integer times. -/
theorem path_large (h : IsPreBrownianReal X P) {N : ℕ} (hN : 0 < N) {b : ℝ} (hb : 0 ≤ b) :
    P.real {ω | ∃ j ≤ N, b * √N < |X j ω|} ≤ 4 * Real.exp (-b^2/2) := by
  let U : Set (ℕ → ℝ) := {x | ∃ j ≤ N, b * √N < x j}
  have hU : MeasurableSet U := by
    have : U = ⋃ j ∈ Finset.range (N+1), {x : ℕ → ℝ | b * √N < x j} := by
      ext x; simp [U]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun j _ =>
      measurableSet_lt measurable_const (measurable_pi_apply j)
  have one {Y : ℝ≥0 → Ω → ℝ} (hY : IsPreBrownianReal Y P) :
      P.real {ω | walk Y ω ∈ U} ≤ 2 * Real.exp (-b^2/2) := by
    rw [walk_prob hY (later_brownian 0).toIsPreBrownianReal hU]
    refine (measureReal_mono (fun W hW => ?_) (measure_ne_top _ _)).trans
      (later_max_le 0 (t := N) (by exact_mod_cast hN) hb)
    obtain ⟨j, hj, hW⟩ := hW
    exact hW.le.trans (le_processRunningMax_of_mem_Icc (later_cont 0 W)
      ⟨zero_le, by exact_mod_cast hj⟩)
  have hp := h.isGaussianProcess.isProbabilityMeasure
  have e : {ω | ∃ j ≤ N, b * √N < |X j ω|} ⊆ {ω | walk X ω ∈ U} ∪ {ω | walk (-X) ω ∈ U} := by
    rintro ω ⟨j, hj, hω⟩
    rcases lt_abs.mp hω with h | h
    · exact .inl ⟨j, hj, h⟩
    · exact .inr ⟨j, hj, h⟩
  refine (measureReal_mono e (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  linarith [one h, one h.neg]

end GrownNoise
