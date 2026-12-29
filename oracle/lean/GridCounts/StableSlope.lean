module
public import GridCounts.StableSlopeInterval
public import GridCounts.StableSlopeTrace
import Mathlib.Tactic

/-! # Gaussian transition weights on a fixed candidate path

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
The next increment is exposed after observing the whole path up to
the current knot. This gives a product bound even for overlapping
pairs of adjacent bins, with a deterministic center for each turn.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.Penalised.Local

variable {j : ℕ} {x B : ℕ → ℝ}

theorem measurableSet_centered_slope_window (x B c : ℕ → ℝ) (m : ℕ) :
    MeasurableSet {p | ∀ i < m, |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2)) - c i| ≤ B i} := by
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.imp (MeasurableSet.const _) ?_
  unfold edgeTurn edgeSlope linePath
  exact measurableSet_le (by fun_prop) measurable_const

theorem measurableSet_slope_window (x B : ℕ → ℝ) (m : ℕ) :
    MeasurableSet {p | ∀ i < m, |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2))| ≤ B i} := by
  simpa only [sub_zero] using measurableSet_centered_slope_window x B (fun _ => 0) m

private theorem slope_step (c : ℕ → ℝ) {m : ℕ} (hx : ∀ i < m+2, x i < x (i+1)) (hb : 0 ≤ B m) :
    lineLaw.real {p | ∀ i < m+1,
      |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2)) - c i| ≤ B i} ≤
    lineLaw.real {p | ∀ i < m,
      |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2)) - c i| ≤ B i} *
        (2*B m*√(x (m+2)-x (m+1))) := by
  have hm : StrictMonoOn x (Iic (m+1)) :=
    strictMonoOn_of_lt_add_one ordConnected_Iic fun i _ _ hi => hx i (by
      change i+1 ≤ m+1 at hi
      omega)
  have hs (i) (hi : i ≤ m+1) : x i ∈ Icc (x 0) (x (m+1)) :=
    ⟨hm.monotoneOn (Nat.zero_le _) hi (Nat.zero_le i),hm.monotoneOn hi (show m+1 ≤ m+1 from le_rfl) hi⟩
  let X := slopeTrace (x 0) (x (m+1))
  let E := {W : ℝ → ℝ | ∀ i < m, |edgeTurn W (x i) (x (i+1)) (x (i+2)) - c i| ≤ B i}
  let g := fun W : ℝ → ℝ => edgeSlope W (x m) (x (m+1)) + c m
  let Y := fun p => linePath p (x (m+2)) - linePath p (x (m+1))
  have hh := hx (m+1) (by omega)
  have he : MeasurableSet E := by
    unfold E
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.imp (MeasurableSet.const _) ?_
    unfold edgeTurn edgeSlope
    exact measurableSet_le (by fun_prop) measurable_const
  have hE : X ⁻¹' E = {p | ∀ i < m,
      |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2)) - c i| ≤ B i} := by
    ext p
    simp only [mem_preimage,E,mem_ofPred_eq]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [edgeTurn,edgeTurn]
    unfold X
    rw [slopeTrace_edge (hs (i+1) (by omega)) (hs (i+2) (by omega)),
      slopeTrace_edge (hs i (by omega)) (hs (i+1) (by omega))]
  have hg : Measurable g := by unfold g edgeSlope; fun_prop
  have hy : Measurable Y := by unfold Y linePath; fun_prop
  have h := stable_slope_conditional (measurable_slopeTrace _ _) he hg hy
    (slopeTrace_law hh) (slopeTrace_indep (hs 0 (by omega)).2 hh) (sub_pos.mpr hh) hb
  rw [← hE]
  refine (measureReal_mono ?_).trans h
  intro p hp
  constructor
  · change p ∈ X ⁻¹' E
    rw [hE]
    exact fun i hi => hp i (by omega)
  · unfold g
    rw [slopeTrace_edge (hs m (by omega)) (hs (m+1) le_rfl)]
    rw [← sub_sub]
    exact hp m (by omega)

theorem stable_slope_centered (c : ℕ → ℝ) (hj : 0 < j) (hx : ∀ i < j, x i < x (i+1)) (hb : ∀ i < j-1, 0 ≤ B i) :
    lineLaw.real {p | ∀ i < j-1,
      |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2)) - c i| ≤ B i} ≤
      ∏ i ∈ Finset.range (j-1), (2*B i*√(x (i+2)-x (i+1))) := by
  cases j with
  | zero => omega
  | succ m =>
    rw [Nat.succ_sub_one] at hb ⊢
    clear hj
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ]
      have hm := hb m (Nat.lt_succ_self _)
      exact (slope_step c hx hm).trans (mul_le_mul_of_nonneg_right
        (ih (fun i hi => hx i (by omega)) (fun i hi => hb i (by omega))) (by positivity))

theorem stable_slope (hj : 0 < j) (hx : ∀ i < j, x i < x (i+1)) (hb : ∀ i < j-1, 0 ≤ B i) :
    lineLaw.real {p | ∀ i < j-1,
      |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2))| ≤ B i} ≤
      ∏ i ∈ Finset.range (j-1), (2*B i*√(x (i+2)-x (i+1))) := by
  simpa only [sub_zero] using stable_slope_centered (fun _ => 0) hj hx hb

end OracleCount.GridCone
