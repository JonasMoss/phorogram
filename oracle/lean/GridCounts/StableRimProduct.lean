module
public import GridCounts.StableSideRare
import Mathlib.Tactic

/-! # Bin tests with a separate threshold for each bin

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The next test can depend on its index. The product of the conditional probability bounds then decays exponentially in the sum of the thresholds.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {Q : ℕ → BinTest} {x D : ℕ → ℝ} {m j : ℕ}

def rimPrefix (Q : ℕ → BinTest) (x D : ℕ → ℝ) (N : ℕ → ℕ) (m : ℕ) :=
  {W : ℝ → ℝ | ∀ i < m, |edgeTurn W (x i) (x (i+1)) (x (i+2))| ≤ D i ∧
    Q (N i) W (x (i+1)) (x (i+2))}

theorem measurableSet_rimPrefix (hq : ∀ n, SideRule (2/(exp 3)^n) (Q n)) (x D : ℕ → ℝ) (N : ℕ → ℕ) (m : ℕ) :
    MeasurableSet (rimPrefix Q x D N m) := by
  unfold rimPrefix
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.imp (MeasurableSet.const _) ?_
  rw [ofPred_and]
  refine MeasurableSet.inter ?_ ((hq (N i)).measurable _ _)
  unfold edgeTurn edgeSlope
  exact measurableSet_le (by fun_prop) measurable_const

theorem rimPrefix_trace (hq : ∀ n, SideRule (2/(exp 3)^n) (Q n)) (D : ℕ → ℝ) (N : ℕ → ℕ)
    (hs : ∀ i ≤ m+1, x i ∈ Icc (x 0) (x (m+1))) :
    (slopeTrace (x 0) (x (m+1))) ⁻¹' rimPrefix Q x D N m =
      {p | linePath p ∈ rimPrefix Q x D N m} := by
  ext p
  simp only [mem_preimage,rimPrefix,mem_ofPred_eq]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [edgeTurn,edgeTurn,slopeTrace_edge (hs (i+1) (by omega)) (hs (i+2) (by omega)),
    slopeTrace_edge (hs i (by omega)) (hs (i+1) (by omega)),
    (hq (N i)).trace (hs (i+1) (by omega)) (hs (i+2) (by omega))]

theorem rim_step_bound (hq : ∀ n, SideRule (2/(exp 3)^n) (Q n)) (hx : ∀ i < m+2, x i < x (i+1)) (hd : 0 ≤ D m)
    (N : ℕ → ℕ) :
    let H := rimPrefix Q x D N
    lineLaw.real {p | linePath p ∈ H (m+1)} ≤
      lineLaw.real {p | linePath p ∈ H m} *
        ((2*D m*√(x (m+2)-x (m+1))) * (2/(exp 3)^(N m))) := by
  intro H
  have hm : StrictMonoOn x (Iic (m+1)) :=
    strictMonoOn_of_lt_add_one ordConnected_Iic fun i _ _ hi => hx i (by
      change i+1 ≤ m+1 at hi
      omega)
  have hs (i) (hi : i ≤ m+1) : x i ∈ Icc (x 0) (x (m+1)) :=
    ⟨hm.monotoneOn (Nat.zero_le _) hi (Nat.zero_le i),
      hm.monotoneOn hi (show m+1 ≤ m+1 from le_rfl) hi⟩
  let X := slopeTrace (x 0) (x (m+1))
  let Y := fun p => linePath p (x (m+2)) - linePath p (x (m+1))
  let g := fun W : ℝ → ℝ => edgeSlope W (x m) (x (m+1))
  let E := {v : (ℝ → ℝ) × ℝ | v.1 ∈ H m ∧ |v.2/(x (m+2)-x (m+1)) - g v.1| ≤ D m}
  have hH : MeasurableSet (H m) := measurableSet_rimPrefix hq _ _ _ _
  have hg : Measurable g := by unfold g edgeSlope; fun_prop
  have hE : MeasurableSet E := (hH.preimage measurable_fst).inter
    (measurableSet_le (show Measurable (fun v : (ℝ → ℝ) × ℝ =>
      |v.2/(x (m+2)-x (m+1)) - g v.1|) by fun_prop) measurable_const)
  have hy : Measurable Y := by unfold Y linePath; fun_prop
  have h₀ := hx (m+1) (by omega)
  have he : X ⁻¹' H m = {p | linePath p ∈ H m} := rimPrefix_trace hq _ _ hs
  have htest : lineLaw.real {p | (X p,Y p) ∈ E} ≤
      lineLaw.real {p | linePath p ∈ H m} * (2*D m*√(x (m+2)-x (m+1))) := by
    rw [← he]
    exact stable_slope_conditional (measurable_slopeTrace _ _) hH hg hy
      (slopeTrace_law h₀) (slopeTrace_indep (hs 0 (by omega)).2 h₀) (sub_pos.mpr h₀) hd
  have hmem (p : Path × Path) (hp : linePath p ∈ H (m+1)) : (X p,Y p) ∈ E := by
    refine ⟨?_,?_⟩
    · change p ∈ X ⁻¹' H m
      rw [he]
      exact fun i hi => hp i (by omega)
    · change |Y p/(x (m+2)-x (m+1)) - g (X p)| ≤ D m
      unfold g X
      rw [slopeTrace_edge (hs m (by omega)) (hs (m+1) le_rfl)]
      exact (hp m (by omega)).1
  rw [← mul_assoc]
  refine (measureReal_mono ?_).trans (((hq (N m)).bound
    (hs 0 (by omega)).2 h₀ E hE).trans (mul_le_mul_of_nonneg_right htest (by positivity)))
  exact fun p hp => ⟨hmem p hp,(hp m (by omega)).2⟩

theorem rim_product (hq : ∀ n, SideRule (2/(exp 3)^n) (Q n)) (hx : ∀ i < j, x i < x (i+1))
    (hd : ∀ i < j-1, 0 ≤ D i) (N : ℕ → ℕ) :
    lineLaw.real {p | linePath p ∈ rimPrefix Q x D N (j-1)} ≤
      (∏ i ∈ Finset.range (j-1), 2*D i*√(x (i+2)-x (i+1))) *
        (2^(j-1)/(exp 3)^(∑ i ∈ Finset.range (j-1), N i)) := by
  suffices ∀ m ≤ j-1, lineLaw.real {p | linePath p ∈ rimPrefix Q x D N m} ≤
      (∏ i ∈ Finset.range m, 2*D i*√(x (i+2)-x (i+1))) *
        (2^m/(exp 3)^(∑ i ∈ Finset.range m, N i)) from this _ le_rfl
  intro m
  induction m with
  | zero => intro; simp only [Finset.prod_range_zero,Finset.sum_range_zero,pow_zero,div_one,one_mul]
            exact measureReal_le_one
  | succ m ih =>
    intro hm
    have hd' := hd m hm
    refine (rim_step_bound hq (fun i hi => hx i (by omega)) hd' N).trans
      ((mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)).trans_eq ?_)
    rw [Finset.prod_range_succ,Finset.sum_range_succ,pow_succ,pow_add]
    ring

end OracleCount.GridCone
