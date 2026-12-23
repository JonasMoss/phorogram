module

public import GridGeneral.CellCost
public import SharpRisk.BlockLimit

/-! # The lower bound on one block, for grid partitions

All knots of a grid partition lie on the mesh, so no rounding is needed. Lemma A3 of the note: the
optimum of a block is at most the squared error of any grid histogram on the block plus the end
errors `endErr`, which do not depend on the partition. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n m G k : ℕ} {X : Fin n → ℝ} {B : Bins} {D : ℝ}

/-! ### Mesh points on the grid -/

/-- The mesh of width 1/G that starts at a grid point consists of grid points. -/
theorem pt_grid (G k i : ℕ) : pt ((k:ℝ)/G) (1/G) i = ((k+i:ℕ):ℝ)/G := by
  unfold pt; push_cast; ring

theorem pt_grid_mem (hG : 0 < G) {i : ℕ} (h : k + i ≤ G) :
    pt ((k:ℝ)/G) (1/G) i ∈ Icc (0:ℝ) 1 := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  rw [pt_grid]
  exact ⟨by positivity, (div_le_one hG').2 (by exact_mod_cast h)⟩

/-- A knot between two mesh points is a mesh point. -/
theorem knot_index (hG : 0 < G) (hB : PartitionOn (OnGrid G) B) {i j : ℕ} {x : ℝ}
    (hx : SharpRisk.IsKnot B x)
    (h : x ∈ Ioo (pt ((k:ℝ)/G) (1/G) i) (pt ((k:ℝ)/G) (1/G) j)) :
    ∃ l, i < l ∧ l < j ∧ x = pt ((k:ℝ)/G) (1/G) l := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  obtain ⟨u, -, hu⟩ : OnGrid G x := by
    obtain ⟨e, he, rfl | rfl⟩ := hx
    · exact (hB.knots e he).1
    · exact (hB.knots e he).2
  rw [pt_grid, pt_grid, hu, mem_Ioo, div_lt_div_iff_of_pos_right hG',
    div_lt_div_iff_of_pos_right hG', Nat.cast_lt, Nat.cast_lt] at h
  refine ⟨u - k, by omega, by omega, ?_⟩
  rw [hu, pt_grid]; congr 2; omega

/-! ### The cost of one step -/

/-- The cost of a step is its scaled bias plus its scaled squared count error. -/
theorem cellCost_split (hf : Continuous f) (X : Fin n → ℝ) (z : ℝ) (hD : 0 < D) {i j : ℕ}
    (h : i < j) : cellCost f X z D i j = n * bias f (pt z D i) (pt z D j) +
      n * massErr f X (pt z D i) (pt z D j) ^ 2 / (((j:ℝ) - i) * D) := by
  rw [cellCost, binLossOf_bias hf X (pt_strict z hD h), pt_sub]; ring

/-- Between two neighbouring knots the cost is the squared error of the histogram. -/
theorem cost_between (hB : FreePartition B) {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (kl : SharpRisk.IsKnot B l) (kr : SharpRisk.IsKnot B r)
    (h : ∀ x ∈ Ioo l r, ¬ SharpRisk.IsKnot B x) : binLossOf f X l r = sqErr f X B l r := by
  obtain ⟨e, he, h1⟩ := hB.covers l ⟨hl, hlr.trans_le hr⟩
  have h2 : e.1 = l := by
    by_contra hne
    exact absurd (kl.sep hB e he (h1.1.lt_of_ne hne)) h1.2.not_ge
  have h3 : e.2 = r := by
    refine le_antisymm (kr.sep hB e he (h2.trans_lt hlr)) (not_lt.mp fun hlt => ?_)
    exact h e.2 ⟨h1.2, hlt⟩ ⟨e, he, Or.inr rfl⟩
  rw [binLossOf, sqErr, intervalIntegral.integral_of_le hlr.le,
    intervalIntegral.integral_of_le hlr.le, ← integral_Ico_eq_integral_Ioc,
    ← integral_Ico_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
  have h4 := hB.histogram_eq X he (x := x) (by rw [h2, h3]; exact hx)
  rw [h2, h3] at h4
  simp only [h4]; ring

/-! ### The chain through the knots -/

/-- The first end error bounds the count error of every step that starts at the left end. -/
theorem endErr_left (f : ℝ → ℝ) (X : Fin n → ℝ) (z D : ℝ) {j : ℕ} (hj0 : 0 < j) (hj : j ≤ m) :
    n * massErr f X z (pt z D j) ^ 2 / (j * D) ≤
      ⨆ j : Fin m, n * massErr f X z (pt z D (j+1)) ^ 2 / ((j+1) * D) := by
  have h := le_ciSup (Finite.bddAbove_range fun j : Fin m =>
    n * massErr f X z (pt z D (j+1)) ^ 2 / (((j:ℕ)+1) * D)) ⟨j-1, by omega⟩
  simp only at h
  rwa [show j - 1 + 1 = j by omega, show ((j-1:ℕ):ℝ) + 1 = j by
    rw [Nat.cast_sub hj0]; push_cast; ring] at h

theorem endErr_right (f : ℝ → ℝ) (X : Fin n → ℝ) (z D : ℝ) {i : ℕ} (hi : i < m) :
    n * massErr f X (pt z D i) (pt z D m) ^ 2 / (((m:ℝ) - i) * D) ≤
      ⨆ i : Fin m, n * massErr f X (pt z D i) (pt z D m) ^ 2 / ((m - i) * D) :=
  le_ciSup (Finite.bddAbove_range fun i : Fin m =>
    n * massErr f X (pt z D i) (pt z D m) ^ 2 / (((m:ℝ) - (i:ℕ)) * D)) ⟨i, hi⟩

theorem endErr_parts_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (z : ℝ) (hD : 0 ≤ D) (m : ℕ) :
    0 ≤ (⨆ j : Fin m, n * massErr f X z (pt z D (j+1)) ^ 2 / ((j+1) * D)) ∧
      0 ≤ ⨆ i : Fin m, n * massErr f X (pt z D i) (pt z D m) ^ 2 / ((m - i) * D) := by
  refine ⟨Real.iSup_nonneg fun j => by positivity, Real.iSup_nonneg fun i => ?_⟩
  have : (0:ℝ) ≤ m - (i:ℕ) := sub_nonneg.2 (by exact_mod_cast i.isLt.le)
  positivity

section chain
variable (hD : Dens f g) (hG : 0 < G) (hB : PartitionOn (OnGrid G) B) (hk : k + m ≤ G)
include hD hG hB hk

/-- A step without a knot inside costs at most the squared error plus its count error. -/
theorem step_no_knot {i j : ℕ} (hij : i < j) (hj : j ≤ m)
    (h : ∀ l, i < l → l < j → ¬ SharpRisk.IsKnot B (pt ((k:ℝ)/G) (1/G) l)) :
    cellCost f X ((k:ℝ)/G) (1/G) i j ≤
      n * sqErr f X B (pt ((k:ℝ)/G) (1/G) i) (pt ((k:ℝ)/G) (1/G) j) +
        n * massErr f X (pt ((k:ℝ)/G) (1/G) i) (pt ((k:ℝ)/G) (1/G) j) ^ 2 /
          (((j:ℝ) - i) * (1/G)) := by
  have hG' : (0:ℝ) < 1/G := by positivity
  rw [cellCost_split hD.cont X _ hG' hij]
  gcongr
  refine bias_le_sqErr hD.cont hB.free (pt_grid_mem hG (by omega)).1 (pt_strict _ hG' hij).le
    (pt_grid_mem hG (by omega)).2 fun x hx hK => ?_
  obtain ⟨l, h1, h2, rfl⟩ := knot_index hG hB hK hx
  exact h l h1 h2 hK

/-- The optimum up to a knot. -/
theorem opt_to_knot (j : ℕ) (hj : j ≤ m)
    (hK : j ≠ 0 → SharpRisk.IsKnot B (pt ((k:ℝ)/G) (1/G) j)) :
    opt (cellCost f X ((k:ℝ)/G) (1/G)) j ≤ n * sqErr f X B ((k:ℝ)/G) (pt ((k:ℝ)/G) (1/G) j) +
      ⨆ j : Fin m, n * massErr f X ((k:ℝ)/G) (pt ((k:ℝ)/G) (1/G) (j+1)) ^ 2 /
        ((j+1) * (1/G)) := by
  classical
  have hG' : (0:ℝ) < 1/G := by positivity
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [opt_zero, pt_zero, sqErr, intervalIntegral.integral_same, mul_zero, zero_add]
      exact (endErr_parts_nonneg f X _ hG'.le m).1
    by_cases hex : ∃ l, (0 < l ∧ l < j) ∧ SharpRisk.IsKnot B (pt ((k:ℝ)/G) (1/G) l)
    · -- the last knot before j
      let S := (Finset.range j).filter fun l => 0 < l ∧ SharpRisk.IsKnot B (pt ((k:ℝ)/G) (1/G) l)
      have hS : S.Nonempty := by
        obtain ⟨l, h1, h2⟩ := hex
        exact ⟨l, Finset.mem_filter.2 ⟨Finset.mem_range.2 h1.2, h1.1, h2⟩⟩
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 (S.max'_mem hS)
      have hmax (l : ℕ) (hl : l ∈ S) := S.le_max' l hl
      set i := S.max' hS
      have hij := Finset.mem_range.1 h1
      have h4 := ih i hij (hij.le.trans hj) fun _ => h3
      have h5 : cellCost f X ((k:ℝ)/G) (1/G) i j =
          n * sqErr f X B (pt ((k:ℝ)/G) (1/G) i) (pt ((k:ℝ)/G) (1/G) j) := by
        rw [cellCost, cost_between hB.free (pt_grid_mem hG (by omega)).1 (pt_strict _ hG' hij)
          (pt_grid_mem hG (by omega)).2 h3 (hK hj0.ne') fun x hx hx' => ?_]
        obtain ⟨l, h6, h7, rfl⟩ := knot_index hG hB hx' hx
        exact h6.not_ge (hmax l (Finset.mem_filter.2 ⟨Finset.mem_range.2 h7, by omega, hx'⟩))
      have h6 := sqErr_add (X := X) hD.cont hB.free
        (pt_zero ((k:ℝ)/G) (1/G) ▸ (pt_grid_mem hG (i := 0) (by omega)).1)
        ((pt_zero _ _).symm.trans_le (pt_mono _ hG'.le (Nat.zero_le i)))
        (pt_mono ((k:ℝ)/G) hG'.le hij.le) (pt_grid_mem hG (by omega)).2
      rw [← h6, mul_add]
      linarith [opt_le (cellCost f X ((k:ℝ)/G) (1/G)) hij]
    · push Not at hex
      have h1 := step_no_knot (X := X) hD hG hB hk hj0 hj fun l h1 h2 => hex l ⟨h1, h2⟩
      have h2 := endErr_left f X ((k:ℝ)/G) (1/G) hj0 hj
      rw [pt_zero, Nat.cast_zero, sub_zero] at h1
      linarith [opt_le_one (cellCost f X ((k:ℝ)/G) (1/G)) hj0]

/-- Lemma A3 for a block that starts at any grid point. -/
theorem block_lower (hm : 0 < m) :
    opt (cellCost f X ((k:ℝ)/G) (1/G)) m ≤
      n * sqErr f X B ((k:ℝ)/G) (pt ((k:ℝ)/G) (1/G) m) + endErr f X ((k:ℝ)/G) (1/G) m := by
  classical
  have hG' : (0:ℝ) < 1/G := by positivity
  have h0 := endErr_parts_nonneg f X ((k:ℝ)/G) hG'.le m
  unfold endErr
  let S := (Finset.range m).filter fun l => l ≠ 0 → SharpRisk.IsKnot B (pt ((k:ℝ)/G) (1/G) l)
  have hS : S.Nonempty := ⟨0, by simp [S, hm]⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (S.max'_mem hS)
  have hmax (l : ℕ) (hl : l ∈ S) := S.le_max' l hl
  set i := S.max' hS
  have him := Finset.mem_range.1 h1
  have h3 := opt_to_knot (X := X) hD hG hB hk i him.le h2
  have h4 := step_no_knot (X := X) hD hG hB hk him le_rfl fun l h5 h6 hK =>
    h5.not_ge (hmax l (Finset.mem_filter.2 ⟨Finset.mem_range.2 h6, fun _ => hK⟩))
  have h5 := endErr_right f X ((k:ℝ)/G) (1/G) him
  have h6 := sqErr_add (X := X) hD.cont hB.free
    (pt_zero ((k:ℝ)/G) (1/G) ▸ (pt_grid_mem hG (i := 0) (by omega)).1)
    ((pt_zero _ _).symm.trans_le (pt_mono _ hG'.le (Nat.zero_le i)))
    (pt_mono ((k:ℝ)/G) hG'.le him.le) (pt_grid_mem hG (by omega)).2
  rw [← h6, mul_add]
  linarith [opt_le (cellCost f X ((k:ℝ)/G) (1/G)) him]

end chain

/-- Lemma A3: no rounding is needed on the grid itself. -/
theorem grid_block_lower (hD : Dens f g) (_hn : 0 < n) (X : Fin n → ℝ) {G J : ℕ} (hG : 0 < G)
    (hm : 0 < m) {B : Bins} (hB : PartitionOn (OnGrid G) B) (hJ : (J+1) * m ≤ G) :
    opt (cellCost f X (J * (m / G)) (1 / G)) m ≤
      n * sqErr f X B (J * (m / G)) ((J+1) * (m / G)) + endErr f X (J * (m / G)) (1 / G) m := by
  have e1 : (J:ℝ) * (m/G) = ((J*m:ℕ):ℝ)/G := by push_cast; ring
  have e2 : ((J:ℝ)+1) * (m/G) = pt (((J*m:ℕ):ℝ)/G) (1/G) m := by
    rw [pt_grid]; push_cast; ring
  rw [e1, e2]
  exact block_lower hD hG hB (by linarith [add_mul J 1 m]) hm

end OracleCount.GridGeneral
