module

public import GridGeneral.GridChain
public import SharpRisk.KnotStep

/-! # Best histograms with knots on an arbitrary mesh

The mesh is p 0 = 0 < p 1 < ... < p G = 1, with cells of any width. A partition with knots on the
mesh is a chain of cells, so n times the least loss is the least cost of a chain. Between two mesh
points the least chain cost is at most the squared error of any such partition, plus the count
errors of the first and the last step. This is Lemma A3 of the note without equal cells. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n m G k : ℕ} {X : Fin n → ℝ} {B : Bins} {p q : ℕ → ℝ}

/-- A mesh of G cells in [0,1]. Values after the index G do not matter. -/
structure Mesh (p : ℕ → ℝ) (G : ℕ) : Prop where
  lt : ∀ i j, i < j → j ≤ G → p i < p j
  first : p 0 = 0
  last : p G = 1

/-- The points of the mesh. -/
def meshSet (p : ℕ → ℝ) (G : ℕ) : Set ℝ := {x | ∃ i ≤ G, x = p i}

/-- Scaled loss of the cells i, …, j-1 in one bin. -/
def meshCost (f : ℝ → ℝ) (X : Fin n → ℝ) (p : ℕ → ℝ) (i j : ℕ) : ℝ := n * binLossOf f X (p i) (p j)

/-- The mesh seen from the point k. -/
def shiftMesh (p : ℕ → ℝ) (k i : ℕ) : ℝ := p (k + i)

/-- A window of m cells in [0,1]. -/
structure Win (q : ℕ → ℝ) (m : ℕ) : Prop where
  lt : ∀ i j, i < j → j ≤ m → q i < q j
  nonneg : 0 ≤ q 0
  le_one : q m ≤ 1

theorem Mesh.pos (h : Mesh p G) : 0 < G := Nat.pos_of_ne_zero fun h0 => by
  have h1 := h.first
  have h2 := h.last
  rw [h0, h1] at h2; exact zero_ne_one h2

theorem Mesh.win (h : Mesh p G) (hk : k + m ≤ G) : Win (shiftMesh p k) m := by
  have hle (i j : ℕ) (hij : i ≤ j) (hj : j ≤ G) : p i ≤ p j := by
    rcases hij.eq_or_lt with rfl | h1
    · exact le_rfl
    · exact (h.lt i j h1 hj).le
  refine ⟨fun i j hij hj => h.lt _ _ (by omega) (by omega), ?_, ?_⟩
  · rw [← h.first]; exact hle _ _ (Nat.zero_le _) (by omega)
  · rw [← h.last]; exact hle _ _ hk le_rfl

theorem Mesh.win_all (h : Mesh p G) : Win p G := ⟨h.lt, h.first.ge, h.last.le⟩

theorem Win.le (h : Win q m) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : q i ≤ q j := by
  rcases hij.eq_or_lt with rfl | h1
  · exact le_rfl
  · exact (h.lt i j h1 hj).le

theorem Win.mem (h : Win q m) {i : ℕ} (hi : i ≤ m) : q i ∈ Icc (0:ℝ) 1 :=
  ⟨h.nonneg.trans (h.le (Nat.zero_le i) hi), (h.le hi le_rfl).trans h.le_one⟩

theorem meshCost_shift (f : ℝ → ℝ) (X : Fin n → ℝ) (p : ℕ → ℝ) (k i j : ℕ) :
    meshCost f X p (k+i) (k+j) = meshCost f X (shiftMesh p k) i j := rfl

theorem shift_shift (p : ℕ → ℝ) (k l : ℕ) : shiftMesh (shiftMesh p k) l = shiftMesh p (k+l) := by
  funext i; simp only [shiftMesh, add_assoc]

theorem shift_zero (p : ℕ → ℝ) : shiftMesh p 0 = p := by funext i; simp [shiftMesh]

/-! ### Every chain is a partition -/

/-- A least cost chain is a patch with knots on the mesh. -/
theorem mesh_patch (f : ℝ → ℝ) (X : Fin n → ℝ) (h : Mesh p G) (j : ℕ) (hj : j ≤ G) :
    ∃ C, Patch (· ∈ meshSet p G) (p 0) (p j) C ∧ n * lossOf f X C = opt (meshCost f X p) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨∅, by constructor <;> simp, by simp [lossOf, opt_zero]⟩
    · obtain ⟨i, hi, he⟩ := opt_eq (meshCost f X p) hj0
      obtain ⟨C, hC, hl⟩ := ih i hi (by omega)
      have hs := Patch.singleton (allowed := (· ∈ meshSet p G)) (h.lt i j hi hj)
        ⟨i, by omega, rfl⟩ ⟨j, hj, rfl⟩
      refine ⟨_, hC.append hs (h.win_all.le (Nat.zero_le i) (by omega)) (h.lt i j hi hj).le, ?_⟩
      rw [hC.lossOf_append hs, mul_add, hl, he, lossOf, Finset.sum_singleton, meshCost]

theorem mesh_loss_le (hf : Continuous f) (X : Fin n → ℝ) (h : Mesh p G) :
    n * knotLoss f X (meshSet p G) ≤ opt (meshCost f X p) G := by
  obtain ⟨C, hC, hl⟩ := mesh_patch f X h G le_rfl
  rw [h.first, h.last] at hC
  have hP : PartitionOn (· ∈ meshSet p G) C := ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩
  rw [← hl, ← hP.histLoss_cont X hf]
  exact mul_le_mul_of_nonneg_left (knotLoss_le f X hP) (Nat.cast_nonneg n)

/-! ### Every partition is a chain -/

/-- The knots of B inside the window lie on the mesh. -/
def OnWin (B : Bins) (q : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ x, SharpRisk.IsKnot B x → x ∈ Ioo (q 0) (q m) → ∃ l ≤ m, x = q l

theorem Mesh.onWin (h : Mesh p G) (hB : PartitionOn (· ∈ meshSet p G) B) (hk : k + m ≤ G) :
    OnWin B (shiftMesh p k) m := by
  rintro x hx ⟨h1, h2⟩
  obtain ⟨u, hu, rfl⟩ : x ∈ meshSet p G := by
    obtain ⟨e, he, rfl | rfl⟩ := hx
    · exact (hB.knots e he).1
    · exact (hB.knots e he).2
  have h3 : k ≤ u := by
    by_contra hne
    exact absurd h1 (not_lt.2 (h.lt u k (by omega) (by omega)).le)
  have h4 : u < k + m := by
    by_contra hne
    exact absurd h2 (not_lt.2 (h.win_all.le (not_lt.1 hne) hu))
  exact ⟨u - k, by omega, by simp only [shiftMesh]; congr 1; omega⟩

section chain
variable (hf : Continuous f) (hB : FreePartition B) (hq : Win q m) (hK : OnWin B q m)
include hq hK

/-- A knot between two mesh points is a mesh point. -/
theorem win_index {i j : ℕ} (hij : i < j) (hj : j ≤ m) {x : ℝ} (hx : SharpRisk.IsKnot B x)
    (h : x ∈ Ioo (q i) (q j)) : ∃ l, i < l ∧ l < j ∧ x = q l := by
  obtain ⟨l, hl, rfl⟩ := hK x hx ⟨(hq.le (Nat.zero_le i) (by omega)).trans_lt h.1,
    h.2.trans_le (hq.le hj le_rfl)⟩
  refine ⟨l, ?_, ?_, rfl⟩ <;> by_contra hne
  · exact absurd h.1 (not_lt.2 (hq.le (not_lt.1 hne) (by omega)))
  · exact absurd h.2 (not_lt.2 (hq.le (not_lt.1 hne) hl))

include hf hB

/-- A step without a knot inside costs at most the squared error plus its count error. -/
theorem win_no_knot {i j : ℕ} (hij : i < j) (hj : j ≤ m)
    (h : ∀ l, i < l → l < j → ¬ SharpRisk.IsKnot B (q l)) : meshCost f X q i j ≤
      n * sqErr f X B (q i) (q j) + n * massErr f X (q i) (q j) ^ 2 / (q j - q i) := by
  have hlt := hq.lt i j hij hj
  rw [meshCost, binLossOf_bias hf X hlt, mul_add, mul_div_assoc]
  gcongr
  refine bias_le_sqErr hf hB (hq.mem (by omega)).1 hlt.le (hq.mem hj).2 fun x hx hx' => ?_
  obtain ⟨l, h1, h2, rfl⟩ := win_index hq hK hij hj hx' hx
  exact h l h1 h2 hx'

/-- The optimum up to a knot. The error E is needed if the window does not start at a knot. -/
theorem win_to_knot {E : ℝ} (hE0 : 0 ≤ E) (hE : ¬ SharpRisk.IsKnot B (q 0) →
      ∀ j, 0 < j → j ≤ m → n * massErr f X (q 0) (q j) ^ 2 / (q j - q 0) ≤ E)
    (j : ℕ) (hj : j ≤ m) (hKj : j ≠ 0 → SharpRisk.IsKnot B (q j)) :
    opt (meshCost f X q) j ≤ n * sqErr f X B (q 0) (q j) + E := by
  classical
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rwa [opt_zero, sqErr, intervalIntegral.integral_same, mul_zero, zero_add]
    let S := (Finset.range j).filter fun l => SharpRisk.IsKnot B (q l)
    rcases S.eq_empty_or_nonempty with hS | hS
    · have hno (l : ℕ) (hl : l < j) : ¬ SharpRisk.IsKnot B (q l) := fun h => by
        have : l ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hl, h⟩
        simp [hS] at this
      have h1 := win_no_knot (X := X) hf hB hq hK hj0 hj fun l _ h2 => hno l h2
      linarith [opt_le_one (meshCost f X q) hj0, hE (hno 0 hj0) j hj0 hj]
    · -- the last knot before j
      obtain ⟨h1, h3⟩ := Finset.mem_filter.1 (S.max'_mem hS)
      have hmax (l : ℕ) (hl : l ∈ S) := S.le_max' l hl
      set i := S.max' hS
      have hij := Finset.mem_range.1 h1
      have h4 := ih i hij (hij.le.trans hj) fun _ => h3
      have h5 : meshCost f X q i j = n * sqErr f X B (q i) (q j) := by
        rw [meshCost, cost_between hB (hq.mem (by omega)).1 (hq.lt i j hij hj) (hq.mem hj).2 h3
          (hKj hj0.ne') fun x hx hx' => ?_]
        obtain ⟨l, h6, h7, rfl⟩ := win_index hq hK hij hj hx' hx
        exact h6.not_ge (hmax l (Finset.mem_filter.2 ⟨Finset.mem_range.2 h7, hx'⟩))
      have h6 := sqErr_add (X := X) hf hB hq.nonneg (hq.le (Nat.zero_le i) (by omega))
        (hq.lt i j hij hj).le (hq.mem hj).2
      rw [← h6, mul_add]
      linarith [opt_le (meshCost f X q) hij]

end chain

/-- The end errors of a window of m cells. -/
def winErr (f : ℝ → ℝ) (X : Fin n → ℝ) (q : ℕ → ℝ) (m : ℕ) : ℝ :=
  (⨆ j : Fin m, n * massErr f X (q 0) (q (j+1)) ^ 2 / (q (j+1) - q 0)) +
    ⨆ i : Fin m, n * massErr f X (q i) (q m) ^ 2 / (q m - q i)

theorem winErr_parts (f : ℝ → ℝ) (X : Fin n → ℝ) (hq : Win q m) :
    0 ≤ (⨆ j : Fin m, n * massErr f X (q 0) (q (j+1)) ^ 2 / (q (j+1) - q 0)) ∧
      0 ≤ ⨆ i : Fin m, n * massErr f X (q i) (q m) ^ 2 / (q m - q i) := by
  refine ⟨Real.iSup_nonneg fun j => div_nonneg (by positivity) (sub_nonneg.2 ?_),
    Real.iSup_nonneg fun i => div_nonneg (by positivity) (sub_nonneg.2 ?_)⟩
  · exact hq.le (Nat.zero_le _) j.isLt
  · exact hq.le i.isLt.le le_rfl

/-- Lemma A3 for a window of any mesh. -/
theorem win_lower (hf : Continuous f) (hB : FreePartition B) (hq : Win q m) (hK : OnWin B q m)
    (hm : 0 < m) : opt (meshCost f X q) m ≤ n * sqErr f X B (q 0) (q m) + winErr f X q m := by
  classical
  have h0 := winErr_parts f X hq
  have hl (j : ℕ) (hj0 : 0 < j) (hj : j ≤ m) := le_ciSup (Finite.bddAbove_range fun j : Fin m =>
    n * massErr f X (q 0) (q (j+1)) ^ 2 / (q (j+1) - q 0)) ⟨j-1, by omega⟩
  have hr (i : ℕ) (hi : i < m) := le_ciSup (Finite.bddAbove_range fun i : Fin m =>
    n * massErr f X (q i) (q m) ^ 2 / (q m - q i)) ⟨i, hi⟩
  unfold winErr
  set E := ⨆ j : Fin m, n * massErr f X (q 0) (q (j+1)) ^ 2 / (q (j+1) - q 0)
  have hE (j : ℕ) (hj0 : 0 < j) (hj : j ≤ m) :
      n * massErr f X (q 0) (q j) ^ 2 / (q j - q 0) ≤ E := by
    have := hl j hj0 hj
    simp only at this
    rwa [show j - 1 + 1 = j by omega] at this
  let S := (Finset.range m).filter fun l => l ≠ 0 → SharpRisk.IsKnot B (q l)
  have hS : S.Nonempty := ⟨0, by simp [S, hm]⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (S.max'_mem hS)
  have hmax (l : ℕ) (hl : l ∈ S) := S.le_max' l hl
  set i := S.max' hS
  have him := Finset.mem_range.1 h1
  have h3 := win_to_knot (X := X) hf hB hq hK h0.1 (fun _ => hE) i him.le h2
  have h4 := win_no_knot (X := X) hf hB hq hK him le_rfl fun l h5 h6 hx =>
    h5.not_ge (hmax l (Finset.mem_filter.2 ⟨Finset.mem_range.2 h6, fun _ => hx⟩))
  have h5 := hr i him
  have h6 := sqErr_add (X := X) hf hB hq.nonneg (hq.le (Nat.zero_le i) him.le)
    (hq.lt i m him le_rfl).le hq.le_one
  rw [← h6, mul_add]
  linarith [opt_le (meshCost f X q) him]

/-! ### The least loss is the least cost of a chain -/

theorem zero_knot (hB : FreePartition B) : SharpRisk.IsKnot B 0 := by
  obtain ⟨e, he, h1⟩ := hB.covers 0 ⟨le_rfl, zero_lt_one⟩
  exact ⟨e, he, Or.inl (le_antisymm (hB.proper e he).1 h1.1)⟩

theorem one_knot (hB : FreePartition B) : SharpRisk.IsKnot B 1 := by
  obtain ⟨e₀, he₀, -⟩ := hB.covers 0 ⟨le_rfl, zero_lt_one⟩
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image B Prod.snd ⟨e₀, he₀⟩
  have h1 := hB.proper e he
  refine ⟨e, he, Or.inr (le_antisymm (not_lt.1 fun hlt => ?_) h1.2.2)⟩
  obtain ⟨d, hd, h2⟩ := hB.covers e.2 ⟨h1.1.trans h1.2.1.le, hlt⟩
  exact absurd h2.2 (not_lt.2 (hmax d hd))

theorem mesh_unit (h : Mesh p G) : PartitionOn (· ∈ meshSet p G) {(0,1)} := by
  have hs := Patch.singleton (allowed := (· ∈ meshSet p G)) zero_lt_one
    ⟨0, Nat.zero_le _, h.first.symm⟩ ⟨G, le_rfl, h.last.symm⟩
  exact ⟨hs.proper, hs.knots, hs.sep, hs.covers⟩

/-- Lower bounds for the loss of all partitions are lower bounds for the least loss. -/
theorem le_knotLoss (h : Mesh p G) (X : Fin n → ℝ) {c : ℝ}
    (hc : ∀ B, PartitionOn (· ∈ meshSet p G) B → c ≤ n * histLoss f X B) :
    c ≤ n * knotLoss f X (meshSet p G) := by
  have : Nonempty {C : Bins // PartitionOn (· ∈ meshSet p G) C} := ⟨⟨_, mesh_unit h⟩⟩
  rw [knotLoss, Real.mul_iInf_of_nonneg n.cast_nonneg]
  exact le_ciInf fun B => hc B.1 B.2

/-- **The least loss on a mesh is the least cost of a chain.** -/
theorem mesh_loss_eq (hf : Continuous f) (X : Fin n → ℝ) (h : Mesh p G) :
    n * knotLoss f X (meshSet p G) = opt (meshCost f X p) G := by
  refine le_antisymm (mesh_loss_le hf X h) (le_knotLoss h X fun B hB => ?_)
  have hK := h.onWin (k := 0) (m := G) hB (by omega)
  rw [shift_zero] at hK
  have h1 := win_to_knot (X := X) hf hB.free h.win_all hK le_rfl
    (fun hne => absurd (h.first.symm ▸ zero_knot hB.free) hne) G le_rfl
    fun _ => h.last.symm ▸ one_knot hB.free
  rw [add_zero, h.first, h.last] at h1
  exact h1

/-! ### Blocks of m cells -/

/-- The optimum over consecutive blocks. -/
theorem mesh_blocks (f : ℝ → ℝ) (X : Fin n → ℝ) (p : ℕ → ℝ) (m N : ℕ) :
    opt (meshCost f X p) (N*m) ≤
      ∑ J ∈ Finset.range N, opt (meshCost f X (shiftMesh p (J*m))) m := by
  induction N with
  | zero => simp [opt_zero]
  | succ N ih =>
    have h := opt_add (meshCost f X p) (N*m) m
    simp only [meshCost_shift] at h
    rw [Finset.sum_range_succ, Nat.succ_mul]
    linarith

/-- **Upper bound.** Complete blocks, and the r cells that remain. -/
theorem mesh_le_sum (hf : Continuous f) (X : Fin n → ℝ) (h : Mesh p G) {N r : ℕ}
    (hN : N*m + r = G) : n * knotLoss f X (meshSet p G) ≤
      ∑ J ∈ Finset.range N, opt (meshCost f X (shiftMesh p (J*m))) m +
        opt (meshCost f X (shiftMesh p (N*m))) r := by
  rw [mesh_loss_eq hf X h]
  have h1 := opt_add (meshCost f X p) (N*m) r
  simp only [meshCost_shift, hN] at h1
  linarith [mesh_blocks f X p m N]

/-- **Lower bound.** The complete blocks cost at most the least loss plus the end errors. Any set of
blocks may be left out. -/
theorem sum_le_mesh (hf : Continuous f) (X : Fin n → ℝ) (h : Mesh p G) (hm : 0 < m) {N : ℕ}
    (hN : N*m ≤ G) {T : Finset ℕ} (hT : T ⊆ Finset.range N) :
    ∑ J ∈ T, opt (meshCost f X (shiftMesh p (J*m))) m ≤
      n * knotLoss f X (meshSet p G) + ∑ J ∈ T, winErr f X (shiftMesh p (J*m)) m := by
  rw [← sub_le_iff_le_add]
  refine le_knotLoss h X fun B hB => ?_
  rw [sub_le_iff_le_add]
  let z (J : ℕ) : ℝ := p (J*m)
  have hJ (J : ℕ) (hJ : J ≤ N) : J*m ≤ G := (Nat.mul_le_mul_right m hJ).trans hN
  have hz01 (J : ℕ) (h1 : J ≤ N) : z J ∈ Icc (0:ℝ) 1 := h.win_all.mem (hJ J h1)
  have hzm (J : ℕ) (h1 : J + 1 ≤ N) : z J ≤ z (J+1) :=
    h.win_all.le (Nat.mul_le_mul_right m (Nat.le_succ J)) (hJ _ h1)
  have hs (J : ℕ) (hJ : J ≤ N) :
      ∑ i ∈ Finset.range J, sqErr f X B (z i) (z (i+1)) = sqErr f X B 0 (z J) := by
    induction J with
    | zero => simp [z, sqErr, h.first]
    | succ J ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      exact sqErr_add hf hB.free le_rfl (hz01 J (by omega)).1 (hzm J hJ) (hz01 (J+1) hJ).2
  have h1 : ∀ J ∈ T, opt (meshCost f X (shiftMesh p (J*m))) m ≤
      n * sqErr f X B (z J) (z (J+1)) + winErr f X (shiftMesh p (J*m)) m := fun J hJT => by
    have h2 : J*m + m ≤ G := by
      have := hJ (J+1) (Finset.mem_range.1 (hT hJT)); rwa [Nat.succ_mul] at this
    have h3 := win_lower (X := X) hf hB.free (h.win h2) (h.onWin hB h2) hm
    simpa only [z, shiftMesh, add_zero, Nat.succ_mul] using h3
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  gcongr
  refine (Finset.sum_le_sum_of_subset_of_nonneg hT fun J hJ _ => ?_).trans ((hs N le_rfl).trans_le
    (sqErr_mono hf hB.free le_rfl le_rfl (hz01 N le_rfl).1 (hz01 N le_rfl).2 le_rfl))
  exact intervalIntegral.integral_nonneg (hzm J (Finset.mem_range.1 hJ)) fun _ _ => sq_nonneg _

end OracleCount.GridGeneral
