module
public import GridH1.ProbeCells
public import GridH1.EnergyCut

/-! Interior cell count for all selected runs, with a common mark budget
on parents passing the energy test. -/
open Set Real MeasureTheory OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk

variable {n G N D Q c j : ℕ} {X : Fin n → ℝ} {P : Bins} {f g v : ℝ → ℝ}
  {w H R A B M lam E e b : ℝ} {O : Set ℝ} {S : Finset ℕ}

private theorem group_cells {τ : ℕ → ℝ} {Y : ℕ → ℤ → ℕ}
    (p : ∀ i ∈ S, 0 < τ i)
    (one : ∀ k ∈ S, let a := cellOf N (τ k)
      ∀ F : Finset ℕ, F ⊆ S → (∀ i ∈ F, τ i ∈ Ioc (left N a) (right N a)) →
      ∃ t, (F.image fun i => cellOf D (τ i)).card ≤ (2*c+1)*(Y a t+1))
    (total : let W := S.image fun i => cellOf N (τ i)
      ∀ t : ℕ → ℤ, (∑ a ∈ W, (Y a (t a):ℝ)) + W.card ≤ b) :
    ((S.image fun i => cellOf D (τ i)).card:ℝ) ≤ (2*c+1:ℝ)*b := by
  let W := S.image fun i => cellOf N (τ i)
  let F (a : ℕ) := S.filter fun i => cellOf N (τ i) = a
  let V (a : ℕ) := (F a).image fun i => cellOf D (τ i)
  have byParent (a) (ha : a ∈ W) : ∃ t, (V a).card ≤ (2*c+1)*(Y a t+1) := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ha
    refine one k hk _ (Finset.filter_subset _ _) ?_
    intro i hi
    obtain ⟨hs,eq⟩ := Finset.mem_filter.mp hi
    rw [← eq]
    exact cellOf_mem (p i hs)
  choose! t pay using byParent
  have sub : (S.image fun i => cellOf D (τ i)) ⊆ W.biUnion V := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ hi,
      Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩,rfl⟩⟩
  have cost := ((Finset.card_le_card sub).trans Finset.card_biUnion_le).trans
    (Finset.sum_le_sum pay)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at cost
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at cost
  exact le_trans (by exact_mod_cast cost) (mul_le_mul_of_nonneg_left (total t) (by positivity))

theorem interior_cells (hf : PosDens f g lam) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (fit : GridFit f X G P) (hx : ∀ i, 0 ≤ X i)
    (hn : 0 < n) (hg : 0 < G) (hq : 0 < Q) (hr : 0 < R) (hw : 0 < w)
    (short : width N ≤ lam*w)
    (en : HasEnergyOn v 0 1 E) (ep : 0 < e) (low : n*(e*width N) ≤ (R/2)^2)
    (curve : ∀ x ∈ Icc (0:ℝ) 1,
      before (times f X) (prim f x) - n*prim f x - √(n:ℝ)*v (prim f x) = drift X P x)
    (scale : M*(2*Q/G) ≤ c*width (N+j)) (le : H ≤ R)
    (valid : ∀ i ∈ S, 0 < i ∧ i < G)
    (hit : ∀ i ∈ S, |drift X P ((i:ℝ)/G)| ≤ H)
    (inside : ∀ i ∈ S, InteriorSite g A B O X P G w R i)
    (marks : ∀ F : Finset ℕ, F ⊆ S →
      let W := F.image fun i => cellOf N (gridTime f G i)
      ∀ t : ℕ → ℤ, (∑ a ∈ W, (scanCount (gridTime f G) n Q (left N a) R
        (probeIndices (gridTime f G) G Q N a) (t a) (times f X):ℝ)) + W.card ≤ b) :
    ((S.image fun i => cellOf (N+j) (gridTime f G i)).card:ℝ) ≤
      (2*c+1:ℝ)*b + (2:ℝ)^j*(E/e) := by
  let τ := gridTime f G
  let ok (i) := HasEnergyOn v (left N (cellOf N (τ i))) (right N (cellOf N (τ i))) e
  let U := S.filter ok
  let F := S.filter fun i => ¬ ok i
  let idx (i) := cellOf (N+j) (τ i)
  have us : U ⊆ S := Finset.filter_subset _ _
  have fs : F ⊆ S := Finset.filter_subset _ _
  have loc (i) (hi : i ∈ S) : τ i ∈ Ioc (0:ℝ) 1 := by
    have := (valid i hi).1
    exact ⟨prim_zero.symm.le.trans_lt (hf.strict (show 0 < (i:ℝ)/G by positivity)),
      (gridTime_mem hf.toDens hg (valid i hi).2.le).2⟩
  have cost := en.failing_descendants_card ep (fun i hi => loc i (fs hi))
    (fun _ hi => (Finset.mem_filter.mp hi).2) j
  have cover : S.image idx ⊆ U.image idx ∪ F.image idx := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    by_cases h : ok i
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,h⟩))
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,h⟩))
  have cnt := Nat.cast_le (α := ℝ) |>.mpr
    ((Finset.card_le_card cover).trans (Finset.card_union_le _ _))
  rw [Nat.cast_add] at cnt
  refine cnt.trans (add_le_add ?_ cost)
  let Y (a : ℕ) (t : ℤ) := scanCount τ n Q (left N a) R (probeIndices τ G Q N a) t (times f X)
  refine group_cells (Y := Y) (fun i hi => (loc i (us hi)).1) ?_ (marks _ us)
  intro k hk a W sub mem
  have t := loc k (us hk)
  exact (inside k (us hk)).cells hf bound fit hx hn hg hq hr hw (cellOf_lt t.1 t.2)
    (cellOf_mem t.1) short (Finset.mem_filter.mp hk).2 low curve scale le
    (fun i hi => ⟨(valid i (us (sub hi))).2.le,mem i hi⟩)
    (fun i hi => hit i (us (sub hi)))

end OracleCount.GridH1
