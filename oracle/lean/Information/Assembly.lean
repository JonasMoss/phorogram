module

public import SharpRisk.Joining

/-! # A finite code for partially adaptive blocks

A deterministic equal-bin patch costs no choices. On a block of M cells,
choose from partitions with endpoints on the block mesh. Encoding only
left endpoints bounds the log menu cost by (M+1) log 2 per active block.
Joining the menus uses the same knots for every sample. -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.Information
open SharpRisk
variable {n N M : ℕ}

/-- Two patches of the same interval are equal if the sets of left endpoints
agree. The proof also applies on proper subintervals of the unit interval. -/
private theorem patch_subset_of_left {B C : Bins} {l r : ℝ}
    (hb : Patch (fun _ => True) l r B)
    (hc : Patch (fun _ => True) l r C) (h : B.image Prod.fst = C.image Prod.fst) :
    B ⊆ C := by
  intro e he
  obtain ⟨d,hd,heq⟩ := Finset.mem_image.mp (h ▸
    (Finset.mem_image_of_mem Prod.fst he) : e.1 ∈ C.image Prod.fst)
  have aux {U V : Bins} (hu : Patch (fun _ => True) l r U)
      (hv : Patch (fun _ => True) l r V)
      (hh : U.image Prod.fst = V.image Prod.fst)
      {a b : ℝ × ℝ} (ha : a ∈ U) (hb' : b ∈ V) (he' : b.1 = a.1) : a.2 ≤ b.2 := by
    by_contra! hlt
    obtain ⟨ha0,ha1,ha2⟩ := hu.proper a ha
    obtain ⟨hb0,hb1,hb2⟩ := hv.proper b hb'
    obtain ⟨c, hc', hl, hr⟩ := hv.covers b.2 ⟨by linarith, by linarith⟩
    have hc1 : c.1 = b.2 := by
      rcases hv.sep b hb' c hc' with rfl | h1 | h2 <;> linarith
    obtain ⟨z,hz,hz1⟩ := Finset.mem_image.mp
      (show c.1 ∈ U.image Prod.fst by rw [hh]; exact Finset.mem_image_of_mem _ hc')
    have hz2 := (hu.proper z hz).2.1
    rcases hu.sep a ha z hz with rfl | h1 | h2 <;> linarith
  have ed : e = d := Prod.ext heq.symm
    (le_antisymm (aux hb hc h he hd heq) (aux hc hb h.symm hd he heq.symm))
  exact ed.symm ▸ hd

/-- The dynamic program attains its optimum with both endpoints on the grid. -/
private theorem mesh_opt_patch (f : ℝ → ℝ) (X : Fin n → ℝ)
    (hN : 0 < N) (hM : 0 < M) (J : ℕ) (pts : Finset ℝ)
    (hpts : ∀ i ≤ M, node N M J i ∈ pts) {j : ℕ} (hj : j ≤ M) :
    ∃ C, Patch (fun _ => True) (node N M J 0) (node N M J j) C ∧
      C ⊆ pts ×ˢ pts ∧ n * lossOf f X C = opt (blockCost f X N M J) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · exact ⟨∅,patch_empty _, Finset.empty_subset _, by simp [lossOf,opt_zero]⟩
    obtain ⟨i,hi,he⟩ := opt_eq (blockCost f X N M J) hj'
    obtain ⟨C,hC,hsub,hl⟩ := ih i hi (hi.le.trans hj)
    have hlt := node_strict hN hM J hi
    have hs := Patch.singleton (allowed := fun _ => True) hlt trivial trivial
    refine ⟨_,hC.append hs (node_mono N M J (Nat.zero_le i)) hlt.le,
      Finset.union_subset hsub (Finset.singleton_subset_iff.mpr ?_),?_⟩
    · exact Finset.mem_product.mpr ⟨hpts _ (hi.le.trans hj), hpts _ hj⟩
    · rw [hC.lossOf_append hs, mul_add, hl, he, lossOf, Finset.sum_singleton, blockCost]

private theorem adaptive_menu (f : ℝ → ℝ) (n : ℕ) (hN : 0 < N) (hM : 0 < M) (J : ℕ) :
    ∃ L : Finset Bins,
      (∀ C ∈ L, Patch (fun _ => True) ((J:ℝ)/N) (((J:ℝ)+1)/N) C) ∧
      L.card ≤ 2^(M+1) ∧
      ∀ X : Fin n → ℝ, ∃ C ∈ L, n * lossOf f X C = blockOpt f X N M J := by
  classical
  let pts := (Finset.range (M+1)).image (node N M J)
  let valid := Patch (fun _ => True) ((J:ℝ)/N) (((J:ℝ)+1)/N)
  let L := (pts ×ˢ pts).powerset.filter valid
  have hall (C) (h : C ∈ L) : valid C := (Finset.mem_filter.mp h).2
  refine ⟨L,hall,?_,?_⟩
  · have h : L.card ≤ pts.powerset.card := by
      apply Finset.card_le_card_of_injOn (fun B => B.image Prod.fst)
      · intro B hb
        apply Finset.mem_powerset.mpr
        intro x hx
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_product.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1) he)).1
      · intro B hb C hc he
        exact Finset.Subset.antisymm
          (patch_subset_of_left (hall B hb) (hall C hc) he)
          (patch_subset_of_left (hall C hc) (hall B hb) he.symm)
    rw [Finset.card_powerset] at h
    exact h.trans (Nat.pow_le_pow_right (by decide)
      (Finset.card_image_le.trans_eq (Finset.card_range _)))
  · intro X
    have hpts (i) (hi : i ≤ M) : node N M J i ∈ pts :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    obtain ⟨C,hC,hs,he⟩ := mesh_opt_patch f X hN hM J pts hpts (le_refl M)
    rw [node_first, node_end N J hM] at hC
    exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hC⟩,he⟩

private theorem equal_patch (f : ℝ → ℝ) (n : ℕ) (hN : 0 < N) (hb : 0 < M)
    (J j : ℕ) : ∃ C, Patch (fun _ => True) (node N M J 0) (node N M J j) C ∧
      ∀ X : Fin n → ℝ, n * lossOf f X C =
        ∑ i ∈ Finset.range j, n * binLossOf f X (node N M J i) (node N M J (i+1)) := by
  induction j with
  | zero => exact ⟨∅, patch_empty _, fun _ => by simp [lossOf]⟩
  | succ j ih =>
    obtain ⟨C,hC,hc⟩ := ih
    have hlt := node_strict hN hb J (Nat.lt_succ_self j)
    have hs := Patch.singleton (allowed := fun _ => True) hlt trivial trivial
    refine ⟨_,hC.append hs (node_mono N M J (Nat.zero_le j)) hlt.le,fun X => ?_⟩
    rw [hC.lossOf_append hs, mul_add, hc, Finset.sum_range_succ, lossOf, Finset.sum_singleton]

/-- Concatenate finite block menus. The log menu size is subadditive. -/
private theorem concatenate (f : ℝ → ℝ) (n : ℕ)
    (cost : ℕ → (Fin n → ℝ) → ℝ) (cap : ℕ → ℕ) (J : ℕ)
    (h : ∀ j < J, ∃ L : Finset Bins,
      (∀ C ∈ L, Patch (fun _ => True) ((j:ℝ)/N) (((j:ℝ)+1)/N) C) ∧
      L.card ≤ cap j ∧
      ∀ X : Fin n → ℝ, ∃ C ∈ L, n * lossOf f X C = cost j X) :
    ∃ L : Finset Bins, (∀ C ∈ L, Patch (fun _ => True) 0 ((J:ℝ)/N) C) ∧
      L.card ≤ ∏ j ∈ Finset.range J, cap j ∧
      ∀ X : Fin n → ℝ, ∃ C ∈ L, n * lossOf f X C = ∑ j ∈ Finset.range J, cost j X := by
  induction J with
  | zero =>
    refine ⟨{∅},?_,by simp,fun X => ⟨∅,by simp,by simp [lossOf]⟩⟩
    intro C hc
    obtain rfl := Finset.mem_singleton.mp hc
    simpa using patch_empty 0
  | succ J ih =>
    obtain ⟨A,hA,ha,hxa⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    obtain ⟨B,hB,hb,hxb⟩ := h J (Nat.lt_succ_self J)
    let join := fun p : Bins × Bins => p.1 ∪ p.2
    refine ⟨(A ×ˢ B).image join,?_,?_,?_⟩
    · intro C hc
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨ha',hb'⟩ := Finset.mem_product.mp hab
      rw [Nat.cast_succ]
      exact (hA a ha').append (hB b hb') (by positivity) (by gcongr; linarith)
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.prod_range_succ]
      exact Nat.mul_le_mul ha hb
    · intro X
      obtain ⟨a,ha',ea⟩ := hxa X
      obtain ⟨b,hb',eb⟩ := hxb X
      refine ⟨a ∪ b, Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha',hb'⟩,rfl⟩,?_⟩
      rw [(hA a ha').lossOf_append (hB b hb'),mul_add,ea,eb,Finset.sum_range_succ]

/-- Outside S the layout uses b J fixed equal bins in block J. On S the
oracle can select an arbitrary union of adjacent fine cells. This single
finite menu works simultaneously for all observations X. -/
public theorem assemble_menu (f : ℝ → ℝ) (n : ℕ) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (b : ℕ → ℕ) (hb : ∀ J < N, 0 < b J) (S : Finset ℕ) :
    ∃ menu : Finset Bins, (∀ B ∈ menu, FreePartition B) ∧
      menu.card ≤ (2^(M+1))^S.card ∧
      ∀ X : Fin n → ℝ, ∃ B ∈ menu, n * lossOf f X B =
        ∑ J ∈ Finset.range N, if J ∈ S then blockOpt f X N M J
          else ∑ i ∈ Finset.range (b J),
            n * binLossOf f X (node N (b J) J i) (node N (b J) J (i+1)) := by
  let cost := fun J (X : Fin n → ℝ) => if J ∈ S then blockOpt f X N M J
    else ∑ i ∈ Finset.range (b J), n * binLossOf f X (node N (b J) J i) (node N (b J) J (i+1))
  let cap := fun J => if J ∈ S then 2^(M+1) else (1 : ℕ)
  have each (J) (hj : J < N) : ∃ L : Finset Bins,
      (∀ C ∈ L, Patch (fun _ => True) ((J:ℝ)/N) (((J:ℝ)+1)/N) C) ∧
      L.card ≤ cap J ∧
      ∀ X : Fin n → ℝ, ∃ C ∈ L, n * lossOf f X C = cost J X := by
    by_cases ha : J ∈ S
    · simpa only [cost,cap,ite_eq_left ha] using adaptive_menu f n hN hM J
    obtain ⟨C,hC,hc⟩ := equal_patch f n hN (hb J hj) J (b J)
    rw [node_first, node_end N J (hb J hj)] at hC
    refine ⟨{C},?_, by simp [cap,ha], fun X => ⟨C, by simp, ?_⟩⟩
    · simpa using hC
    · simpa only [cost,ite_eq_right ha] using hc X
  obtain ⟨L,hL,hl,hx⟩ := concatenate (N := N) f n cost cap N each
  rw [div_self (by positivity : (N:ℝ) ≠ 0)] at hL
  refine ⟨L,fun C hc => ?_,hl.trans ?_,hx⟩
  · have h := hL C hc
    exact ⟨h.proper,h.knots,h.sep,h.covers⟩
  · unfold cap
    rw [← Finset.prod_filter,Finset.prod_const,Finset.filter_mem_eq_inter]
    exact Nat.pow_le_pow_right (by positivity) (Finset.card_le_card Finset.inter_subset_right)

end OracleCount.Information
