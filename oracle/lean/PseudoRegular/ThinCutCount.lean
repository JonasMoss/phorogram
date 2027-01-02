module

public import PseudoRegular.ThinSplit
import Mathlib.Tactic

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {A D Z : Set ℝ} {B X Y : Bins} {a b s : ℝ} {r : Bool}

theorem thinCount_union (r : Bool) (X Y : Bins) :
    thinCount r (X ∪ Y) ≤ thinCount r X + thinCount r Y := by
  cases r
  · exact Finset.card_union_le _ _
  exact runs_union_le _ _

theorem thinCount_insert (r : Bool) (X : Bins) (e : ℝ × ℝ) :
    thinCount r (insert e X) ≤ thinCount r X + 1 := by
  cases r
  · exact Finset.card_insert_le _ _
  exact runs_insert_le _ _

theorem thinCubes_union (hd : Disjoint X Y) :
    thinCubes (X ∪ Y) = thinCubes X + thinCubes Y := Finset.sum_union hd

theorem ThinCover.outer_disjoint (h : ThinCover Z B) (hab : a ≤ b) :
    Disjoint (B.filter fun e => e.2 ≤ a) (B.filter fun e => b ≤ e.1) := by
  refine Finset.disjoint_left.mpr fun e he hf => ?_
  obtain ⟨he,h1⟩ := Finset.mem_filter.mp he
  exact (h.knots _ he).1.not_ge (h1.trans (hab.trans (Finset.mem_filter.mp hf).2))

theorem ThinCover.outer_count (h : ThinCover Z B) (r : Bool) (hab : a ≤ b) :
    thinCount r (B.filter fun e => e.2 ≤ a) + thinCount r (B.filter fun e => b ≤ e.1) ≤
      thinCount r B + 1 := by
  let L := B.filter fun e => e.2 ≤ a
  let R := B.filter fun e => b ≤ e.1
  have hd : Disjoint L R := h.outer_disjoint hab
  have hs : L ∪ R ⊆ B := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  cases r
  · change L.card + R.card ≤ B.card+1
    rw [← Finset.card_union_of_disjoint hd]
    exact (Finset.card_le_card hs).trans (Nat.le_succ _)
  have hl : runStarts L ⊆ runStarts B := by
    intro e he
    obtain ⟨he,hp⟩ := mem_runStarts.mp he
    obtain ⟨he,ht⟩ := Finset.mem_filter.mp he
    exact mem_runStarts.mpr ⟨he,fun h' => hp (Finset.mem_filter.mpr
      ⟨h', (h.knots _ he).1.le.trans ht⟩)⟩
  have hd' : Disjoint (runStarts L) (runStarts R) :=
    hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  change (runStarts L).card + (runStarts R).card ≤ (runStarts B).card+1
  rw [← Finset.card_union_of_disjoint hd']
  by_cases hr : R.Nonempty
  · obtain ⟨f,hf,hm⟩ := Finset.exists_min_image R Prod.fst hr
    refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le f (runStarts B))
    intro e he
    rcases Finset.mem_union.mp he with he|he
    · exact Finset.mem_insert_of_mem (hl he)
    obtain ⟨he,hp⟩ := mem_runStarts.mp he
    obtain ⟨hb,ht⟩ := Finset.mem_filter.mp he
    by_cases hv : prev e ∈ B
    · have hlt : (prev e).1 < b := lt_of_not_ge fun hn => hp (Finset.mem_filter.mpr ⟨hv,hn⟩)
      obtain ⟨hf',htf⟩ := Finset.mem_filter.mp hf
      have hm' := hm _ he
      apply Finset.mem_insert.mpr
      left
      have hle : e.1 ≤ f.1 := by
        rcases h.sep _ hv _ hf' with hy|hy|hy
        · exact ((hlt.not_ge (hy.symm ▸ htf))).elim
        · exact hy
        · exact ((h.knots _ hf').1.not_ge (hy.trans (hlt.le.trans htf))).elim
      rcases h.sep _ hb _ hf' with hy|hy|hy
      · exact hy
      · exact ((h.knots _ hb).1.not_ge (hy.trans hm')).elim
      exact ((h.knots _ hf').1.not_ge (hy.trans hle)).elim
    exact Finset.mem_insert_of_mem (mem_runStarts.mpr ⟨hb,hv⟩)
  rw [Finset.not_nonempty_iff_eq_empty.mp hr]
  simp [runStarts] at *
  exact (Finset.card_le_card hl).trans (Nat.le_succ _)

end OracleCount.PseudoRegular
