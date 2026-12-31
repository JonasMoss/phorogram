module
public import GridCounts.StableStripPath
import Mathlib.Tactic

/-! # Packing starts of blocks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A start excluding the next J starts at stride d reserves J distinct
indices. For overlapping blocks, a marked site can be charged only
once at each of the d possible offsets within a block.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem block_stride_le {d J j : ℕ} (hd : 0 < d) (I : Finset ℕ)
    (hi : ∀ i ∈ I, i < j) (hsep : ∀ i ∈ I, ∀ v : ℕ, 0 < v → v ≤ J → i+v*d ∉ I) :
    I.card * J ≤ j + J*d := by
  have diff {i k v w : ℕ} (hai : i ∈ I) (hak : k ∈ I) (hv : v < J)
      (h : i+v*d = k+w*d) : v ≤ w := by
    by_contra! hlt
    have he : i+(v-w)*d = k := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d hlt.le
      omega
    exact hsep i hai (v-w) (by omega) (by omega) (he.symm ▸ hak)
  suffices (I ×ˢ range J).card ≤ (range (j+J*d)).card by simpa using this
  refine card_le_card_of_injOn (fun p : ℕ × ℕ => p.1+p.2*d) ?_ ?_
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact mem_range.mpr (Nat.add_lt_add (hi _ h₁) (Nat.mul_lt_mul_of_pos_right (mem_range.mp h₂) hd))
  intro p hp q hq he
  obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
  obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
  have hv := le_antisymm (diff hp₁ hq₁ (mem_range.mp hp₂) he)
    (diff hq₁ hp₁ (mem_range.mp hq₂) he.symm)
  change p.1 + p.2*d = q.1 + q.2*d at he
  rw [hv] at he
  exact Prod.ext (Nat.add_right_cancel he) hv

theorem block_overlap_le {d j : ℕ} (I : Finset ℕ) (f : ℕ → Finset ℝ)
    (hi : ∀ i ∈ I, i+d ≤ j)
    (hdj : ∀ a < j, ∀ b < j, a ≠ b → Disjoint (f a) (f b))
    (hne : ∀ i ∈ I, ((Finset.Ico i (i+d)).biUnion f).Nonempty) :
    I.card ≤ d * (I.biUnion (fun i => (Finset.Ico i (i+d)).biUnion f)).card := by
  let U := I.biUnion (fun i => (Finset.Ico i (i+d)).biUnion f)
  have hw (i) (h : i ∈ I) : ∃ a z, a ∈ Finset.Ico i (i+d) ∧ z ∈ f a := by
    obtain ⟨z,hz⟩ := hne i h
    obtain ⟨a,ha,hz⟩ := mem_biUnion.mp hz
    exact ⟨a,z,ha,hz⟩
  choose! a z ha hz using hw
  suffices I.card ≤ (range d ×ˢ U).card by simpa [U] using this
  refine card_le_card_of_injOn (fun i => (a i-i,z i)) ?_ ?_
  · intro i h
    have he := mem_Ico.mp (ha i h)
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
      mem_biUnion.mpr ⟨i,h,mem_biUnion.mpr ⟨_,ha i h,hz i h⟩⟩⟩
  intro i h k hk he
  obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
  obtain ⟨hil,hir⟩ := mem_Ico.mp (ha i h)
  obtain ⟨hkl,hkr⟩ := mem_Ico.mp (ha k hk)
  have heq : a i = a k := by
    by_contra hne'
    exact disjoint_left.mp (hdj _ (hir.trans_le (hi i h)) _ (hkr.trans_le (hi k hk)) hne')
      (hz i h) (he₂.symm ▸ hz k hk)
  omega

end OracleCount.GridCone
