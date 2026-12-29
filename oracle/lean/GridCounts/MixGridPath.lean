module
public import GridCounts.Seq
public import GridCounts.LongPathPartition
import Mathlib.Tactic

/-! # Finite grid partitions and lattice paths

For oracle/notes/ratio-one-general.md, §§1–3. The unshifted lattice of
spacing 1/G inside [0,1] is exactly the finite grid. Passing between
the path and partition descriptions preserves every bin.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem partition_lattice_path {G : ℕ} {B : Bins} (hg : 0 < G) (hb : PartitionOn (OnGrid G) B) :
    ∃ (x : ℕ → ℝ) (j : ℕ), x 0 = 0 ∧ x j = 1 ∧
      (∀ i ≤ j, x i ∈ latticeSites 0 (1/(G:ℝ))) ∧ (∀ i < j, x i < x (i+1)) ∧
      pathBins x j = B := by
  obtain ⟨j,g,hs⟩ := hb.gridSeq hg
  have hG : 0 < (G:ℝ) := Nat.cast_pos.mpr hg
  let x : ℕ → ℝ := fun i => (g i:ℝ)/G
  refine ⟨x,j,by simp [x,hs.zero],by simp [x,hs.last,hG.ne'],?_,?_,?_⟩
  · intro i _
    refine ⟨(g i:ℤ),?_⟩
    simp only [Int.cast_natCast,zero_add]
    unfold x
    ring
  · intro i hi
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (hs.lt i hi)) hG
  · apply Finset.ext
    intro e
    constructor
    · intro he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      exact hs.mem i (Finset.mem_range.mp hi)
    · intro he
      obtain ⟨i,hi,rfl⟩ := hs.all e he
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩

private theorem lattice_onGrid {G : ℕ} {t : ℝ} (hg : 0 < G)
    (hm : t ∈ latticeSites 0 (1/(G:ℝ))) (hl : 0 ≤ t) (hr : t ≤ 1) : OnGrid G t := by
  obtain ⟨i,hi⟩ := hm
  have ht : t = (i:ℝ)/G := by rw [← hi]; ring
  have hG : 0 < (G:ℝ) := Nat.cast_pos.mpr hg
  rw [ht,le_div_iff₀ hG,zero_mul] at hl
  rw [ht,div_le_one hG] at hr
  have hi₀ : 0 ≤ i := by exact_mod_cast hl
  refine ⟨i.toNat,Int.toNat_le.mpr (by exact_mod_cast hr),?_⟩
  rw [ht,← Int.cast_natCast (R := ℝ) i.toNat,Int.toNat_of_nonneg hi₀]

theorem lattice_path_partition {G j : ℕ} {x : ℕ → ℝ} (hg : 0 < G) (hl : x 0 = 0)
    (hr : x j = 1) (hm : ∀ i ≤ j, x i ∈ latticeSites 0 (1/(G:ℝ)))
    (hi : ∀ i < j, x i < x (i+1)) : PartitionOn (OnGrid G) (pathBins x j) := by
  have hx : BestPath (latticeSites 0 (1/(G:ℝ))) (fun _ _ => 0) x j :=
    ⟨hm,hi,by simp [pathCost]⟩
  have hp := hx.pathBins_partition hl hr
  refine ⟨hp.proper,?_,hp.sep,hp.covers⟩
  intro e he
  obtain ⟨h₁,h₂⟩ := hp.knots e he
  obtain ⟨h₀,hlt,h₃⟩ := hp.proper e he
  exact ⟨lattice_onGrid hg h₁ h₀ (hlt.le.trans h₃),lattice_onGrid hg h₂ (h₀.trans hlt.le) h₃⟩

end OracleCount.GridCone
