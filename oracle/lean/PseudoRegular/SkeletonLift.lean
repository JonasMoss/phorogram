module

public import PseudoRegular.SkeletonChain
public import PseudoRegular.GlobalChain
public import PseudoRegular.SubBridgeCrop
import Mathlib.Tactic

open MeasureTheory Set Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {k j : ℕ} {b : ChainRow k → Bool} {U : ChainRow k → Set ℝ}
    {l : ChainRow k → ℤ} {q : ChainRow k → ℚ}

def skeletonCrop (b : ChainRow k → Bool) (j : ℕ) (l : ChainRow k → ℤ)
    (q : ChainRow k → ℚ) (i : ChainRow k) : I :=
  projIcc 0 1 zero_le_one (((q i:ℝ) - skeletonPoint j (b i) (l i))/skeletonWidth j - 1/32)

namespace skeletonCells

theorem inside (h : skeletonCells U b j l q) (i : ChainRow k) :
    Icc (skeletonPoint j (b i) (l i)) (skeletonPoint j (b i) (l i) + skeletonWidth j)
      ⊆ U i ∩ Ioo 0 1 := by
  rw [← skeletonPoint_succ]
  exact (h.2 i).1

theorem interior (h : skeletonCells U b j l q) (i : ChainRow k) :
    0 < skeletonPoint j (b i) (l i) ∧
      skeletonPoint j (b i) (l i) + skeletonWidth j < 1 := by
  have he := le_add_of_nonneg_right (a := skeletonPoint j (b i) (l i)) (skeletonWidth_pos j).le
  exact ⟨(h.inside i (left_mem_Icc.mpr he)).2.1,(h.inside i (right_mem_Icc.mpr he)).2.2⟩

theorem separated (h : skeletonCells U b j l q)
    (hU : Pairwise fun i m => Disjoint (U i) (U m)) (i m : ChainRow k) (hne : i ≠ m) :
    skeletonPoint j (b i) (l i) + skeletonWidth j ≤ skeletonPoint j (b m) (l m) ∨
    skeletonPoint j (b m) (l m) + skeletonWidth j ≤ skeletonPoint j (b i) (l i) := by
  by_contra! hn
  have hw := skeletonWidth_pos j
  let x := max (skeletonPoint j (b i) (l i)) (skeletonPoint j (b m) (l m))
  have hi : x ∈ U i := (h.inside i ⟨le_max_left _ _,max_le (by linarith) hn.1.le⟩).1
  have hm : x ∈ U m := (h.inside m ⟨le_max_right _ _,max_le hn.2.le (by linarith)⟩).1
  exact Set.disjoint_left.mp (hU hne) hi hm

private theorem center_bounds (h : skeletonCells U b j l q) (i : ChainRow k) :
    1/8 < ((q i:ℝ) - skeletonPoint j (b i) (l i))/skeletonWidth j ∧
    ((q i:ℝ) - skeletonPoint j (b i) (l i))/skeletonWidth j < 7/8 := by
  have h1 := (h.2 i).2.1
  have h2 := (h.2 i).2.2
  rw [skeletonPoint_succ] at h2
  rw [lt_div_iff₀ (skeletonWidth_pos j),div_lt_iff₀ (skeletonWidth_pos j)]
  constructor <;> linarith

theorem crop_val (h : skeletonCells U b j l q) (i : ChainRow k) :
    (skeletonCrop b j l q i).val =
      ((q i:ℝ) - skeletonPoint j (b i) (l i))/skeletonWidth j - 1/32 := by
  obtain ⟨h1,h2⟩ := h.center_bounds i
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show
    ((q i:ℝ) - skeletonPoint j (b i) (l i))/skeletonWidth j - 1/32 ∈ I from
      ⟨by linarith,by linarith⟩))

theorem crop_bounds (h : skeletonCells U b j l q) (i : ChainRow k) :
    1/16 ≤ (skeletonCrop b j l q i).val ∧
    (skeletonCrop b j l q i).val + 1/16 ≤ 1-1/16 := by
  rw [h.crop_val i]
  obtain ⟨h1,h2⟩ := h.center_bounds i
  constructor <;> linarith


theorem crop_inside (h : skeletonCells U b j l q) (i : ChainRow k) :
    Icc ((q i:ℝ) - skeletonWidth j * (1/16) / 2)
      ((q i:ℝ) + skeletonWidth j * (1/16) / 2) ⊆ U i ∩ Ioo 0 1 := by
  have h1 := (h.2 i).2.1
  have h2 := (h.2 i).2.2
  rw [skeletonPoint_succ] at h2
  apply Subset.trans _ (h.inside i)
  intro x hx
  constructor <;> linarith [hx.1,hx.2,skeletonWidth_pos j]

private theorem crop_time (h : skeletonCells U b j l q) (i : ChainRow k) (u : I) :
    skeletonPoint j (b i) (l i) + skeletonWidth j *
      (projIcc 0 1 zero_le_one ((skeletonCrop b j l q i).val + 1/16*u.val)).val =
        (q i:ℝ) + skeletonWidth j * (1/16) * (u.val-1/2) := by
  obtain ⟨h1,h2⟩ := h.crop_bounds i
  have hi : (skeletonCrop b j l q i).val + 1/16*u.val ∈ I := by
    constructor <;> linarith [u.property.1,u.property.2]
  rw [projIcc_of_mem _ hi]
  simp only [h.crop_val i]
  have hw := skeletonWidth_pos j
  field_simp
  ring

/-- A chain stable inside the normalized central crops gives a robust
chain on the original path, at the exact rational midpoint centers. -/
theorem lift (h : skeletonCells U b j l q) {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    {X : Path} {Y : ChainPaths k}
    (hy : cropRows (skeletonCrop b j l q) (1/16) Y ∈ chainRobust k δ L 0)
    (he : ∀ i (u : I), X (projIcc 0 1 zero_le_one
      (skeletonPoint j (b i) (l i) + skeletonWidth j * u.val)) = √(skeletonWidth j) * Y i u) :
    X ∈ globalChain U := by
  have hw := skeletonWidth_pos j
  refine globalChain_of_local (q := fun i => (q i:ℝ)) (d := skeletonWidth j * (1/16))
    (by positivity) hδ hL (fun i => ?_) h.crop_inside hy ?_
  · exact_mod_cast h.1 i
  · intro i u
    rw [← h.crop_time i u,he,Real.sqrt_mul hw.le]
    simp only [cropRows,ContinuousMap.coe_mk]
    have hn : √(1/16) ≠ 0 := by positivity
    field_simp

end skeletonCells

end OracleCount.PseudoRegular
