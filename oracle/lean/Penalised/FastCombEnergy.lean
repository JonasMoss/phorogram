module
public import Penalised.FastCombShape
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Lattice count and discrete Dirichlet energy. Only mesh increments within four bandwidths of a tooth can contribute. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombEnergy
open Real Set CombTent CombMesh CombShape
open scoped Classical

variable {m q : ℕ} {d x y w b : ℝ}

def lattice (l r : ℝ) := Finset.Icc ⌈l⌉ ⌊r⌋

theorem member {l r : ℝ} {i : ℤ} (hl : l ≤ i) (hr : (i:ℝ) ≤ r) :
    i ∈ lattice l r := Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hl,Int.le_floor.mpr hr⟩

theorem count {l r : ℝ} (h : l ≤ r) : ((lattice l r).card:ℝ) ≤ r-l+1 := by
  rw [lattice,Int.card_Icc]
  by_cases hh : 0 ≤ ⌊r⌋+1-⌈l⌉
  · rw [← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg hh]
    push_cast
    linarith [Int.floor_le r,Int.le_ceil l]
  rw [Int.toNat_eq_zero.mpr (le_of_not_ge hh),Nat.cast_zero]
  linarith

def strip (m : ℕ) (d w b : ℝ) (a : ℤ) :=
  Finset.univ.filter fun i : Fin m => |(i.val:ℝ)*d-w-a| ≤ 4*b

theorem strip_count (h : Setup q d x y b) (m : ℕ) (w : ℝ) (a : ℤ) :
    ((strip m d w b a).card:ℝ) * d ≤ 9*b := by
  let l := (w+a-4*b)/d
  let r := (w+a+4*b)/d
  have hl : l ≤ r := div_le_div_of_nonneg_right (by linarith [h.positive]) h.mesh.le
  have hc : (strip m d w b a).card ≤ (lattice l r).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin m => (i.val:ℤ))
    · intro i hi
      have hh := abs_le.mp (Finset.mem_filter.mp hi).2
      apply member
      · rw [Int.cast_natCast]
        exact (div_le_iff₀ h.mesh).mpr (by linarith)
      rw [Int.cast_natCast]
      exact (le_div_iff₀ h.mesh).mpr (by linarith)
    intro i _ j _ hij
    exact Fin.ext (Int.ofNat_injective hij)
  have hw := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans (count hl)) h.mesh.le
  unfold l r at hw
  rw [add_mul,sub_mul,div_mul_cancel₀ _ h.mesh.ne',div_mul_cancel₀ _ h.mesh.ne'] at hw
  linarith [h.mesh_le]

def used (m q : ℕ) (d x y b w : ℝ) :=
  Finset.univ.filter fun i : Fin m => CombMesh.slope (tent x y b w) q d i.val ≠ 0

theorem packing (h : Setup q d x y b) (w : ℝ) (S : Finset (Fin m))
    (hs : ∀ i ∈ S, (i.val:ℝ)*d ∈ Ioo x y ∧ phase w (i.val*d) ≤ 4*b) :
    (S.card:ℝ)*d ≤ 18*(y-x)*b := by
  let I := lattice (x-w-4*b) (y-w+4*b)
  have hi : (I.card:ℝ) ≤ 2*(y-x) :=
    (count (by linarith [h.long,h.positive] : x-w-4*b ≤ y-w+4*b)).trans
      (by linarith [h.long,h.small])
  have hu : S ⊆ I.biUnion (strip m d w b) := by
    intro i hi'
    obtain ⟨⟨hl,hr⟩,ha⟩ := hs i hi'
    unfold phase at ha
    exact Finset.mem_biUnion.mpr ⟨round ((i.val:ℝ)*d-w),
      member (by linarith [abs_le.mp ha]) (by linarith [abs_le.mp ha]),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  have he := (Finset.card_le_card hu).trans Finset.card_biUnion_le
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) h.mesh.le).trans ?_
  rw [Nat.cast_sum,Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun a _ => strip_count h m w a)).trans ?_
  rw [nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hi h.positive.le]

theorem used_count (h : Setup q d x y b) (m : ℕ) (w : ℝ) :
    ((used m q d x y b w).card:ℝ)*d ≤ 18*(y-x)*b :=
  packing h w _ (fun _ hi => charged h (Finset.mem_filter.mp hi).2)

def coord (q : ℕ) (d x y b w : ℝ) (i : Fin m) :=
  √d * CombMesh.slope (tent x y b w) q d i.val

theorem energy (h : Setup q d x y b) (m : ℕ) (w : ℝ) :
    (∑ i : Fin m, coord q d x y b w i ^ 2) ≤ 18*(y-x)*b := by
  rw [← Finset.sum_subset (Finset.subset_univ (used m q d x y b w)) (by
    intro i _ hi
    have he : CombMesh.slope (tent x y b w) q d i.val = 0 := by simpa [used] using hi
    simp [coord,he])]
  refine le_trans (b := ∑ _i ∈ used m q d x y b w, d) (Finset.sum_le_sum ?_) ?_
  · intro i _
    have he := pow_le_pow_left₀ (abs_nonneg _) (capped (x:=x) (y:=y) (w:=w) (b:=b)
      h.count h.mesh i.val) 2
    rw [sq_abs,one_pow] at he
    rw [coord,mul_pow,sq_sqrt h.mesh.le]
    exact mul_le_of_le_one_right h.mesh.le he
  simpa using used_count h m w

end OracleCount.Penalised.Extreme.Fast.CombEnergy
