module
public import GridCounts.MixPieces
import Mathlib.Tactic

/-! # The total charge for a finite subdivision

For oracle/notes/ratio-one-general.md, §§2–3, Corollary 3.
A chain of N pieces contributes 2N short intervals. The bound
on their total charge is independent of the number of windows.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
namespace CoverBlock

variable {n : ℕ} {T G a δ ζ R d l b r : ℝ} {f : ℝ → ℝ}
variable {N : ℕ}

theorem chain (z : ℕ → ℝ) (hN : 0 < N) (hz : ∀ i < N, z i ≤ z (i+1))
    (hc : ∀ i < N, ∃ v : CoverBlock n T G a δ ζ R d (z i) (z (i+1)) f, v.m = 2) :
    ∃ v : CoverBlock n T G a δ ζ R d (z 0) (z N) f, v.m = 2*N := by
  induction N, hN using Nat.le_induction with
  | base => simpa using hc 0 Nat.zero_lt_one
  | succ i hi ih =>
    obtain ⟨x,hx⟩ := ih (fun j hj => hz j (by omega)) (fun j hj => hc j (by omega))
    obtain ⟨y,hy⟩ := hc i (by omega)
    have hle : z 0 ≤ z i := by
      have hmono : MonotoneOn z (Iic i) := monotoneOn_of_le_succ ordConnected_Iic
        (fun j _ hj _ => hz j (Nat.lt_succ_of_le hj))
      exact hmono (mem_Iic.mpr (Nat.zero_le i)) (mem_Iic.mpr le_rfl) (Nat.zero_le _)
    refine ⟨append hle (hz i (by omega)) x y,?_⟩
    change x.m + y.m = 2*(i+1)
    omega

variable (v : CoverBlock n T G a δ ζ R d 0 1 f) (hR : 0 < R)

include hR in
def finish : GuardedCover n v.k v.m v.p T G a δ ζ R f where
  W := v.W
  L i := (v.S i).1
  U i := (v.S i).2
  A i := (v.F i).1
  B i := (v.F i).2
  radius := hR
  ordered := v.ordered
  guard i := (v.window i).2.2.1
  short i := ⟨(v.short i).1,(v.short i).2.1,(v.short i).2.2.1⟩
  separated := v.separated
  flat i := (v.flat i).2.2
  cover := by
    rintro t ⟨ht,hw⟩
    rcases v.cover t ht with h|h|h
    · exact (hw (mem_iUnion.mpr h)).elim
    · exact Or.inl (mem_iUnion.mpr h)
    · exact Or.inr (mem_iUnion.mpr h)

theorem charge (ht : 0 < T) (hm : v.m = 2*N) :
    (∑ i, (1 + T*((v.finish hR).U i-(v.finish hR).L i))) ≤ (N:ℝ)*(2+6*ζ*T) := by
  refine le_trans (Finset.sum_le_sum (s := Finset.univ)
    (g := fun _ : Fin v.m => 1 + T*(3*ζ)) fun i _ =>
      add_le_add_right (mul_le_mul_of_nonneg_left (v.short i).2.2.2 ht.le) 1) ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hm]
  push_cast
  exact le_of_eq (by ring)

end CoverBlock
end OracleCount.GridCone
