module
public import GridCounts.StableVisitPartnerData
public import GridCounts.JumpTieSlice
import Mathlib.Tactic

/-! # Increment changes under a partial exchange

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The strip separation has an upper bound at every exchange site. Thus
the height change bound also covers unmarked lattice times, including
the right endpoint used in a doubled cell prediction.
-/

open Real ProbabilityTheory
open Set (Icc)
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k : ℕ} {S : VisitScheme k} {u D K J H κ b : ℝ} {P R : Finset (Fin k)}
    {p q : Path × Path} {v w : Fin k → ℝ}

theorem VisitScheme.partners.shift_height (h : S.partners D b v w P R)
    (hf : S.fits u D K J H κ v) (hκ : 0 < κ) (n : Fin k) :
    |visitHeights w n - visitHeights v n| ≤ κ*√u := by
  obtain ⟨f,rfl,_⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hr,ha⟩ := hf
  rw [VisitScheme.flipAt,S.restrict_heights,visitExchange]
  split
  · next hh =>
      obtain ⟨i,hi,hx,hy⟩ := ha n hh.1.1
      exact (visitSwap_abs _ _ _ _).trans ((hr i hi).gap hx hy).2
  rw [sub_self,abs_zero]
  positivity

theorem VisitScheme.partners.shift
    (h : S.partners D b (lineSteps k 0 u p) (lineSteps k 0 u q) P R)
    (hf : S.fits u D K J H κ (lineSteps k 0 u p)) (hu : 0 < u) (hκ : 0 < κ) :
    ∀ a ∈ latticeSites 0 u ∩ Icc 0 (u*k), ∀ b ∈ latticeSites 0 u ∩ Icc 0 (u*k),
      |(linePath q a-linePath q b)-(linePath p a-linePath p b)| ≤ 2*κ*√u := by
  have hs (a : ℝ) (ha : a ∈ latticeSites 0 u ∩ Icc 0 (u*k)) :
      |(linePath q a-linePath q 0)-(linePath p a-linePath p 0)| ≤ κ*√u := by
    obtain ⟨i,rfl⟩ := jump_site_index hu ha
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,Nat.cast_zero,mul_zero,sub_self,abs_zero]
      positivity
    | succ n =>
      simpa only [visitHeights_steps,Fin.val_succ] using h.shift_height hf hκ n
  intro a ha b hb
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (hs a ha),abs_le.mp (hs b hb)]

end OracleCount.GridCone
