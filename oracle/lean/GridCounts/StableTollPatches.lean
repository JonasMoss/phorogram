module
public import GridCounts.StableTollPatch
import Mathlib.Tactic

/-! # Positive density from concentration of prefix savings

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The factor five pays for the covering. Twice the local error
removes intervals where the gain could come from reoptimizing the
reference alone. The initial cut costs one more local error.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {G : ℕ → ℝ} {j K i a b d m n : ℕ} {C : ℝ}
variable {S : Set ℝ} {l r v H D e : ℝ} {x : ℕ → ℝ} {W : ℝ → ℝ}

theorem Route.toll_patches {M : ℝ} (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hK : 0 < K) (hC : 0 < C) (hd : 0 < d) (ha : a+d ≤ j)
    (hd' : (d:ℝ) ≤ D) (ht : tollTotal S W x j D v e)
    (hg : 8*tollGain S l x (fee W id v) j ≤ C*d)
    (hb : tollGain S l x (fee W id v) j - tollBarrierTail S l W x j K v (C*K)
      + 11*(e*|v|) + 5*C*M < tollGain S l x (fee W id v) a) :
    tollPatches S l W x j K v C M := by
  let G := tollGain S l x (fee W id v)
  let I := tollHeavy G j K d a C
  let s := tollBlock j K
  have hm (a b) (hab : a ≤ b) (hb : b ≤ j) : G a ≤ G b := hx.toll_gain_mono hs hab hb _
  have h₀ : 0 ≤ G 0 := by
    have hh := (hx.tollPrefix_min hs (P:=∅) (by simp [viaSites]) (Nat.zero_le _) (fee W id v)).2
    rw [tollPrefix_empty] at hh
    exact sub_nonneg.mpr hh
  have h₁ : G d ≤ e*|v| := by
    have h := tollTotal.single ht hd (by omega) (by rwa [Nat.sub_zero])
    rw [tollLocal,hx.left] at h
    exact h
  have h₂ := hx.toll_heavy hs hK hC.le (show a ≤ j by omega) (show d ≤ j by omega) W v
  have h₃ : 4*G j ≤ C*D := by
    change 8*G j ≤ _ at hg
    linarith only [hg,h₀.trans (hm 0 j (Nat.zero_le _) le_rfl),mul_le_mul_of_nonneg_left hd' hC.le]
  choose! p hp using (fun i (hi : i ∈ I) => tollHeavy.radius hm h₀ hK hC ha hg hi)
  obtain ⟨J,hJ,hdis,hbound⟩ := tollRadius.select hm hK (show I ⊆ range (j/K) from filter_subset ..) hp
  refine hx.toll_patch_filter hs hC ht h₃ hdis (fun i hi => hp i (hJ hi)) ?_
  dsimp only [I,G] at hbound h₂ h₁
  linarith only [hbound,h₂,h₁,hb]

end OracleCount.GridCone
