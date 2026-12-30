module
public import GridCounts.StableTollStartsRate
public import GridCounts.StableRevealRule
import Mathlib.Tactic

/-! # Expensive starts with nearby visits by every competing prefix

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Apply the endpoint test to the common maximizers and discard exceptional starts.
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
variable {p s : ℕ} {y : ℕ → ℝ}

def tollNearPeaks (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K : ℕ)
    (v C d M : ℝ) :=
  ∃ I : Finset ℕ, M < (I.card:ℝ) ∧ ∀ i ∈ I, 0 < i ∧
    ∃ b, tollPeak (tollGain S 0 x (fee W id v)) j (C/8) i b ∧ i < b ∧
      C/16*↑(b-i) + C*K/2 < pinToll S 0 (x i) (x b) (fee W id v) ∧
      ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, Route S 0 (x b) y m → BestPath S (fee W id v) y m →
        ∃ k ≤ m, |y k - x i| ≤ d

theorem Route.toll_near_peaks {D M : ℝ} (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C)
    (hdens : M+M < ((tollStarts S 0 W x j K v C).card:ℝ))
    (h : ∃ I : Finset ℕ, (I.card:ℝ) ≤ M ∧
      ∀ i ∉ I, ∀ b : ℕ, i+2 ≤ b → b ≤ j →
        (tollPeakPlan v C).test S W (x (i+1)) (x b) x j →
        ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, Route S 0 (x b) y m → BestPath S (fee W id v) y m →
          ∃ l ≤ m, |y l - x (i+1)| ≤ D) :
    tollNearPeaks S W x j K v C D M := by
  obtain ⟨I,hI,hi⟩ := h
  let U := tollStarts S 0 W x j K v C
  let J := I.image (·+1)
  refine ⟨U \ J,?_,?_⟩
  · have hle : (J.card:ℝ) ≤ M := (Nat.cast_le.mpr card_image_le).trans hI
    have hsub : U ⊆ (U \ J) ∪ J :=
      fun a ha => mem_union.mpr (or_iff_not_imp_right.mpr fun hn => mem_sdiff.mpr ⟨ha,hn⟩)
    have hsum := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card hsub).trans (card_union_le _ _))
    rw [Nat.cast_add] at hsum
    change M+M < (U.card:ℝ) at hdens
    linarith only [hsum,hle,hdens]
  intro i hi'
  obtain ⟨hi',hn⟩ := mem_sdiff.mp hi'
  obtain ⟨b,hb,hib,hpin⟩ := tollStarts.mem hi'
  cases i with
  | zero =>
    have h₀ := hx.slide_segment_part hs (Nat.zero_le 0) (Nat.zero_le j)
      (fun n _ hn => hx.mem _ (hn.trans (Nat.zero_le _))) (fee W id v)
    rw [hx.left] at h₀
    simp only [pathCost,Finset.Ico_self,sum_empty] at h₀
    rw [pinToll,hx.left,add_sub_cancel_right] at hpin
    exact False.elim (hpin.not_ge (h₀.trans (by positivity)))
  | succ i =>
    refine ⟨Nat.succ_pos _,b,hb,hib,hpin,?_⟩
    exact hi i (fun h => hn (mem_image.mpr ⟨i,h,rfl⟩)) b hib hb.2.1
      ⟨i+1,b,rfl,rfl,hb⟩

end OracleCount.GridCone
