module
public import GridCounts.StableTollCross
import Mathlib.Tactic

/-! # Select starts with a bound on every forward slope

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Apply the one-sided estimate once to retain a fixed share of the starts.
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
variable {F : ℝ → ℝ → ℝ} {k : ℕ}
variable {ρ M : ℝ}

/-- Every advance up to the selected horizon has a linear upper bound
on its savings. At the horizon itself a forced return costs more than
the required lower bound. -/
structure tollRun (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K i b : ℕ)
    (v C D ρ : ℝ) : Prop where
  start : 0 < i
  peak : tollPeak (tollGain S 0 x (fee W id v)) j (C/8) i b
  next : i < b
  cost : C/16*↑(b-i) + C*K/2 < pinToll S 0 (x i) (x b) (fee W id v)
  nearby : ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, Route S 0 (x b) y m → BestPath S (fee W id v) y m →
    ∃ k ≤ m, |y k - x i| ≤ D
  slope : ∀ a, i ≤ a → a ≤ b → tollGain S 0 x (fee W id v) a -
    tollGain S 0 x (fee W id v) i ≤ C/(32*ρ)*↑(a-i)

def tollRuns (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K : ℕ) (v C D ρ M : ℝ) :=
  ∃ I : Finset ℕ, M < (I.card:ℝ) ∧ ∀ i ∈ I, ∃ b, tollRun S W x j K i b v C D ρ

theorem tollNearPeaks.runs (h : tollNearPeaks S W x j K v C D (M+M))
    (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C) (hρ : 0 < ρ)
    (hg : 32*ρ*tollGain S 0 x (fee W id v) j ≤ C*M) :
    tollRuns S W x j K v C D ρ M := by
  let G := tollGain S 0 x (fee W id v)
  let J := tollSurges G j (C/(32*ρ))
  have h₀ : 0 ≤ G 0 := by
    have hh := (hx.tollPrefix_min hs (P:=∅) (by simp [viaSites]) (Nat.zero_le _) (fee W id v)).2
    rw [tollPrefix_empty] at hh
    exact sub_nonneg.mpr hh
  have hm (i k : ℕ) (hi : i ≤ k) (hk : k ≤ j) : G i ≤ G k := hx.toll_gain_mono hs hi hk _
  have hle : (J.card:ℝ) ≤ M := by
    have h' := (tollSurges.bound hm (show 0 ≤ C/(32*ρ) by positivity)).trans
      (sub_le_self _ h₀)
    rw [div_mul_eq_mul_div,(div_le_iff₀ (by positivity : 0 < 32*ρ)),mul_comm (G j)] at h'
    exact le_of_mul_le_mul_left (h'.trans hg) hC
  obtain ⟨I,hI,hi⟩ := h
  refine ⟨I \ J,?_,?_⟩
  · have hsub : I ⊆ (I \ J) ∪ J :=
      fun a ha => mem_union.mpr (or_iff_not_imp_right.mpr fun hn => mem_sdiff.mpr ⟨ha,hn⟩)
    have hsum := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card hsub).trans (card_union_le _ _))
    rw [Nat.cast_add] at hsum
    linarith only [hsum,hle,hI]
  intro i hi'
  obtain ⟨hi',hn⟩ := mem_sdiff.mp hi'
  obtain ⟨hpos,b,hb,hib,hpin,hvisit⟩ := hi i hi'
  refine ⟨b,hpos,hb,hib,hpin,hvisit,?_⟩
  intro a hia ha
  exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨mem_range.mpr (hib.trans_le hb.2.1),a,
    ha.trans hb.2.1,hia,h⟩)

end OracleCount.GridCone
