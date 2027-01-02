module
public import AllowedBins.Hot
public import AllowedBins.Dense
import Mathlib.Tactic

/-! A dense cell is no wider than the bins, so it meets at most two of them, and one of the two holds
half of its observations. Thus every tree with short bins has at least one hot bin per block. -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open CutTree
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {v a h : ℝ} {k : ℕ}

theorem mass_nonneg (X : Fin n → ℝ) (x y : ℝ) : 0 ≤ sampleMass X x y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)

theorem mass_mono (X : Fin n → ℝ) {x y x' y' : ℝ} (h1 : x' ≤ x) (h2 : x ≤ y) (h3 : y ≤ y') :
    sampleMass X x y ≤ sampleMass X x' y' := by
  rw [← sampleMass_split X (h1.trans h2) h3, ← sampleMass_split X h1 h2]
  linarith [mass_nonneg X x' x, mass_nonneg X y y']

/-- One of the bins that meet a dense cell holds at least k/2 observations. -/
theorem cell_bin (hB : FreePartition B) (hw : ∀ e ∈ B, v ≤ e.2-e.1) (hv : 0 < v) (ha : 0 ≤ a)
    (ha1 : a+v ≤ 1) (hk : (k:ℝ) ≤ n*sampleMass X a (a+v)) :
    ∃ e ∈ B, e.1 < a+v ∧ a < e.2 ∧ (k:ℝ)/2 ≤ n*sampleMass X e.1 e.2 := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  obtain ⟨e, he, h1, h2⟩ := hB.covers a ⟨ha, by linarith⟩
  rcases le_or_gt (a+v) e.2 with h3 | h3
  · have := mul_le_mul_of_nonneg_left (mass_mono X h1 (by linarith) h3) hn
    exact ⟨e, he, by linarith, h2, by linarith⟩
  obtain ⟨g, hg, h4, h5⟩ := hB.covers e.2 ⟨by linarith, by linarith⟩
  have h6 : g.1 = e.2 := by
    rcases hB.sep e he g hg with h | h | h
    · subst h; linarith
    · linarith
    · linarith
  have h7 := hw g hg
  have h8 := mass_mono X h1 h2.le (le_refl e.2)
  have h9 := mass_mono X h4 h3.le (show a+v ≤ g.2 by linarith)
  have h10 := sampleMass_split X h2.le h3.le
  rw [← h10] at hk
  have h11 := mul_le_mul_of_nonneg_left (add_le_add h8 h9) hn
  by_cases h12 : (k:ℝ)/2 ≤ n*sampleMass X e.1 e.2
  · exact ⟨e, he, by linarith, h2, h12⟩
  · refine ⟨g, hg, by linarith, by linarith, ?_⟩
    linarith

/-- A bin is hot if it holds at least k/2 observations. -/
def Hot (X : Fin n → ℝ) (k : ℕ) (e : ℝ × ℝ) : Prop := (k:ℝ)/2 ≤ n*sampleMass X e.1 e.2

theorem hot_count {K J : ℕ} (hB : FreePartition B)
    (hw : ∀ e ∈ B, v ≤ e.2-e.1 ∧ e.2-e.1 < 1/(2*K))
    (hK : 0 < K) (hv : 0 < v) (hJ : 2*(K*(J*v)) ≤ 1) (hX : Dense K J v k X) :
    K ≤ (B.filter (Hot X k)).card := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have key (i : Fin K) : ∃ e ∈ B.filter (Hot X k), e.1 < (i:ℝ)/K+1/(2*K) ∧ (i:ℝ)/K < e.2 := by
    obtain ⟨j, hj, h1⟩ := hX i i.2
    obtain ⟨h2, h3, h4⟩ := cell_place hK hv hJ i.2 hj
    have h5 : (1:ℝ)/(2*K) ≤ 1/K := by rw [div_le_div_iff₀ (by positivity) hK']; linarith
    have h6 : (0:ℝ) ≤ (i:ℝ)/K := by positivity
    obtain ⟨e, he, h7, h8, h9⟩ := cell_bin hB (fun e he => (hw e he).1) hv (h6.trans h2)
      (by linarith) h1
    exact ⟨e, Finset.mem_filter.2 ⟨he, h9⟩, by linarith, by linarith⟩
  choose F hF1 hF2 hF3 using key
  have hinj : Function.Injective F := by
    have h1 (i j : Fin K) (hij : i < j) : F i ≠ F j := fun h => by
      have h2 := (hw _ (Finset.mem_filter.1 (hF1 i)).1).2
      have h3 := hF2 i
      have h4 := hF3 j
      rw [← h] at h4
      have h5 : ((i:ℕ):ℝ)+1 ≤ ((j:ℕ):ℝ) := by exact_mod_cast hij
      have h6 := div_le_div_of_nonneg_right h5 hK'.le
      have h7 : (1:ℝ)/K = 1/(2*K)+1/(2*K) := by field_simp; norm_num
      rw [add_div] at h6
      linarith
    intro i j h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact h1 i j h' h
    · exact h1 j i h' h.symm
  simpa using Finset.card_le_card_of_injOn F (s := Finset.univ) (fun i _ => hF1 i) hinj.injOn

end OracleCount.AllowedBins
