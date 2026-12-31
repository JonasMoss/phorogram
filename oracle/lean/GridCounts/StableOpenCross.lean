module
public import GridCounts.StableCrossHits
public import GridCounts.StableCrossClose
public import GridCounts.StableGeometry
import Mathlib.Tactic

/-! # Crossings without an endpoint spacing cutoff

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Count y bins with at least one crossing of the reference polygon.
The four endpoints are distinct. Equality of the two heights at
either end of an overlap counts as a crossing.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def openCross (W : ℝ → ℝ) (a b u v : ℝ) : Prop :=
  (a < u ∧ u < b ∧ b < v ∧
    0 ≤ (W u - splitChord W u a b)*(W b - splitChord W b u v)) ∨
  (u < a ∧ a < v ∧ v < b ∧
    0 ≤ (W a - splitChord W a u v)*(W v - splitChord W v a b)) ∨
  (a < u ∧ u < v ∧ v < b ∧
    (W u - splitChord W u a b)*(W v - splitChord W v a b) ≤ 0) ∨
  (u < a ∧ a < b ∧ b < v ∧
    (W a - splitChord W a u v)*(W b - splitChord W b u v) ≤ 0)

def crossingBins (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun n => ∃ i < j, openCross W (x i) (x (i+1)) (y n) (y (n+1))

def crossSites (W : ℝ → ℝ) (h D : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  lowSites W h x j y m ∪ lowSites W h y m x j ∪
    (longBins x j D).image x ∪ (longBins x j D).image (fun i => x (i+1))

variable {S : Set ℝ} {l r h s D : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {j m i n : ℕ}

private theorem radius_le_sq {a b p : ℝ} (hl : a < p) (hr : p < b) (hw : b-a ≤ D) :
    splitRadius p a b ≤ D^2 := by
  unfold splitRadius
  nlinarith only [sq_nonneg D, mul_le_mul (show p-a ≤ D by linarith)
    (show b-p ≤ D by linarith) (sub_pos.mpr hr).le (by linarith : 0 ≤ D)]

theorem openCross.charge {a b u v : ℝ} (hc : openCross W a b u v)
    (hf : (S ∩ Icc l r).Finite) (hl : l ∈ S)
    (ha : a ∈ S ∩ Icc l r) (hb : b ∈ S ∩ Icc l r)
    (hu : u ∈ S ∩ Icc l r) (hv : v ∈ S ∩ Icc l r)
    (hh : 0 < h) (hD : 0 < D) (hs : 0 < s) (hsD : s*D^3 ≤ h^2)
    (hx : a ∈ Set.Icc u v ∨ b ∈ Set.Icc u v → b-a ≤ D) (hy : v-u ≤ D)
    (h₁ : ∀ z, z = a ∨ z = b → u < z → z < v → h ≤ |W z - splitChord W z u v|)
    (h₂ : ∀ z, z = u ∨ z = v → a < z → z < b → h ≤ |W z - splitChord W z a b|) :
    crossesEdge W s (D^2) a b u v ∨ h^2/D ≤
      edgeExcess S l (fee W id 0) a b + edgeExcess S l (fee W id 0) u v := by
  rcases hc with ⟨h₃,h₄,h₅,ht⟩|⟨h₃,h₄,h₅,ht⟩|⟨h₃,h₄,h₅,ht⟩|⟨h₃,h₄,h₅,ht⟩
  · have hw := hx (Or.inr ⟨h₄.le,h₅.le⟩)
    by_cases hm : u-a ≤ s ∨ b-u ≤ s ∨ v-b ≤ s
    · exact Or.inr (interleave_close hf hl ha hu hb hv h₃ h₄ h₅ hh hD hs hsD hw hy hm
        (h₂ _ (Or.inl rfl) h₃ h₄) (h₁ _ (Or.inr rfl) h₄ h₅) ht)
    push Not at hm
    exact Or.inl (Or.inl ⟨⟨hm.1.le,hm.2.1.le,hm.2.2.le,ht⟩,radius_le_sq h₃ h₄ hw⟩)
  · have hw := hx (Or.inl ⟨h₃.le,h₄.le⟩)
    by_cases hm : a-u ≤ s ∨ v-a ≤ s ∨ b-v ≤ s
    · right
      rw [add_comm]
      exact interleave_close hf hl hu ha hv hb h₃ h₄ h₅ hh hD hs hsD hy hw hm
        (h₁ _ (Or.inl rfl) h₃ h₄) (h₂ _ (Or.inr rfl) h₄ h₅) ht
    push Not at hm
    exact Or.inl (Or.inr (Or.inl ⟨⟨hm.1.le,hm.2.1.le,hm.2.2.le,ht⟩,radius_le_sq h₄ h₅ hw⟩))
  · exact Or.inr (nested_close hf hl ha hu hv hb h₃ h₄ h₅ hh hD hy
      (h₂ _ (Or.inl rfl) h₃ (h₄.trans h₅)) (h₂ _ (Or.inr rfl) (h₃.trans h₄) h₅) ht)
  · right
    rw [add_comm]
    exact nested_close hf hl hu ha hb hv h₃ h₄ h₅ hh hD (by linarith)
      (h₁ _ (Or.inl rfl) h₃ (h₄.trans h₅)) (h₁ _ (Or.inr rfl) (h₃.trans h₄) h₅) ht

end OracleCount.GridCone
