module
public import GridCounts.StableTollShortProb

/-! # Local savings over a family of small total length

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The budget counts the reference edges in all selected segments together.
-/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def tollTotal (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) (D v e : ℝ) : Prop :=
  ∀ {ι : Type} (I : Finset ι) (f g : ι → ℕ), tollFamily I f g j →
    (∑ i ∈ I, (↑(g i - f i):ℝ)) ≤ D → ∑ i ∈ I, tollLocal S W x (f i) (g i) v ≤ e*|v|

end OracleCount.GridCone
