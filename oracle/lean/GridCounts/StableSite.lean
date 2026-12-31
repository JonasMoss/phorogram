module
public import GridCounts.JumpTie
public import GridCounts.JumpNear
public import GridCounts.TieSplit
import Mathlib.Tactic

/-! # The split test around a zero-price optimum

For oracle/notes/ratio-one-general.md §8, zero-price stability.
Compare the sites just outside the profitable split interval of
an edge to those required by every optimum. The definitions allow
more than one optimal route.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Linear interpolation of the two endpoint heights. -/
def splitChord (W : ℝ → ℝ) (p a b : ℝ) :=
  W a + (p-a)/(b-a)*(W b - W a)

def splitRadius (p a b : ℝ) := (p-a)*(b-p)/2

/-- The site lies strictly inside the edge, and its distance to the
chord is in a relative band just outside the profitable split range. -/
def splitBand (W : ℝ → ℝ) (p D η a b : ℝ) : Prop :=
  a < p ∧ p < b ∧ splitRadius p a b ≤ D ∧
    splitRadius p a b ≤ |W p - splitChord W p a b| ∧
    |W p - splitChord W p a b| ≤ (1+η)*splitRadius p a b

def splitShell (S : Set ℝ) (l r p D η : ℝ) (W : ℝ → ℝ) : Prop :=
  p ∈ S ∩ Ioo l r ∧ ∀ ⦃x j⦄, Route S l r x j → BestPath S (fee W id 0) x j →
    ∃ i < j, splitBand W p D η (x i) (x (i+1))

def splitUsed (S : Set ℝ) (l r p : ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ ⦃x j⦄, Route S l r x j → BestPath S (fee W id 0) x j → UsesSite x j p

variable {S : Set ℝ} {l r p D η c : ℝ} {W W' : ℝ → ℝ}

theorem Route.best_height_shift {x : ℕ → ℝ} {j : ℕ} (hx : Route S l r x j)
    (he : ∀ a ∈ S ∩ Icc l r, W' a = W a + c) :
    BestPath S (fee W id 0) x j → BestPath S (fee W' id 0) x j := by
  have hh (a) (ha : a ∈ S ∩ Icc l r) (b) (hb : b ∈ S ∩ Icc l r) (_ : a < b) :
      fee W' id 0 a b = fee W id 0 a b := by
    simp only [fee,energy,he _ ha,he _ hb,add_sub_add_right_eq_sub]
  intro hb
  refine ⟨hx.mem,hx.inc,?_⟩
  intro y m h₀ h₁ hm hi
  have hy : Route S l r y m := ⟨h₀.trans hx.left,h₁.trans hx.right,hm,hi⟩
  rw [hx.cost_eq hh,hy.cost_eq hh]
  exact hb.best _ _ h₀ h₁ hm hi

private theorem shell_shift (he : ∀ a ∈ S ∩ Icc l r, W' a = W a + c) :
    splitShell S l r p D η W → splitShell S l r p D η W' := by
  intro hs
  refine ⟨hs.1,?_⟩
  intro x j hx hb
  have hi : ∀ a ∈ S ∩ Icc l r, W a = W' a + (-c) := by
    intro a ha
    rw [he _ ha]; ring
  obtain ⟨i,hij,h⟩ := hs.2 hx (Route.best_height_shift hx hi hb)
  have hp : p ∈ S ∩ Icc l r := ⟨hs.1.1,Ioo_subset_Icc_self hs.1.2⟩
  have hh : W' p - splitChord W' p (x i) (x (i+1)) =
      W p - splitChord W p (x i) (x (i+1)) := by
    rw [splitChord,splitChord,he p hp,he _ (hx.site hij.le),he _ (hx.site hij)]
    ring
  refine ⟨i,hij,?_⟩
  simpa only [splitBand,hh] using h

theorem splitShell_congr (he : ∀ a ∈ S ∩ Icc l r, W' a = W a + c) :
    splitShell S l r p D η W ↔ splitShell S l r p D η W' := by
  refine ⟨shell_shift he,shell_shift (c := -c) ?_⟩
  intro a ha
  rw [he _ ha]; ring

theorem splitUsed_congr (he : ∀ a ∈ S ∩ Icc l r, W' a = W a + c) :
    splitUsed S l r p W ↔ splitUsed S l r p W' := by
  have hi : ∀ a ∈ S ∩ Icc l r, W a = W' a + (-c) := by
    intro a ha
    rw [he _ ha]; ring
  constructor
  · intro h x j hx hb
    exact h hx (Route.best_height_shift hx hi hb)
  · intro h x j hx hb
    exact h hx (Route.best_height_shift hx he hb)

end OracleCount.GridCone
