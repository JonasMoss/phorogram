module
public import GridCounts.StableVisitSpan
public import GridCounts.StableVisitTube
public import GridCounts.StableVisitCopyChord
public import GridCounts.StableVisitRecordCost
import Mathlib.Tactic

/-! # Local optimality in the reference strip

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Every knot of a rival segment belongs to its chord strip. Conversely
every site in that strip is close enough to a rival edge to inherit
the same affine correction. Optimality transfers on the entire strip.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {W V : ℝ → ℝ} {D u v l L e f : ℝ}
    {x y : ℕ → ℝ} {a b j m : ℕ}

/-- All sites of the sample in the closed strip about a given chord. -/
def visitChordSites (S : Set ℝ) (W : ℝ → ℝ) (D l L : ℝ) : Set ℝ :=
  {z ∈ S | l ≤ z ∧ z ≤ L ∧ |W z - splitChord W z l L| ≤ D^2}

theorem BestPath.visit_chord_section (ox : BestPath S (fee V id v) x j)
    (ha : a < b) (hb : b ≤ j) (hD : x b - x a ≤ D) (hv : (↑(b-a):ℝ)*|v| ≤ D^3)
    (he : ∀ i, a ≤ i → i ≤ b → W (x i) = V (x i) + (e+f*x i))
    (hc : ∀ i, a ≤ i → i < b → ∀ z ∈ S, x i < z → z < x (i+1) →
      |W z - splitChord W z (x i) (x (i+1))| ≤ 2*D^2 → W z = V z + (e+f*z)) :
    BestPath (visitChordSites S W D (x a) (x b)) (fee W id v) (fun i => x (a+i)) (b-a) := by
  have hx := ox.route rfl rfl
  have ht := ox.visit_direct ha hb
  have hg := visit_copy_chord (ox.mono ha hb) (he a le_rfl ha.le) (he b ha.le le_rfl)
  have hk (i : ℕ) (hi : a ≤ i) (hi' : i ≤ b) :
      |W (x i) - splitChord W (x i) (x a) (x b)| ≤ D^2 := by
    rw [hg,he i hi hi',add_sub_add_right_eq_sub]
    exact hx.tube_knot_sharp ha hb hi hi' hD hv ht
  refine ox.visit_record_section (c:= -e) (d:= -f) ha.le hb (fun _ h => h.1) ?_ ?_
  · intro i hi hi'
    exact ⟨ox.mem i (hi'.trans hb),hx.mono.monotoneOn (ha.le.trans hb) (hi'.trans hb) hi,
      hx.mono.monotoneOn (hi'.trans hb) hb hi',hk i hi hi'⟩
  rintro z ⟨hz,hl,hr,hs⟩
  rw [neg_mul,← neg_add,sub_neg_eq_add]
  have hn : ∃ n : ℕ, a < n ∧ z ≤ x n := ⟨b,ha,hr⟩
  have hm := Nat.find_min' hn (show a < b ∧ z ≤ x b from ⟨ha,hr⟩)
  obtain ⟨hl',hr'⟩ := Nat.find_spec hn
  generalize hi : Nat.find hn = n at hm hl' hr'
  cases n with
  | zero => omega
  | succ i =>
    have hil : a ≤ i := by omega
    have hz' : x i ≤ z := by
      rcases hil.eq_or_lt with h|h
      · exact h ▸ hl
      exact le_of_not_ge fun hu => Nat.find_min hn (show i < Nat.find hn by omega) ⟨h,hu⟩
    rcases hz'.eq_or_lt with rfl|h₁
    · exact he _ hil (by omega)
    rcases hr'.eq_or_lt with rfl|h₂
    · exact he _ (by omega) hm
    apply hc i hil hm z hz h₁ h₂
    have hh := hx.tube_chord_sharp ha hb hil hm hD hv ht h₁.le h₂.le
    have hh' : |splitChord W z (x i) (x (i+1)) - splitChord W z (x a) (x b)| ≤ D^2 := by
      rw [hg,visit_copy_chord (h₁.trans h₂) (he i hil (by omega)) (he _ (by omega) hm),
        add_sub_add_right_eq_sub]
      exact hh
    rw [abs_sub_comm] at hh'
    exact (abs_sub_le _ (splitChord W z (x a) (x b)) _).trans
      ((add_le_add hs hh').trans_eq (two_mul _).symm)

end OracleCount.GridCone
