module

public import GridCounts.Seq
public import GridCounts.StepSum

/-! The levels of the triples of a chain add up to at most twice the number
of visited cells, summed over the scales. -/

open Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {B : Bins} {G m : ℕ} {g : ℕ → ℕ}

/-- Cells of D grid cells that contain a knot. -/
def visited (g : ℕ → ℕ) (m D : ℕ) : ℕ := ((Finset.range (m+1)).image fun i => g i/D).card

theorem visited_le (g : ℕ → ℕ) (m D : ℕ) : visited g m D ≤ m+1 :=
  Finset.card_image_le.trans (Finset.card_range _).le

theorem GridSeq.moves_le (s : GridSeq B G m g) (D : ℕ) :
    ((Finset.range (m-1)).filter fun j => g j/D ≠ g (j+2)/D).card ≤ 2*visited g m D := by
  let S := (Finset.range (m-1)).filter fun j => g j/D ≠ g (j+2)/D
  have hS {j} (hj : j ∈ S) : j+2 ≤ m ∧ g j/D ≠ g (j+2)/D := by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hj
    exact ⟨by have := Finset.mem_range.mp h1; omega,h2⟩
  have key (j j' : ℕ) (hj : j ∈ S) (hj' : j' ∈ S) (h2 : j+2 ≤ j') (he : g (j+2)/D = g (j'+2)/D) : False := by
    have h3 := Nat.div_le_div_right (c := D) (s.le_of_le h2 (by have := (hS hj').1; omega : j' ≤ m))
    have h4 := Nat.div_le_div_right (c := D) (s.le_of_le (by omega : j' ≤ j'+2) (hS hj').1)
    exact (hS hj').2 (by omega)
  have h : S.card ≤ 2*((Finset.range (m+1)).image fun i => g i/D).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun j => g (j+2)/D) ?_ 2 ?_
    · intro j hj
      exact Finset.mem_image.mpr ⟨j+2,Finset.mem_range.mpr (by have := (hS hj).1; omega),rfl⟩
    · intro b _
      let F := S.filter fun j => g (j+2)/D = b
      by_cases hF : F.Nonempty
      · obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image F id hF
        obtain ⟨haS,hab⟩ := Finset.mem_filter.mp ha
        have hsub : F ⊆ {a,a+1} := by
          intro j hj
          obtain ⟨hjS,hjb⟩ := Finset.mem_filter.mp hj
          have h1 : a ≤ j := hmin j hj
          have h2 : ¬ a+2 ≤ j := fun h2 => key a j haS hjS h2 (hab.trans hjb.symm)
          simp only [Finset.mem_insert,Finset.mem_singleton]
          omega
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · have : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
        change F.card ≤ 2
        rw [this]; simp
  exact h

theorem GridSeq.level_sum (s : GridSeq B G m g) (Q K : ℕ) :
    ∑ j ∈ Finset.range (m-1), lvl Q K (g j) (g (j+2)) ≤
      ∑ k ∈ Finset.range K, 2*visited g m (Q*2^k) := by
  unfold lvl
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.card_filter]
  exact s.moves_le _

end OracleCount
