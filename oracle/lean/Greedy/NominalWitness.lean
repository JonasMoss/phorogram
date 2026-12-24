import Greedy.NominalStarts

/-!
An explicit cell index witnessing coverage of a comparison site.
-/
namespace GreedyNominal

open GreedyStarts

/-- Integer version of
|x/G - (2*i+1)/(2*m)| < 1/(D*m), using strict inequalities in both directions. -/
def nearMidpoint (D G m x i : Nat) : Prop :=
  D*(2*m*x) < D*((2*i+1)*G) + 2*G ∧ D*((2*i+1)*G) < D*(2*m*x) + 2*G

theorem midpoint_of_not_far {D G m x : Nat} (hg : 0 < G)
    (hd : 2 ≤ D) (hm : 0 < m) (hx : x < G) (hf : ¬ far D G m x) :
    ∃ i < m, nearMidpoint D G m x i := by
  let i := (2*m*x)/(2*G)
  let y := (2*m*x)%(2*G)
  have h2g : 0 < 2*G := by omega
  have hi : i < m := by
    apply (Nat.div_lt_iff_lt_mul h2g).mpr
    have := Nat.mul_lt_mul_of_pos_left hx (show 0 < 2*m by omega)
    rw [show m*(2*G) = 2*m*G by ac_rfl]
    exact this
  refine ⟨i,hi,?_⟩
  have he : 2*m*x = y + 2*G*i := (Nat.mod_add_div (2*m*x) (2*G)).symm
  have hy : y < 2*G := Nat.mod_lt _ h2g
  have hr : residue G m x = (y+G)%(2*G) := (Nat.mod_add_mod _ _ _).symm
  have he' : (2*i+1)*G = G+2*G*i := by grind
  have hdg := Nat.mul_le_mul_right G hd
  have hd2 : D*(2*G) = 2*(D*G) := by ac_rfl
  unfold nearMidpoint
  rw [he, he', Nat.mul_add, Nat.mul_add]
  unfold far at hf
  rw [hr] at hf
  by_cases h : y < G
  · rw [Nat.mod_eq_of_lt (by omega : y+G < 2*G), Nat.mul_add] at hf
    have := Nat.mul_le_mul_left D (Nat.le_of_lt h)
    omega
  · have hred : (y+G)%(2*G) = y-G := by
      rw [show y+G = y-G+2*G by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : y-G < 2*G)]
    rw [hred] at hf
    have ht : D*y = D*(y-G) + D*G := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have := Nat.mul_le_mul_left D (show y-G ≤ G by omega)
    omega

theorem witness_of_site {D G B x : Nat} {js : List Nat}
    (hg : 0 < G) (hd : 2 ≤ D) (hjs : ∀ j ∈ js, 0 < j ∧ j ≤ B) (hx : x < G)
    (hsite : x ∉ farSites D G (js.map (bandCount B))) :
    ∃ j ∈ js, ∃ i < bandCount B j, nearMidpoint D G (bandCount B j) x i := by
  apply Classical.byContradiction
  intro hf
  apply hsite
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hx,List.all_eq_true.mpr ?_⟩
  intro m hm
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
  apply decide_eq_true
  apply Classical.byContradiction
  intro hn
  have h := bandCount_spec (hjs j hj).1 (hjs j hj).2
  exact hf ⟨j,hj,midpoint_of_not_far hg hd (by omega) hx hn⟩

#print axioms GreedyNominal.witness_of_site

end GreedyNominal
