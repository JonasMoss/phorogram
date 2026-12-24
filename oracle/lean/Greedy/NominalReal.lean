import Greedy.NominalWitness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Real-valued version of the integer midpoint witness, in units of length T. -/
namespace GreedyNominal

open GreedyStarts

theorem nearMidpoint_scaled {D G m x i : ℕ} {T : ℝ} (hT : 0 < T) (hg : 0 < G)
    (hd : 2 ≤ D) (hm : 0 < m) (hc : nearMidpoint D G m x i) :
    |(x:ℝ)*T/G - ((i:ℝ) + 1/2) * (T/m)| < (T/m)/D := by
  have hg' : (0:ℝ) < G := by exact_mod_cast hg
  have hd' : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ha : (D:ℝ)*(2*m*x) < D*((2*(i:ℝ)+1)*G) + 2*G := by exact_mod_cast hc.1
  have hb : (D:ℝ)*((2*(i:ℝ)+1)*G) < D*(2*m*x) + 2*G := by exact_mod_cast hc.2
  rw [abs_lt]
  constructor
  · field_simp
    linarith only [hb,mul_lt_mul_of_pos_right hb hT]
  · field_simp
    linarith only [ha,mul_lt_mul_of_pos_right ha hT]

theorem witness_scaled {D G B x : ℕ} {js : List ℕ} {T : ℝ}
    (hT : 0 < T) (hg : 0 < G) (hd : 2 ≤ D)
    (hjs : ∀ j ∈ js, 0 < j ∧ j ≤ B) (hx : x < G)
    (hsite : x ∉ farSites D G (js.map (bandCount B))) :
    ∃ j ∈ js, ∃ i < bandCount B j,
      |(x:ℝ)*T/G - ((i:ℝ)+1/2) * (T/bandCount B j)| < (T/bandCount B j)/D := by
  obtain ⟨j,hj,i,hi,h⟩ := witness_of_site hg hd hjs hx hsite
  exact ⟨j,hj,i,hi, nearMidpoint_scaled hT hg hd (Nat.lt_of_le_of_lt (Nat.zero_le _) hi) h⟩

#print axioms GreedyNominal.witness_scaled

end GreedyNominal
