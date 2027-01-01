import RoughRisk.Final

/-! One histogram rule has the limit C ∫ (f |slope|)^(2/3) for every bounded density with a finite
roughness of some order p > 2/3. The statements are in `RoughRisk/Interface.lean` and
`RoughRisk/Main.lean`, the final theorems in `RoughRisk/Final.lean`. -/

open OracleCount.RoughRisk

#check (slopeExists : SlopeExists)
#print axioms slopeExists
#check @slope_bound
#print axioms slope_bound
#check @rate_le
#print axioms rate_le
#check @slope_eq_deriv
#print axioms slope_eq_deriv

#check @bestBins
#print axioms bestBins
#check (roughRule : RoughRule)
#print axioms roughRule
#check @rough_rule
#print axioms rough_rule
#check @roughLimit_eq
#print axioms roughLimit_eq

/-! The conditions, and the two classical classes. -/

#check @RoughLE.graded
#print axioms RoughLE.graded
#check @Graded.noGather
#print axioms Graded.noGather
#check @roughLE_of_bv
#print axioms roughLE_of_bv
#check @roughLE_of_ac
#print axioms roughLE_of_ac

/-! A density outside of bounded variation. -/

#check @rough_example
#print axioms rough_example

/-- The rule has its limit for the example. -/
example : ∃ B : ∀ n : ℕ, (Fin n → ℝ) → OracleCount.Bins,
    HasLimit rungs B (roughLimit rungs) := by
  obtain ⟨B, _, _, h⟩ := rough_rule
  obtain ⟨V, hV⟩ := rungs_rough (p := 3/4) (by norm_num) (by norm_num)
  exact ⟨B, h _ _ _ _ rungs_dens (by norm_num) hV⟩
