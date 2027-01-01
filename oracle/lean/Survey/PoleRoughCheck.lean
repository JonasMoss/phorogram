import Survey.PoleRough

/-! # Check of `Survey/PoleRough.lean` -/

noncomputable section
namespace Survey

example : ¬ FiniteRoughness (2/3) fun x => pole (1/4) x ^ 2 := pole_infinite le_rfl (by norm_num)
example : ¬ FiniteRoughness (2/3) fun x => pole (2/5) x ^ 2 := pole_infinite (by norm_num) (by norm_num)
example : FiniteRoughness (2/3) fun x => pole (1/5) x ^ 2 := (pole_finite_iff (by norm_num) (by norm_num)).mpr (by norm_num)

#print axioms pole_infinite
#print axioms pole_finite_iff
end Survey
