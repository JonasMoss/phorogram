module
public import GridCounts.StableVisitFlipMoment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/-! # A bounded-difference estimate on the cube of exchange masks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Average one bit at a time and bound each conditional exponential
moment by the hyperbolic cosine inequality. Two independent masks
cancel the common center.
-/

open Real Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem visit_cube_bit (x y a s w : ℝ) (h : |x-y| ≤ w) :
    exp (s*(x-a)) + exp (s*(y-a)) ≤
      2 * exp (s^2/8*w^2) * exp (s*((x+y)/2-a)) := by
  have hb : (s*((x-y)/2))^2/2 ≤ s^2/8*w^2 := by
    have hh : (x-y)^2 ≤ w^2 := sq_le_sq.mpr (h.trans (le_abs_self _))
    convert mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ s^2/8 by positivity) using 1
    ring
  have hc := (cosh_le_exp_half_sq (s*((x-y)/2))).trans (exp_le_exp.mpr hb)
  rw [cosh_eq] at hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show
    exp (s*((x-y)/2)) + exp (-(s*((x-y)/2))) ≤ 2 * exp (s^2/8*w^2) by linarith only [hc])
      (exp_pos _).le)
  rw [add_mul,← exp_add,← exp_add]
  exact le_of_eq (by congr 2 <;> ring)

private theorem visit_cube_center : ∀ {ι : Type*} [Fintype ι] (D : (ι → Bool) → ℝ)
    (w : ι → ℝ), (∀ (i : ι) (f g : ι → Bool), (∀ j, j ≠ i → f j = g j) →
      |D f - D g| ≤ w i) →
    ∃ a : ℝ, ∀ s : ℝ, (∑ f, exp (s*(D f-a))) ≤
      (2:ℝ)^Fintype.card ι * exp (s^2/8 * ∑ i, (w i)^2) := by
  apply Fintype.induction_empty_option
  · intro α β _ e ih D w hd
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    let E : (α → Bool) ≃ (β → Bool) := e.arrowCongr (Equiv.refl Bool)
    have he (i : α) (f g : α → Bool) (h : ∀ j, j ≠ i → f j = g j) :
        |D (E f) - D (E g)| ≤ w (e i) := by
      apply hd
      intro j hj
      exact h (e.symm j) (fun h' => hj (by rw [← h',e.apply_symm_apply]))
    obtain ⟨a,ha⟩ := ih (fun f => D (E f)) (fun i => w (e i)) he
    refine ⟨a,fun s => ?_⟩
    rw [← E.sum_comp (fun f => exp (s*(D f-a))),← Fintype.card_congr e,
      ← e.sum_comp (fun i => (w i)^2)]
    exact ha s
  · intro D w _
    refine ⟨D default,fun s => ?_⟩
    simp
    have h (f g) : D f = D g := congrArg D (Subsingleton.elim _ _)
    rw [h _ (fun _ => false),sub_self,mul_zero]
  · intro ι _ ih D w hd
    let E := (Equiv.piOptionEquivProd (β:=fun _ : Option ι => Bool)).symm
    let A := fun f : ι → Bool => (D (E (true,f)) + D (E (false,f)))/2
    have ha (i : ι) (f g : ι → Bool) (h : ∀ j, j ≠ i → f j = g j) :
        |A f - A g| ≤ w (some i) := by
      have h' (b : Bool) : |D (E (b,f)) - D (E (b,g))| ≤ w (some i) := by
        apply hd
        rintro (_|j) hj
        · rfl
        exact h j fun he => hj (congrArg some he)
      unfold A
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp (h' true),abs_le.mp (h' false)]
    obtain ⟨a,he⟩ := ih A (fun i => w (some i)) ha
    refine ⟨a,fun s => ?_⟩
    let : DecidableEq (Option ι) := fun _ _ => Classical.propDecidable _
    rw [← E.sum_comp (fun f => exp (s*(D f-a)))]
    rw [Fintype.sum_prod_type,sum_comm]
    have hb (f : ι → Bool) :
        ∑ b : Bool, exp (s*(D (E (b,f))-a)) ≤
          2 * exp (s^2/8*(w none)^2) * exp (s*(A f-a)) := by
      rw [Fintype.sum_bool]
      refine visit_cube_bit _ _ _ _ _ (hd none _ _ ?_)
      rintro (_|j) hj
      · exact (hj rfl).elim
      rfl
    refine (sum_le_sum fun f _ => hb f).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (he s) (by positivity)).trans_eq ?_
    rw [Fintype.card_option,pow_succ,Fintype.sum_option,mul_add,exp_add]
    ring

theorem visit_cube_moment {ι : Type*} [Fintype ι] (D : (ι → Bool) → ℝ) (w : ι → ℝ)
    (s : ℝ) (hd : ∀ (i : ι) (f g : ι → Bool), (∀ j, j ≠ i → f j = g j) →
      |D f - D g| ≤ w i) :
    (∑ f, ∑ g, exp (s*(D f-D g))) ≤
      (2:ℝ)^Fintype.card ι * 2^Fintype.card ι * exp (s^2/4 * ∑ i, (w i)^2) := by
  obtain ⟨a,ha⟩ := visit_cube_center D w hd
  have he (f g : ι → Bool) :
      exp (s*(D f-D g)) = exp (s*(D f-a)) * exp ((-s)*(D g-a)) := by
    rw [← exp_add]
    congr 1
    ring
  simp_rw [he,← mul_sum,← sum_mul]
  refine (mul_le_mul (ha s) (ha (-s)) (sum_nonneg fun _ _ => (exp_pos _).le)
    (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← exp_add]
  congr 2
  ring

end OracleCount.GridCone
