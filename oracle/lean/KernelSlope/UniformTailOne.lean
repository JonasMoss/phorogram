module
public import Count.Mixture
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic

/-! # A Chernoff bound for the empirical mean of a bounded score

For oracle/notes/ratio-one-general.md, §1. Both the envelope and the
second moment can grow like the inverse cube of the bandwidth. Using
the second moment in the quadratic term keeps this same scale.
-/

open MeasureTheory ProbabilityTheory Real Set
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope

variable {P : Measure ℝ} [IsProbabilityMeasure P] {V : ℝ} {Y : ℝ → ℝ}

theorem uniform_moment (hY : Continuous Y) (hb : ∀ t, |Y t| ≤ V)
    (hv : (∫ t, Y t ^ 2 ∂P) ≤ V) {θ : ℝ} (hθ : 0 ≤ θ) (hl : θ*V ≤ 1) :
    Integrable (fun t => exp (θ*Y t)) P ∧
      (∫ t, exp (θ*Y t) ∂P) ≤ exp (θ*(∫ t, Y t ∂P) + θ^2*V) := by
  have hu (t) : |θ*Y t| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hθ]
    exact (mul_le_mul_of_nonneg_left (hb t) hθ).trans hl
  have hi : Integrable (fun t => exp (θ*Y t)) P := by
    refine Integrable.of_bound (by fun_prop) (exp 1) (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr ((le_abs_self _).trans (hu t))
  have h2 : MemLp Y 2 P := MemLp.of_bound hY.measurable.aestronglyMeasurable V (.of_forall hb)
  have i1 := (h2.integrable one_le_two).const_mul θ
  have i2 := h2.integrable_sq.const_mul (θ^2)
  have hlin : Integrable (fun t => 1 + θ*Y t) P := (integrable_const _).add i1
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ t, (1 + θ*Y t + θ^2*Y t^2) ∂P := by
      refine integral_mono hi (hlin.add i2) (fun t => ?_)
      dsimp
      linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hu t))).2]
    _ = 1 + θ*(∫ t, Y t ∂P) + θ^2*(∫ t, Y t^2 ∂P) := by
      rw [integral_add hlin i2, integral_add (integrable_const _) i1,
        integral_const_mul, integral_const_mul]
      simp
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg θ),
      Real.add_one_le_exp (θ*(∫ t, Y t ∂P) + θ^2*V)]

theorem uniform_tail_one {n : ℕ} (hn : 0 < n) (hV : 1 ≤ V)
    (hY : Continuous Y) (hb : ∀ t, |Y t| ≤ V) (hv : (∫ t, Y t^2 ∂P) ≤ V)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (ε : ℝ) :
    (iidLaw P n).real {X | ε < (∑ i, Y (X i))/(n:ℝ) - ∫ t, Y t ∂P} ≤
      exp (-(u*(ε-u))*n/V) := by
  have hp : 0 < V := zero_lt_one.trans_le hV
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let θ := u/V
  have ht : 0 ≤ θ := (div_pos hu hp).le
  obtain ⟨hi,hbound⟩ := uniform_moment hY hb hv ht
    ((div_mul_cancel₀ u hp.ne').le.trans hu')
  let S := fun X : Fin n → ℝ => ∑ i, Y (X i)
  have he : (fun X => exp (θ*S X)) = fun X => ∏ i, exp (θ*Y (X i)) := by
    funext X
    unfold S
    rw [Finset.mul_sum,Real.exp_sum]
  have hi' : Integrable (fun X => exp (θ*S X)) (iidLaw P n) := by
    rw [he,iidLaw]
    exact Integrable.fintype_prod (f := fun _ t => exp (θ*Y t)) fun _ => hi
  let μ := ∫ t, Y t ∂P
  have hm : mgf S (iidLaw P n) θ ≤ exp ((n:ℝ)*(θ*μ + θ^2*V)) := by
    rw [mgf,he,iidLaw,integral_fintype_prod_eq_pow (fun t => exp (θ*Y t)),
      Fintype.card_fin,Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) hbound _
  have hs : {X : Fin n → ℝ | ε < S X / n - μ} ⊆ {X | (ε+μ)*n ≤ S X} :=
    fun _ hx => ((lt_div_iff₀ hn').mp (lt_sub_iff_add_lt.mp hx)).le
  refine (measureReal_mono hs).trans ((measure_ge_le_exp_mul_mgf _ ht hi').trans ?_)
  refine (mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  unfold θ
  field_simp
  ring

end OracleCount.KernelSlope
