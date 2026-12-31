import Greedy.BlockPilot

/-!
# The least squares line of an estimate on each block

On each of M equal blocks take the line that is closest to the estimate g. These M lines are as close to the density as
g is, up to a constant and the error of linear interpolation (`fit_lineErr`).
-/

open MeasureTheory Set OracleCount GreedyBlock
open OracleCount.GeneralPilot (sqDist nodal)
noncomputable section
namespace GreedyRule

/-- Slope of the least squares line of g on block i of M. -/
def fitSlope (g : ℝ → ℝ) (M i : ℕ) : ℝ :=
  12*(M:ℝ)^3 * ∫ x in lo M i..lo M (i+1), (x - (lo M i + lo M (i+1))/2) * g x

/-- Value at 0 of the least squares line of g on block i of M. -/
def fitBase (g : ℝ → ℝ) (M i : ℕ) : ℝ :=
  M * (∫ x in lo M i..lo M (i+1), g x) - fitSlope g M i * ((lo M i + lo M (i+1))/2)

variable {f g : ℝ → ℝ}

theorem line_sq (hg : Continuous g) (u v a β : ℝ) : ∫ x in u..v, (g x - lineAt a β x)^2 =
    (∫ x in u..v, g x^2) - 2*(a+β*((u+v)/2))*(∫ x in u..v, g x) - 2*β*(∫ x in u..v, (x-(u+v)/2)*g x) +
      ((a+β*((u+v)/2))^2*(v-u) + β^2*(v-u)^3/12) := by
  set z := (u+v)/2 with hz
  have c1 : Continuous fun x => g x^2 := hg.pow 2
  have c2 : Continuous fun x => 2*(a+β*z)*g x := by fun_prop
  have c3 : Continuous fun x => 2*β*((x-z)*g x) := by fun_prop
  have c4 : Continuous fun x : ℝ => (a+β*x)^2 := by fun_prop
  have h4 : ∫ x in u..v, (a+β*x)^2 = (a+β*z)^2*(v-u) + β^2*(v-u)^3/12 := by
    have e : (fun x : ℝ => (a+β*x)^2) = fun x => a^2 + 2*a*β*x + β^2*x^2 := by ext x; ring
    rw [e, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow, smul_eq_mul, hz]
    push_cast; ring
  have e : (fun x => (g x - lineAt a β x)^2) = fun x => g x^2 - 2*(a+β*z)*g x - 2*β*((x-z)*g x) + (a+β*x)^2 := by
    ext x; unfold lineAt; ring
  have c5 : Continuous fun x => g x^2 - 2*(a+β*z)*g x := by fun_prop
  have c6 : Continuous fun x => g x^2 - 2*(a+β*z)*g x - 2*β*((x-z)*g x) := by fun_prop
  rw [e, intervalIntegral.integral_add (c6.intervalIntegrable _ _) (c4.intervalIntegrable _ _),
    intervalIntegral.integral_sub (c5.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
    intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h4]

/-- No line is closer to g on the block. -/
theorem fit_best (hg : Continuous g) {M : ℕ} (hM : 0 < M) (i : ℕ) (a β : ℝ) :
    ∫ x in lo M i..lo M (i+1), (g x - lineAt (fitBase g M i) (fitSlope g M i) x)^2 ≤
      ∫ x in lo M i..lo M (i+1), (g x - lineAt a β x)^2 := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  rw [line_sq hg, line_sq hg, lo_width hM]
  have e : fitBase g M i + fitSlope g M i*((lo M i + lo M (i+1))/2) = M * ∫ x in lo M i..lo M (i+1), g x := by
    unfold fitBase; ring
  rw [e]
  unfold fitSlope
  set A := ∫ x in lo M i..lo M (i+1), g x
  set B := ∫ x in lo M i..lo M (i+1), (x - (lo M i + lo M (i+1))/2) * g x
  set m := a+β*((lo M i + lo M (i+1))/2)
  rw [← sub_nonneg]
  have h : 0 ≤ (m - M*A)^2/M + (β - 12*(M:ℝ)^3*B)^2/(12*(M:ℝ)^3) := by positivity
  refine h.trans_eq ?_
  field_simp
  ring

/-- Linear interpolation of f at the ends of the blocks is a line on each block. -/
theorem nodal_line (f : ℝ → ℝ) {M i : ℕ} (hi : i < M) : ∃ a β : ℝ, ∀ x ∈ Icc (lo M i) (lo M (i+1)), nodal M f x = lineAt a β x := by
  have hM : (0:ℝ) < M := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  refine ⟨f (i/M) - (f ((i+1:ℕ)/M) - f (i/M))*i, (f ((i+1:ℕ)/M) - f (i/M))*M, fun x hx => ?_⟩
  have h1 := (div_le_iff₀ hM).mp hx.1
  have h2 := (le_div_iff₀ hM).mp hx.2
  push_cast at h2
  rw [nodal, GeneralPilot.hatSum_cell hi _ (by linarith) (by linarith), lineAt]
  push_cast; ring

/-- **The lines are nearly as close to f as g is.** -/
theorem fit_lineErr (hf : ContinuousOn f (Icc 0 1)) (hg : Continuous g) {M : ℕ} (hM : 0 < M) :
    lineErr f M (fitBase g M) (fitSlope g M) ≤ 6*sqDist g f + 4*sqDist (nodal M f) f := by
  have hN : Continuous (nodal M f) := GeneralPilot.hatSum_cont _ _
  have hsub : ∀ k < M, uIcc (lo M k) (lo M (k+1)) ⊆ Icc (0:ℝ) 1 := fun k hk => by
    rw [uIcc_of_le (lo_lt hM k).le]; exact Icc_subset_Icc (lo_nonneg _ _) (lo_le_one hk)
  have hint : ∀ q : ℝ → ℝ, Continuous q → ∀ k < M, IntervalIntegrable (fun x => (q x - f x)^2) volume (lo M k) (lo M (k+1)) :=
    fun q hq k hk => ((hq.continuousOn.sub (hf.mono (hsub k hk))).pow 2).intervalIntegrable
  have hsum : ∀ q : ℝ → ℝ, Continuous q → sqDist q f = ∑ i ∈ Finset.range M, ∫ x in lo M i..lo M (i+1), (q x - f x)^2 := by
    intro q hq
    have h := intervalIntegral.sum_integral_adjacent_intervals (hint q hq)
    rw [lo_end hM, lo_zero] at h
    exact h.symm
  rw [hsum g hg, hsum _ hN, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hle := (lo_lt hM i).le
  obtain ⟨a, β, hℓ⟩ := nodal_line f hi'
  have i1 := hint g hg i hi'
  have i2 := hint _ hN i hi'
  have cl : ∀ a β : ℝ, Continuous fun x => (g x - lineAt a β x)^2 := fun a β => (hg.sub (lineAt_cont a β)).pow 2
  have h1 : ∫ x in lo M i..lo M (i+1), (f x - lineAt (fitBase g M i) (fitSlope g M i) x)^2 ≤
      2*(∫ x in lo M i..lo M (i+1), (g x - f x)^2) +
        2*∫ x in lo M i..lo M (i+1), (g x - lineAt (fitBase g M i) (fitSlope g M i) x)^2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i1.const_mul _) (((cl _ _).intervalIntegrable _ _).const_mul _)]
    refine intervalIntegral.integral_mono_on hle
      (((hf.mono (hsub i hi')).sub (lineAt_cont _ _).continuousOn).pow 2).intervalIntegrable
      ((i1.const_mul _).add (((cl _ _).intervalIntegrable _ _).const_mul _)) fun x _ => ?_
    nlinarith [sq_nonneg ((g x - f x) + (g x - lineAt (fitBase g M i) (fitSlope g M i) x))]
  have h2 : ∫ x in lo M i..lo M (i+1), (g x - lineAt a β x)^2 ≤
      2*(∫ x in lo M i..lo M (i+1), (g x - f x)^2) + 2*∫ x in lo M i..lo M (i+1), (nodal M f x - f x)^2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _)]
    refine intervalIntegral.integral_mono_on hle ((cl _ _).intervalIntegrable _ _)
      ((i1.const_mul _).add (i2.const_mul _)) fun x hx => ?_
    rw [← hℓ x hx]
    nlinarith [sq_nonneg ((g x - f x) + (nodal M f x - f x))]
  have h3 := fit_best hg hM i a β
  linarith

/-- The lines are measurable functions of the sample. -/
theorem fit_meas {Ω : Type*} [MeasurableSpace Ω] {g : Ω → ℝ → ℝ} (hg : Measurable (Function.uncurry g)) (M i : ℕ) :
    Measurable fun ω => (fitBase (g ω) M i, fitSlope (g ω) M i) := by
  have key : ∀ q : ℝ → ℝ, Measurable q → Measurable fun ω => ∫ x in lo M i..lo M (i+1), q x * g ω x := by
    intro q hq
    simp only [intervalIntegral.integral_of_le (show lo M i ≤ lo M (i+1) by unfold lo; gcongr; simp)]
    have h : Measurable (Function.uncurry fun ω x => q x * g ω x) := (hq.comp measurable_snd).mul hg
    exact h.stronglyMeasurable.integral_prod_right.measurable
  have h1 : Measurable fun ω => fitSlope (g ω) M i := (key (fun x => x - (lo M i + lo M (i+1))/2) (by fun_prop)).const_mul _
  have h2 := key (fun _ => 1) measurable_const
  simp only [one_mul] at h2
  exact ((h2.const_mul _).sub (h1.mul_const _)).prodMk h1

end GreedyRule
