module

public import SlopeSeries.Level
public import SlopeSeries.Orthonormal

/-! # The cosine slope with x and x²

The estimate is the least squares fit in the span of 1, x, x² and the first M cosines. M is chosen by
cross-validation among all M ≤ c n^{1/3}, for any fixed c > 0. `quad_consistent`: its slope is consistent for every density in
H¹[0,1]. `quad_budget`, `quad_budget_mean`, `quad_free`: so the histograms chosen with it attain the budget
oracle and the free oracle. `many_consistent`: the same for the cosines alone. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeSeries
open GeneralPilot SharpRisk OracleCount.Budget FrequencyRule SlopeRule SlopeBudget
variable {f : ℝ → ℝ} {l a c : ℝ} {b : ℕ → ℕ}

/-- The largest number of cosines, ⌊c n^{1/3}⌋. -/
def most (c : ℝ) (n : ℕ) : ℕ := ⌊c * cbrt n⌋₊

/-- The slope of the least squares fit with 1, x, x² and M cosines. -/
def quadSlope {n : ℕ} (M : ℕ) (X : Fin n → ℝ) : ℝ → ℝ := slopeOf quadBasis (M+2) (emp quadBasis X)

/-- The unbiased estimate of its squared error, up to a constant. -/
def quadCrit {n : ℕ} (M : ℕ) (X : Fin n → ℝ) : ℝ := crit quadBasis (M+2) X

/-- M is the number of cosines chosen by cross-validation, for almost every sample. -/
def IsQuadLevel (c : ℝ) (f : ℝ → ℝ) (M : ∀ n : ℕ, (Fin n → ℝ) → ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, M n X ≤ most c n ∧
    ∀ j ≤ most c n, quadCrit (M n X) X ≤ quadCrit j X

/-- There is such a choice, for every sample. -/
theorem exists_quadLevel (c : ℝ) : ∃ M : ∀ n : ℕ, (Fin n → ℝ) → ℕ, ∀ n X, M n X ≤ most c n ∧
    ∀ j ≤ most c n, quadCrit (M n X) X ≤ quadCrit j X := by
  have h (n : ℕ) (X : Fin n → ℝ) : ∃ M, M ≤ most c n ∧ ∀ j ≤ most c n, quadCrit M X ≤ quadCrit j X := by
    obtain ⟨M, h1, h2⟩ := Finset.exists_min_image (Finset.range (most c n + 1)) (fun j => quadCrit j X)
      ⟨0, by simp⟩
    exact ⟨M, by simpa [Nat.lt_succ_iff] using h1, fun j hj => h2 j (Finset.mem_range.mpr (by omega))⟩
  choose M hM using h
  exact ⟨M, hM⟩

/-- **The estimate is the least squares fit.** `quadSlope` is the derivative of a combination p of
1, x, x² and M cosines with ∫ p q = mean of q over the sample, for every such combination q. -/
theorem quad_fit {n : ℕ} (M : ℕ) (X : Fin n → ℝ) : ∃ t : ℕ → ℝ,
    quadSlope M X = deriv (quadSum M t) ∧
    ∀ s, ∫ x in (0:ℝ)..1, quadSum M t x * quadSum M s x = (∑ i, quadSum M s (X i)) / n := by
  have hs := quad_step
  have hc := quad_system.cont
  choose T hT using fun k => (hs k).comb
  choose! U hU using fun j (hj : j < M+3) => step_inv hs hj
  let e := emp quadBasis X
  let t (j : ℕ) := ∑ k ∈ Finset.range (M+3), e k * T k j
  have h1 : quadSum M t = fun x => ∑ k ∈ Finset.range (M+3), e k * quadBasis k x := by
    funext x
    simp only [quadSum, t, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [quadBasis, hT k (M+3) (Finset.mem_range.mp hk), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨t, ?_, fun s => ?_⟩
  · funext x
    have h2 := HasDerivAt.fun_sum (u := Finset.range (M+3)) (A := fun k x => e k * quadBasis k x)
      (A' := fun k => e k * deriv (quadBasis k) x) (x := x) fun k _ =>
      (((quad_system.smooth k).differentiable one_ne_zero x).hasDerivAt).const_mul _
    rw [h1, h2.deriv, Finset.sum_range_succ', quad_system.deriv_zero, mul_zero, add_zero, quadSlope,
      slopeOf, Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k => e k * deriv (quadBasis k) x) 0 (M+2) 1]
    rfl
  · let u (k : ℕ) := ∑ j ∈ Finset.range (M+3), s j * U j k
    have h2 (x : ℝ) : quadSum M s x = ∑ k ∈ Finset.range (M+3), u k * quadBasis k x := by
      simp only [quadSum, u, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hU j (Finset.mem_range.mp hj), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [quadBasis]; ring
    have h3 (k) (_ : k ∈ Finset.range (M+3)) : IntervalIntegrable
        (fun x => ∑ j ∈ Finset.range (M+3), e j * u k * (quadBasis j x * quadBasis k x)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h4 (k j : ℕ) : IntervalIntegrable
        (fun x => e j * u k * (quadBasis j x * quadBasis k x)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h5 (x : ℝ) : quadSum M t x * quadSum M s x = ∑ k ∈ Finset.range (M+3),
        ∑ j ∈ Finset.range (M+3), e j * u k * (quadBasis j x * quadBasis k x) := by
      rw [h1, h2, Finset.sum_mul_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h5, h2]
    rw [intervalIntegral.integral_finsetSum h3, Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => h4 k j, Finset.sum_eq_single k]
    · rw [intervalIntegral.integral_const_mul, quad_system.ortho, ite_eq_left rfl, ← Finset.mul_sum]
      simp only [e, emp]; ring
    · intro j _ hj
      rw [intervalIntegral.integral_const_mul, quad_system.ortho, ite_eq_right hj, mul_zero]
    · exact fun h => absurd hk h

theorem most_bounds (hc : 0 < c) (d : ℕ) : ∀ᶠ n : ℕ in atTop,
    c/2 * cbrt n ≤ (most c n + d : ℕ) ∧ ((most c n + d : ℕ):ℝ) ≤ (c+d) * cbrt n := by
  filter_upwards [FrequencyRule.cbrt_tendsto.eventually_ge_atTop (2/c),
    FrequencyRule.cbrt_tendsto.eventually_ge_atTop 1] with n h1 h2
  rw [div_le_iff₀ hc] at h1
  have h3 := Nat.floor_le (by positivity : 0 ≤ c * cbrt n)
  have h4 := Nat.lt_floor_add_one (c * cbrt n)
  have h5 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  push_cast
  simp only [most]
  constructor <;> nlinarith

/-- **The cosine slope with x and x² is consistent**, for every density in H¹[0,1] and every c > 0. -/
theorem quad_consistent (h : H1Density f) (hc : 0 < c) {M : ∀ n : ℕ, (Fin n → ℝ) → ℕ}
    (hM : IsQuadLevel c f M) : Consistent f fun n X => quadSlope (M n X) X := by
  refine ⟨.of_forall fun _ => ae_of_all _ fun _ => quad_system.slope_memLp _ _, fun η hη => ?_⟩
  refine series_consistent quad_system h (j₀ := 2) (K := fun n => most c n + 2)
    (m := fun n X => M n X + 2) (by positivity : 0 < c/2) (most_bounds hc 2) ?_ hη
  filter_upwards [hM] with n hn
  filter_upwards [hn] with X hX
  refine ⟨by have := hX.1; omega, fun j h2 hj => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j-2, by omega⟩
  exact hX.2 i (by omega)

/-- **The cosine slope with up to c n^{1/3} terms is consistent**, for every c > 0. -/
theorem many_consistent (h : H1Density f) (hc : 0 < c) {m : ∀ n : ℕ, (Fin n → ℝ) → ℕ}
    (hm : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, m n X ≤ most c n ∧
      ∀ j, 1 ≤ j → j ≤ most c n → levelCrit (m n X) X ≤ levelCrit j X) :
    Consistent f fun n X => cosSlope (m n X) X := by
  refine ⟨.of_forall fun _ => ae_of_all _ fun _ => sinePoly_memLp _ _, fun η hη => ?_⟩
  have h1 := series_consistent cos_system h (j₀ := 1) (K := fun n => most c n + 0) (m := m)
    (by positivity : 0 < c/2) (most_bounds hc 0) hm hη
  refine h1.congr fun n => ?_
  have e (X : Fin n → ℝ) : slopeOf cosB (m n X) (emp cosB X) = cosSlope (m n X) X := by
    funext x
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(cosB_deriv (Finset.mem_Icc.mp hk).1 x).deriv]
    change empCoef X k * _ = _
    ring
  simp only [e]

/-- **The histogram with at most l n^{1/3} bins attains the budget oracle**, in probability. -/
theorem quad_budget (h : H1Density f) (hc : 0 < c) (hl : 0 < l) (ha : 1 ≤ a)
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop)
    {M : ∀ n : ℕ, (Fin n → ℝ) → ℕ} (hM : IsQuadLevel c f M)
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      BudgetFit a l (fun n => 2 ^ b n) X (quadSlope (M n X) X) (τ n) (B n X)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | η < (n:ℝ)^(2/3:ℝ) * (histLoss f X (B n X) - budgetLoss f X (cap l n))}) atTop (𝓝 0) :=
  budget_prob h hl ha hG (quad_consistent h hc hM) hτ hB hη

/-- **In mean**, with the guard of `budget_guarded`. -/
theorem quad_budget_mean (h : H1Density f) (hc : 0 < c) (hl : 0 < l) (ha : 1 ≤ a) {κ : ℝ} (hκ : 0 < κ)
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop)
    {M : ∀ n : ℕ, (Fin n → ℝ) → ℕ} (hM : IsQuadLevel c f M)
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => histLoss f X (B n X))
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      BudgetFit a l (fun n => 2 ^ b n) X (guardBy κ X (quadSlope (M n X) X)) (τ n) (B n X)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, (histLoss f X (B n X) - budgetLoss f X (cap l n)) ∂sampleLaw f n) atTop (𝓝 0) :=
  (budget_guarded h hl ha hκ hG (quad_consistent h hc hM) hτ hm hB).2.2

/-- **Without a limit on the number of bins** the rule attains the oracle, in probability. -/
theorem quad_free (h : H1Density f) (hc : 0 < c) (ha : 1 ≤ a)
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop)
    {M : ∀ n : ℕ, (Fin n → ℝ) → ℕ} (hM : IsQuadLevel c f M)
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, FitOn (PartitionOn (OnGrid (2 ^ b n))) X
      (dataWidth a X (quadSlope (M n X) X)) (quadSlope (M n X) X) (τ n) (B n X))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | η < (n:ℝ)^(2/3:ℝ) * (histLoss f X (B n X) - oracleLoss f X)}) atTop (𝓝 0) :=
  fit_prob (Rich.grid h hG) ha h (s := fun n X => quadSlope (M n X) X)
    (fun _ _ => quad_system.slope_memLp _ _) (quad_consistent h hc hM).2 hτ hB hη

end OracleCount.SlopeSeries
