module

public import RegularSecond.Select.Bias
public import RegularSecond.Shared.Reduce

/-! # Loss and risk with m equal bins

The loss is bias plus $\frac m{n^2}\sum\xi_j^2$, so it is the risk plus the local form with weights
$\delta_0$. The risk is $m/n+A/(12m^2)+O(m^{-5/2}+1/n)$. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' v : ℝ → ℝ} {A C : ℝ} {m n j l : ℕ}

/-- Mean and variance of a sum over the sample. -/
theorem UnitDensity.variance_sum (hf : UnitDensity f f') {g : ℝ → ℝ} (hg : Measurable g) {b : ℝ}
    (hb : ∀ x, |g x| ≤ b) (n : ℕ) :
    ∫ X, ((∑ i : Fin n, g (X i)) - n * ∫ x, f x * g x) ^ 2 ∂sampleLaw f n =
      n * ((∫ x, f x * g x ^ 2) - (∫ x, f x * g x) ^ 2) := by
  have hp := hf.isProbability
  set μ := volume.withDensity fun x => ENNReal.ofReal (f x)
  have hs := hf.isProbability_sample n
  have h2 : MemLp g 2 μ := MemLp.of_bound hg.aestronglyMeasurable b (.of_forall hb)
  have hv := variance_sum_pi (ι := Fin n) (μ := fun _ => μ) (X := fun _ => g) fun _ => h2
  have h3 (i : Fin n) : Integrable (fun X : Fin n → ℝ => g (X i)) (sampleLaw f n) :=
    Integrable.of_bound (hg.comp (measurable_pi_apply i)).aestronglyMeasurable b
      (.of_forall fun X => hb _)
  have hm (i : Fin n) : ∫ X, g (X i) ∂sampleLaw f n = ∫ x, f x * g x := by
    rw [← hf.integral_law g]
    exact integral_comp_eval (μ := fun _ : Fin n => μ) hg.aestronglyMeasurable
  have he : ∫ X, (∑ i : Fin n, g (X i)) ∂sampleLaw f n = n * ∫ x, f x * g x := by
    rw [integral_finsetSum _ fun i _ => h3 i, Finset.sum_congr rfl fun i _ => hm i]
    simp
  rw [variance_eq_integral (by fun_prop)] at hv
  have hv1 : Var[g; μ] = (∫ x, f x * g x ^ 2) - (∫ x, f x * g x) ^ 2 := by
    rw [variance_eq_sub h2, ← hf.integral_law, ← hf.integral_law]
    rfl
  simp only [hv1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  rw [← hv, ← he]
  simp only [Finset.sum_apply]
  rfl

theorem xi_eq_sum (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) (j : ℕ) :
    xi f m X j = (∑ i, (if bin (1 / m) 0 (X i) = (j:ℤ) then (1:ℝ) else 0)) - n * pr f m j := by
  rw [xi, count_eq_sum]

theorem measurable_xi (f : ℝ → ℝ) (m n j : ℕ) : Measurable fun X : Fin n → ℝ => xi f m X j :=
  ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (measurable_count _ _ n _)).sub_const _

theorem abs_xi_le (hf : UnitDensity f f') (m : ℕ) (X : Fin n → ℝ) (j : ℕ) : |xi f m X j| ≤ n := by
  have h1 : (count (1 / m) 0 X (j:ℤ) : ℝ) ≤ n := by exact_mod_cast count_le _ _ X _
  have h2 := hf.pr_nonneg m j
  have h3 : pr f m j ≤ 1 := by
    rw [← hf.mass_one]; exact setIntegral_le_integral hf.integrable (.of_forall hf.nonneg)
  have h4 : (0:ℝ) ≤ count (1 / m) 0 X (j:ℤ) := Nat.cast_nonneg _
  have h5 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  rw [xi, abs_le]
  constructor <;> nlinarith

theorem integrable_xi_sq (hf : UnitDensity f f') (m n j : ℕ) :
    Integrable (fun X : Fin n → ℝ => xi f m X j ^ 2) (sampleLaw f n) := by
  have := hf.isProbability_sample n
  refine Integrable.of_bound ((measurable_xi f m n j).pow_const 2).aestronglyMeasurable (n ^ 2)
    (.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  gcongr
  exact abs_xi_le hf m X j

theorem integral_xi_sq (hf : UnitDensity f f') (hm : 0 < m) (n j : ℕ) :
    ∫ X, xi f m X j ^ 2 ∂sampleLaw f n = n * (pr f m j - pr f m j ^ 2) := by
  let g : ℝ → ℝ := fun x => if bin (1 / m) 0 x = (j:ℤ) then 1 else 0
  have hg : Measurable g := measurable_step _ _ fun k => if k = (j:ℤ) then (1:ℝ) else 0
  have e (x : ℝ) : f x * g x = (ucell m j).indicator f x := by
    have hi : bin (1 / m) 0 x = (j:ℤ) ↔ x ∈ ucell m j := bin_eq_iff (by positivity)
    by_cases hx : bin (1 / m) 0 x = (j:ℤ)
    · rw [indicator_of_mem (hi.mp hx)]; simp only [g, hx, ite_true, mul_one]
    · rw [indicator_of_notMem fun h => hx (hi.mpr h)]; simp only [g, hx, ite_false, mul_zero]
  have h1 : ∫ x, f x * g x = pr f m j := by
    simp_rw [e]; rw [integral_indicator (measurableSet_ucell m j)]; rfl
  have h2 : ∫ x, f x * g x ^ 2 = pr f m j := by
    rw [← h1]; congr 1; ext x; simp [g]
  have := hf.variance_sum hg (b := 1) (fun x => by simp only [g]; split <;> simp) n
  rw [h1, h2] at this
  rw [← this]
  congr 1; ext X; rw [xi_eq_sum]

/-- All observations in (0,1]. -/
def Inside (X : Fin n → ℝ) : Prop := ∀ i, X i ∈ Ioc (0:ℝ) 1

theorem count_outside (hm : 0 < m) {X : Fin n → ℝ} (hX : Inside X) {j : ℤ}
    (hj : ∀ i ∈ Finset.range m, (i:ℤ) ≠ j) : count (1 / m) 0 X j = 0 := by
  rw [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ hi => cell_outside hm hj ((bin_eq_iff (by positivity)).mp hi) (hX i)

theorem lossAt_eq (hf : UnitDensity f f') (hm : 0 < m) (hn : 0 < n) {X : Fin n → ℝ}
    (hX : Inside X) : lossAt f m X =
      bias f (1 / m) 0 + m / n ^ 2 * ∑ j ∈ Finset.range m, xi f m X j ^ 2 := by
  have hh : (0:ℝ) < 1 / m := by positivity
  rw [lossAt, loss_eq hh hf.memLp]
  congr 1
  rw [hasSum_bins (hasSum_noise (a := 0) hh hf.memLp hn X) fun j hj => by
    rw [count_outside hm hX hj, mass_outside hf.toUnitH1 hm hj]; simp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [xi, pr]
  field_simp

theorem riskAt_eq (hf : UnitDensity f f') (hm : 0 < m) (hn : 0 < n) : riskAt f n m =
    bias f (1 / m) 0 + m / n ^ 2 * ∑ j ∈ Finset.range m, n * (pr f m j - pr f m j ^ 2) := by
  have := hf.isProbability_sample n
  have h1 : riskAt f n m = ∫ X, (bias f (1 / m) 0 +
      m / n ^ 2 * ∑ j ∈ Finset.range m, xi f m X j ^ 2) ∂sampleLaw f n := by
    refine integral_congr_ae ?_
    filter_upwards [hf.ae_mem n] with X hX using lossAt_eq hf hm hn hX
  have h2 : Integrable (fun X : Fin n → ℝ => ∑ j ∈ Finset.range m, xi f m X j ^ 2)
      (sampleLaw f n) := integrable_finsetSum _ fun j _ => integrable_xi_sq hf m n j
  rw [h1, integral_add (integrable_const _) (h2.const_mul _), integral_const_mul,
    integral_finsetSum _ fun j _ => integrable_xi_sq hf m n j,
    Finset.sum_congr rfl fun j _ => integral_xi_sq hf hm n j]
  simp

theorem lagTotal_loss : lagTotal 0 lossWeights = 1 := by simp [lagTotal, lossWeights]

/-- **The loss is the risk plus the local form with weights δ₀.** -/
theorem lossAt_split (hf : UnitDensity f f') (hm : 0 < m) (hn : 0 < n) {X : Fin n → ℝ}
    (hX : Inside X) : lossAt f m X = riskAt f n m + quadPart 0 lossWeights f m X := by
  rw [lossAt_eq hf hm hn hX, riskAt_eq hf hm hn, quadPart, lagTotal_loss, Finset.sum_sub_distrib]
  simp
  ring

/-- $m\sum_jp_j^2=\int f^2-\|f-f_m\|^2$. -/
theorem sum_pr_sq (hf : UnitDensity f f') (hm : 0 < m) :
    m * ∑ j ∈ Finset.range m, pr f m j ^ 2 = (∫ x, f x ^ 2) - bias f (1 / m) 0 := by
  have hh : (0:ℝ) < 1 / m := by positivity
  rw [bias_eq hh hf.memLp, hasSum_bins (summable_mass_sq (a := 0) hh hf.memLp).hasSum fun j hj => by
    rw [mass_outside hf.toUnitH1 hm hj]; simp]
  simp only [pr]
  field_simp
  ring

/-- The leading part of the risk. -/
def smoothRisk (f' : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := x / n + slopeEnergy f' / (12 * x ^ 2)

theorem bias_le_sq (hf : UnitDensity f f') (hm : 0 < m) : bias f (1 / m) 0 ≤ ∫ x, f x ^ 2 := by
  have := sum_pr_sq hf hm
  have h2 : 0 ≤ (m:ℝ) * ∑ j ∈ Finset.range m, pr f m j ^ 2 := by positivity
  linarith

theorem riskAt_eq' (hf : UnitDensity f f') (hm : 0 < m) (hn : 0 < n) : riskAt f n m =
    bias f (1 / m) 0 + m / n - ((∫ x, f x ^ 2) - bias f (1 / m) 0) / n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [riskAt_eq hf hm hn, ← sum_pr_sq hf hm, ← Finset.mul_sum, Finset.sum_sub_distrib, hf.sum_pr hm]
  field_simp
  ring

/-- **The risk under (S).** -/
theorem UnitDensity.risk_expansion (hf : UnitDensity f f') : ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 0 < n →
    0 < m → |riskAt f n m - smoothRisk f' n m| ≤ C * (1 / (m ^ 2 * √m) + 1 / n) := by
  obtain ⟨C, hC, h⟩ := hf.bias_expansion
  have hq : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine ⟨C + ∫ x, f x ^ 2, by linarith, fun n m hn hm => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := h m hm
  have h2 := bias_le_sq hf hm
  have h3 := bias_nonneg f (1 / m) 0
  set q := ∫ x, f x ^ 2
  set b := bias f (1 / m) 0
  have e : riskAt f n m - smoothRisk f' n m =
      (b - slopeEnergy f' / (12 * m ^ 2)) - (q - b) / n := by
    rw [riskAt_eq' hf hm hn, smoothRisk]; ring
  have h4 : 0 ≤ (q - b) / n := div_nonneg (by linarith) hn'.le
  have h5 : (q - b) / n ≤ q / n := by gcongr; linarith
  have h6 : 0 ≤ q * (1 / (m ^ 2 * √m)) := by positivity
  have h7 : 0 ≤ C * (1 / (n:ℝ)) := by positivity
  have h8 : C / (m ^ 2 * √m) = C * (1 / (m ^ 2 * √m)) := by ring
  have h9 : q / n = q * (1 / (n:ℝ)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg h4]
  nlinarith

/-- The bias is at least of order 1/m², for every m. -/
theorem unit_bias_lower (hf : UnitDensity f f') : ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 0 < m →
    c / m ^ 2 ≤ bias f (1 / m) 0 := by
  obtain ⟨C, hC, h⟩ := hf.bias_expansion
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  set A := slopeEnergy f'
  obtain ⟨r, hr⟩ := exists_nat_gt (max 1 ((24 * C / A) ^ 2))
  have hr1 : (1:ℝ) < r := (le_max_left _ _).trans_lt hr
  have hr0 : 0 < r := by exact_mod_cast zero_lt_one.trans hr1
  have hr2 : 24 * C / A ≤ √r := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hr.le)
  refine ⟨A / (24 * r ^ 2), by positivity, fun m hm => ?_⟩
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hrm : 0 < r * m := Nat.mul_pos hr0 hm
  have hh : (0:ℝ) < 1 / ((r * m : ℕ):ℝ) := by positivity
  -- refining lowers the bias
  have h1 : bias f (1 / ((r * m : ℕ):ℝ)) 0 ≤ bias f (1 / m) 0 := by
    have e : (r:ℝ) * (1 / ((r * m : ℕ):ℝ)) = 1 / m := by push_cast; field_simp
    have e2 (x : ℝ) : avg f (1 / m) 0 x =
        mass f (1 / m) 0 (bin (1 / ((r * m : ℕ):ℝ)) 0 x / r) / (1 / m) := by
      rw [avg, ← e, mem_cell_merge hh hr0]
    have h2 := memLp_avg (h := 1 / (m:ℝ)) (a := 0) (by positivity) hf.memLp
    have h3 := step_pythagoras (a := 0) hh (G := fun k => mass f (1 / m) 0 (k / r) / (1 / m))
      (by simpa only [← e2] using h2) hf.memLp
    simp only [← e2] at h3
    have h4 : 0 ≤ ∫ x, (avg f (1 / m) 0 x - avg f (1 / ((r * m : ℕ):ℝ)) 0 x) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    calc _ ≤ _ := le_add_of_nonneg_right h4
      _ = ∫ x, (avg f (1 / m) 0 x - f x) ^ 2 := h3.symm
      _ = _ := by rw [bias]; congr 1; ext; ring
  refine le_trans ?_ h1
  have h5 := (abs_le.mp (h (r * m) hrm)).1
  push_cast at h5 ⊢
  have h6 : √(r:ℝ) ≤ √(r * m) := Real.sqrt_le_sqrt (by nlinarith)
  have h7 : C / (((r:ℝ) * m) ^ 2 * √(r * m)) ≤ A / (24 * (r * m) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 : 24 * C ≤ A * √(r * m) := by
      have := hr2.trans h6
      rw [div_le_iff₀ hA] at this; linarith
    nlinarith [mul_le_mul_of_nonneg_right h8 (sq_nonneg ((r:ℝ) * m))]
  have e3 : A / (12 * ((r:ℝ) * m) ^ 2) = 2 * (A / (24 * (r * m) ^ 2)) := by field_simp; norm_num
  have e4 : A / (24 * (r:ℝ) ^ 2) / m ^ 2 = A / (24 * (r * m) ^ 2) := by field_simp
  rw [e4]
  linarith

end OracleCount.RegularSecond
