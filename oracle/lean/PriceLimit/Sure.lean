module

public import PriceLimit.Thin
public import SharpCount.Osc
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # Statements that hold for most paths

`Sure.and` and `Sure.mono` combine statements. `sure_cost` says that the least cost is at most 4 per
unit length: compare with bins of length between 1 and 2 and use the variance. `rem_integral` is
the mean of the remainder in Lemmas A2 and A3. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

/-! ### Rules -/

theorem Sure.and {Q Q' : ℕ → (ℕ → ℝ) → Prop} (h : Sure Q) (h' : Sure Q') :
    Sure fun m g => Q m g ∧ Q' m g := by
  intro ε hε
  obtain ⟨D, hD, h1⟩ := h (ε/2) (by positivity)
  obtain ⟨D', hD', h2⟩ := h' (ε/2) (by positivity)
  refine ⟨D*D', by positivity, ?_⟩
  filter_upwards [h1, h2] with m h3 h4 hm
  obtain ⟨B, m1, p1, q1⟩ := h3 ((Dvd.intro _ rfl).trans hm)
  obtain ⟨B', m2, p2, q2⟩ := h4 ((Dvd.intro_left _ rfl).trans hm)
  refine ⟨B ∪ B', m1.union m2, ?_, fun g hg => ⟨q1 g fun h => hg (.inl h),
    q2 g fun h => hg (.inr h)⟩⟩
  linarith [measureReal_union_le (μ := gaussLaw) B B']

/-- A deterministic consequence, for large m. -/
theorem Sure.mono {Q Q' : ℕ → (ℕ → ℝ) → Prop} (h : Sure Q)
    (hQ : ∀ᶠ m in atTop, ∀ g, Q m g → Q' m g) : Sure Q' := by
  intro ε hε
  obtain ⟨D, hD, h1⟩ := h ε hε
  refine ⟨D, hD, ?_⟩
  filter_upwards [h1, hQ] with m h2 h3 hm
  obtain ⟨B, m1, p1, q1⟩ := h2 hm
  exact ⟨B, m1, p1, fun g hg => h3 g (q1 g hg)⟩

/-- Statements for multiples of k and a bound that tends to zero. -/
theorem sure_of {Q : ℕ → (ℕ → ℝ) → Prop} {k : ℕ} (hk : 0 < k) {B : ℕ → Set (ℕ → ℝ)} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ M, 0 < M → MeasurableSet (B M) ∧
      gaussLaw.real (B M) ≤ e M ∧ ∀ g, g ∉ B M → Q (M*k) g) : Sure Q := by
  intro ε hε
  refine ⟨k, hk, ?_⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (he.eventually_le_const hε)
  filter_upwards [eventually_ge_atTop ((M₀+1)*k)] with m hm ⟨M, hM⟩
  rw [mul_comm] at hM
  subst hM
  have h1 : M₀ + 1 ≤ M := Nat.le_of_mul_le_mul_right hm hk
  obtain ⟨m1, p1, q1⟩ := h M (by omega)
  exact ⟨B M, m1, p1.trans (hM₀ M (by omega)), q1⟩

/-! ### The least cost -/

theorem sq_integrable (l : ℕ) : Integrable (fun g : ℕ → ℝ => g l ^ 2) gaussLaw := by
  simpa using gaussLaw_sum_sq_integrable {l}

theorem sq_mean (l : ℕ) : ∫ g : ℕ → ℝ, g l ^ 2 ∂gaussLaw = 1 := by
  simpa using gaussLaw_sum_sq {l}

theorem four_integrable (l : ℕ) : Integrable (fun g : ℕ → ℝ => g l ^ 4) gaussLaw := by
  simpa using sum_fourth_integrable {l}

theorem four_mean (l : ℕ) : ∫ g : ℕ → ℝ, g l ^ 4 ∂gaussLaw = fourth := by
  simpa using sum_fourth {l}

theorem sq_memLp (l : ℕ) : MemLp (fun g : ℕ → ℝ => g l ^ 2) 2 gaussLaw := by
  have h : Measurable fun g : ℕ → ℝ => g l ^ 2 := by fun_prop
  rw [memLp_two_iff_integrable_sq h.aestronglyMeasurable]
  exact (four_integrable l).congr (ae_of_all _ fun g => by ring)

/-- The sum of M squares is at most 2M, outside a set of probability C/M. -/
theorem squares_le {M : ℕ} (hM : 0 < M) :
    gaussLaw.real {g : ℕ → ℝ | 2*(M:ℝ) ≤ ∑ i ∈ Finset.range M, g i ^ 2} ≤ fourth / M := by
  have hM' : (0:ℝ) < M := Nat.cast_pos.2 hM
  let X (i : ℕ) (g : ℕ → ℝ) : ℝ := g i ^ 2
  have hX (i : ℕ) : MemLp (X i) 2 gaussLaw := sq_memLp i
  have hI : iIndepFun X gaussLaw := (iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1)
    (X := fun _ (x : ℝ) => x^2) fun _ => by fun_prop)
  have hs : MemLp (∑ i ∈ Finset.range M, X i) 2 gaussLaw := memLp_finsetSum' _ fun i _ => hX i
  have hE : ∫ g, (∑ i ∈ Finset.range M, X i) g ∂gaussLaw = M := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => sq_integrable i]
    simp only [sq_mean]; simp
  have hV : variance (∑ i ∈ Finset.range M, X i) gaussLaw ≤ M * fourth := by
    rw [IndepFun.variance_sum (fun i _ => hX i) fun i _ j _ hij => hI.indepFun hij]
    refine (Finset.sum_le_sum (g := fun _ => fourth) fun i _ => ?_).trans (by simp)
    refine (variance_le_expectation_sq (hX i).aestronglyMeasurable).trans (le_of_eq ?_)
    rw [← four_mean i]
    exact integral_congr_ae (ae_of_all _ fun g => by simp only [X, Pi.pow_apply]; ring)
  have h := meas_ge_le_variance_div_sq hs hM'
  rw [hE] at h
  have h2 : gaussLaw.real {g : ℕ → ℝ | 2*(M:ℝ) ≤ ∑ i ∈ Finset.range M, g i ^ 2} ≤
      variance (∑ i ∈ Finset.range M, X i) gaussLaw / M^2 := by
    refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
      ((measure_mono fun g hg => ?_).trans h)
    have h3 : 2*(M:ℝ) ≤ ∑ i ∈ Finset.range M, g i ^ 2 := hg
    simp only [mem_ofPred_eq, Finset.sum_apply, X]
    exact (by linarith : (M:ℝ) ≤ ∑ i ∈ Finset.range M, g i ^ 2 - M).trans (le_abs_self _)
  refine h2.trans ?_
  rw [div_le_div_iff₀ (by positivity) hM']
  nlinarith [mul_le_mul_of_nonneg_right hV hM'.le]

/-- The least priced cost is at most 4 per unit length, for most paths. -/
theorem sure_cost {s d : ℝ} (_hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1) :
    Sure fun m g => best (pcst s d (path d g)) 0 m ≤ 4*(m*d) := by
  set k := ⌈1/d⌉₊ with hkdef
  have hk : 0 < k := Nat.ceil_pos.2 (by positivity)
  have hk0 : (0:ℝ) < k := Nat.cast_pos.2 hk
  have h1 : 1 ≤ k*d := by
    have := Nat.le_ceil (1/d)
    rwa [div_le_iff₀ hd] at this
  have h2 : k*d ≤ 2 := by
    have := (Nat.ceil_lt_add_one (show (0:ℝ) ≤ 1/d by positivity)).le
    have h3 := mul_le_mul_of_nonneg_right this hd.le
    rw [add_mul, one_div_mul_cancel hd.ne'] at h3
    linarith
  have hm := groupSum_measurable k
  let S (M : ℕ) : Set (ℕ → ℝ) := {g | 2*(M:ℝ) ≤ ∑ i ∈ Finset.range M, g i ^ 2}
  have hS (M : ℕ) : MeasurableSet (S M) := measurableSet_le measurable_const (by fun_prop)
  refine sure_of hk (B := fun M => groupSum k ⁻¹' S M) (e := fun M => fourth / M)
    (tendsto_const_div_atTop_nhds_zero_nat _) fun M hM => ⟨hm (hS M), ?_, fun g hg => ?_⟩
  · rw [measureReal_def, ← Measure.map_apply hm (hS M), gaussLaw_group hk]
    exact squares_le hM
  · have hg' : ∑ i ∈ Finset.range M, groupSum k g i ^ 2 < 2*M := not_le.1 hg
    rw [best_pcst hd]
    have h3 : opt (Budget.costP s 1 1 d g) (M*k) ≤
        ∑ i ∈ Finset.range M, (groupSum k g i ^ 2 + ((k*d)^3/12 + s)) := by
      rw [mul_comm]
      clear hg hg' hM
      induction M with
      | zero => simp [opt_zero]
      | succ M ih =>
        have h4 := opt_le (Budget.costP s 1 1 d g) (show k*M < k*(M+1) by nlinarith)
        rw [Finset.sum_range_succ]
        refine h4.trans (add_le_add ih (le_of_eq ?_))
        have h5 : ∑ l ∈ Finset.Ico (k*M) (k*(M+1)), g l = √k * groupSum k g M := by
          rw [groupSum, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hk0).ne', one_mul,
            Finset.sum_Ico_eq_sum_range, show k*(M+1) - k*M = k by
              rw [mul_add, mul_one, Nat.add_sub_cancel_left],
            Fin.sum_univ_eq_sum_range (fun r => g (k*M+r))]
        have h6 : (√k * groupSum k g M)^2 = k * groupSum k g M ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hk0.le]
        rw [Budget.costP, modelCost, h5, h6]
        push_cast
        have : (k:ℝ)*(M+1) - k*M = k := by ring
        rw [this]; field_simp; ring
    refine h3.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h4 : (k*d)^3 ≤ 4*(k*d) := by nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1)]
    have h5 : (0:ℝ) ≤ M := Nat.cast_nonneg M
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h4 h5, mul_le_mul_of_nonneg_left h1 h5]

/-! ### The remainder -/

theorem step_four (d : ℝ) (hd : 0 ≤ d) (g : ℕ → ℝ) (x : ℕ) :
    (path d g (x+1) - path d g x)^4 = d^2 * g x ^ 4 := by
  rw [path_sub d g (Nat.le_succ x)]
  simp only [Nat.succ_eq_add_one, Nat.Ico_succ_singleton, Finset.sum_singleton, mul_pow]
  rw [show √d^4 = (√d^2)^2 by ring, Real.sq_sqrt hd]

/-- The mean of the remainder. -/
theorem rem_integral {ζ θ d : ℝ} (hd : 0 ≤ d) (m : ℕ) {F : (ℕ → ℝ) → ℝ}
    (hF : Integrable F gaussLaw) :
    Integrable (fun g => rem ζ θ d (path d g) m (F g)) gaussLaw ∧
    ∫ g, rem ζ θ d (path d g) m (F g) ∂gaussLaw = 50*ζ*(∫ g, F g ∂gaussLaw + m*d) +
      16/ζ^2 * ((m*d/ζ+1)*θ + m*(d^2*fourth)/θ + d*∫ g, F g ∂gaussLaw) := by
  have h1 : Integrable (fun g : ℕ → ℝ => ∑ x ∈ Finset.range m, d^2 * g x ^ 4) gaussLaw :=
    integrable_finsetSum _ fun x _ => (four_integrable x).const_mul _
  have e1 : ∫ g : ℕ → ℝ, ∑ x ∈ Finset.range m, d^2 * g x ^ 4 ∂gaussLaw = m*(d^2*fourth) := by
    rw [integral_finsetSum _ fun x _ => (four_integrable x).const_mul _]
    simp only [integral_const_mul, four_mean]; simp
  unfold rem
  simp only [step_four d hd]
  have a0 : Integrable (fun _ : ℕ → ℝ => (m*d/ζ+1)*θ) gaussLaw := integrable_const _
  have a1 : Integrable (fun g => 50*ζ*(F g + m*d)) gaussLaw :=
    (hF.add (integrable_const ((m:ℝ)*d))).const_mul _
  have a2 : Integrable (fun g : ℕ → ℝ => (m*d/ζ+1)*θ +
    (∑ x ∈ Finset.range m, d^2 * g x ^ 4) / θ) gaussLaw := a0.add (h1.div_const θ)
  have a3 : Integrable (fun g : ℕ → ℝ => 16/ζ^2 * ((m*d/ζ+1)*θ +
    (∑ x ∈ Finset.range m, d^2 * g x ^ 4) / θ + d * F g)) gaussLaw :=
    (a2.add (hF.const_mul d)).const_mul _
  refine ⟨a1.add a3, ?_⟩
  rw [← e1, integral_add a1 a3, integral_const_mul, integral_const_mul,
    integral_add a2 (hF.const_mul d), integral_add a0 (h1.div_const θ),
    integral_add hF (integrable_const _), integral_const_mul, integral_div,
    integral_const_mul d]
  simp

end OracleCount.PriceLimit
