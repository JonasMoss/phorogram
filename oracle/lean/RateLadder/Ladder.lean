module

public import RateLadder.Sobolev
public import TailCounts.Examples
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The ladder n / log_k n

The iterated logarithms are shifted: ℓ_0(y) = y and ℓ_{j+1}(y) = 1 + log ℓ_j(y), so ℓ_j ≥ 1 on
[1,∞). With Ψ = 1/ℓ_k the generator is g = 1/(ℓ_0 ⋯ ℓ_{k-1} ℓ_k²). -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount

/-- Shifted iterated logarithm. -/
def shiftLog : ℕ → ℝ → ℝ
  | 0, y => y
  | k + 1, y => 1 + Real.log (shiftLog k y)

/-- ℓ_0 ⋯ ℓ_{k-1}. -/
def shiftProd (k : ℕ) (y : ℝ) : ℝ := ∏ j ∈ Finset.range k, shiftLog j y

def ladderGen (k : ℕ) (y : ℝ) : ℝ := 1 / (shiftProd k y * shiftLog k y ^ 2)

/-- The density c/(s ℓ_0(log s) ⋯ ℓ_{k-1}(log s) ℓ_k(log s)²) with s = √(e^{2e}+x²). -/
def ladderDensity (k : ℕ) (x : ℝ) : ℝ :=
  1 / (smoothAbs x * (shiftProd k (Real.log (smoothAbs x)) *
      shiftLog k (Real.log (smoothAbs x)) ^ 2)) /
    ∫ t, 1 / (smoothAbs t * (shiftProd k (Real.log (smoothAbs t)) *
      shiftLog k (Real.log (smoothAbs t)) ^ 2))

variable {y z : ℝ}

theorem shiftLog_ge (hy : 1 ≤ y) : ∀ k, 1 ≤ shiftLog k y
  | 0 => hy
  | k + 1 => by
    have := Real.log_nonneg (shiftLog_ge hy k)
    change 1 ≤ 1 + Real.log (shiftLog k y); linarith

theorem shiftLog_mono (hy : 1 ≤ y) (hyz : y ≤ z) : ∀ k, shiftLog k y ≤ shiftLog k z
  | 0 => hyz
  | k + 1 => by
    have := Real.log_le_log (one_pos.trans_le (shiftLog_ge hy k)) (shiftLog_mono hy hyz k)
    change 1 + Real.log (shiftLog k y) ≤ 1 + Real.log (shiftLog k z); linarith

theorem shiftLog_succ_le (hy : 1 ≤ y) (k : ℕ) : shiftLog (k + 1) y ≤ shiftLog k y := by
  have := Real.log_le_sub_one_of_pos (one_pos.trans_le (shiftLog_ge hy k))
  change 1 + Real.log (shiftLog k y) ≤ _; linarith

theorem shiftLog_le_one (hy : 1 ≤ y) {k : ℕ} (hk : 1 ≤ k) : shiftLog k y ≤ 1 + Real.log y := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (shiftLog_succ_le hy k).trans ih

theorem shiftProd_zero (y : ℝ) : shiftProd 0 y = 1 := by simp [shiftProd]

theorem shiftProd_succ (k : ℕ) (y : ℝ) : shiftProd (k + 1) y = shiftProd k y * shiftLog k y :=
  Finset.prod_range_succ _ _

theorem shiftProd_ge (hy : 1 ≤ y) : ∀ k, 1 ≤ shiftProd k y
  | 0 => (shiftProd_zero y).ge
  | k + 1 => by
    rw [shiftProd_succ]; nlinarith [shiftProd_ge hy k, shiftLog_ge hy k]

theorem shiftProd_mono (hy : 1 ≤ y) (hyz : y ≤ z) : ∀ k, shiftProd k y ≤ shiftProd k z
  | 0 => by rw [shiftProd_zero, shiftProd_zero]
  | k + 1 => by
    rw [shiftProd_succ, shiftProd_succ]
    exact mul_le_mul (shiftProd_mono hy hyz k) (shiftLog_mono hy hyz k)
      (by linarith [shiftLog_ge hy k]) (by linarith [shiftProd_ge (hy.trans hyz) k])

theorem le_shiftProd (hy : 1 ≤ y) : ∀ k, y ≤ shiftProd (k + 1) y
  | 0 => by rw [shiftProd_succ, shiftProd_zero, one_mul]; exact le_rfl
  | k + 1 => by
    rw [shiftProd_succ]; nlinarith [le_shiftProd hy k, shiftLog_ge hy (k + 1)]

theorem shiftLog_deriv (hy : 1 ≤ y) : ∀ k, HasDerivAt (shiftLog k) (1 / shiftProd k y) y
  | 0 => by rw [shiftProd_zero, div_one]; exact hasDerivAt_id y
  | k + 1 => by
    have h0 := one_pos.trans_le (shiftLog_ge hy k)
    refine (((shiftLog_deriv hy k).log h0.ne').const_add 1).congr_deriv ?_
    rw [shiftProd_succ, div_div]

/-- Logarithmic derivative of the product, between 0 and k. -/
def prodRate (k : ℕ) (y : ℝ) : ℝ := ∑ j ∈ Finset.range k, 1 / shiftProd (j + 1) y

theorem prodRate_succ (k : ℕ) (y : ℝ) :
    prodRate (k + 1) y = prodRate k y + 1 / shiftProd (k + 1) y := Finset.sum_range_succ _ _

theorem shiftProd_deriv (hy : 1 ≤ y) : ∀ k, HasDerivAt (shiftProd k) (shiftProd k y * prodRate k y) y
  | 0 => by
    have : shiftProd 0 = fun _ => 1 := by funext z; simp [shiftProd]
    rw [this]; simpa [prodRate] using hasDerivAt_const y (1 : ℝ)
  | k + 1 => by
    have h0 := one_pos.trans_le (shiftLog_ge hy k)
    have h1 := one_pos.trans_le (shiftProd_ge hy k)
    have h2 := (shiftProd_deriv hy k).mul (shiftLog_deriv hy k)
    have : shiftProd (k + 1) = fun z => shiftProd k z * shiftLog k z :=
      funext fun z => shiftProd_succ k z
    rw [this]
    refine h2.congr_deriv ?_
    simp only [prodRate_succ, shiftProd_succ]
    field_simp

theorem prodRate_mem (hy : 1 ≤ y) (k : ℕ) : 0 ≤ prodRate k y ∧ prodRate k y ≤ k := by
  have h (j : ℕ) : 0 ≤ 1 / shiftProd (j + 1) y ∧ 1 / shiftProd (j + 1) y ≤ 1 := by
    have := shiftProd_ge hy (j + 1)
    exact ⟨by positivity, (div_le_one (by linarith)).mpr this⟩
  refine ⟨Finset.sum_nonneg fun j _ => (h j).1, ?_⟩
  calc _ ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) := Finset.sum_le_sum fun j _ => (h j).2
    _ = k := by simp

/-- -g'/g, between 0 and k + 2. -/
def ladderRate (k : ℕ) (y : ℝ) : ℝ := prodRate k y + 2 / shiftProd (k + 1) y

theorem ladderGen_deriv (hy : 1 ≤ y) (k : ℕ) :
    HasDerivAt (ladderGen k) (-(ladderRate k y * ladderGen k y)) y := by
  have h0 := one_pos.trans_le (shiftLog_ge hy k)
  have h1 := one_pos.trans_le (shiftProd_ge hy k)
  have h2 := ((shiftProd_deriv hy k).mul ((shiftLog_deriv hy k).pow 2)).inv
    (mul_pos h1 (pow_pos h0 2)).ne'
  have : ladderGen k = fun z => (shiftProd k z * shiftLog k z ^ 2)⁻¹ :=
    funext fun z => one_div _
  rw [this]
  refine h2.congr_deriv ?_
  rw [ladderRate, shiftProd_succ]
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

theorem ladderRate_mem (hy : 1 ≤ y) (k : ℕ) : 0 ≤ ladderRate k y ∧ ladderRate k y ≤ k + 2 := by
  have h1 := prodRate_mem hy k
  have h2 := shiftProd_ge hy (k + 1)
  have h3 : 2 / shiftProd (k + 1) y ≤ 2 := div_le_self two_pos.le h2
  have h4 : 0 ≤ 2 / shiftProd (k + 1) y := by positivity
  exact ⟨add_nonneg h1.1 h4, add_le_add h1.2 h3⟩

theorem one_le_of_exp (hy : Real.exp 1 ≤ y) : 1 ≤ y :=
  (Real.one_le_exp zero_le_one).trans hy

theorem shiftLog_lim : ∀ k, Tendsto (shiftLog k) atTop atTop
  | 0 => tendsto_id
  | k + 1 => tendsto_const_nhds.add_atTop (Real.tendsto_log_atTop.comp (shiftLog_lim k))

theorem ladder_tailGen (k : ℕ) : TailGen (ladderGen k) (fun y => 1 / shiftLog k y) := by
  have hp {y : ℝ} (hy : 1 ≤ y) : 0 < shiftProd k y * shiftLog k y ^ 2 := by
    have := shiftLog_ge hy k
    have := shiftProd_ge hy k
    positivity
  refine ⟨fun y hy => one_div_pos.mpr (hp (one_le_of_exp hy)),
    fun y hy => (ladderGen_deriv (one_le_of_exp hy) k).continuousAt.continuousWithinAt, ?_, ?_, ?_⟩
  · intro x hx y _ hxy
    have hx := one_le_of_exp hx
    refine one_div_le_one_div_of_le (hp hx) ?_
    have a1 := shiftLog_ge hx k
    have a2 := shiftProd_ge hx k
    exact mul_le_mul (shiftProd_mono hx hxy k)
      (pow_le_pow_left₀ (by linarith) (shiftLog_mono hx hxy k) 2) (by positivity)
      (by linarith [shiftProd_mono hx hxy k])
  · intro y hy
    have hy := one_le_of_exp hy
    have h0 := one_pos.trans_le (shiftLog_ge hy k)
    have h1 := one_pos.trans_le (shiftProd_ge hy k)
    simp only [one_div]
    refine ((shiftLog_deriv hy k).inv h0.ne').congr_deriv ?_
    unfold ladderGen; field_simp
  · exact (shiftLog_lim k).inv_tendsto_atTop.congr fun y => by simp

theorem ladderDensity_eq (k : ℕ) : ladderDensity k = tailDensity (ladderGen k) := by
  have h (x : ℝ) : 1 / (smoothAbs x * (shiftProd k (Real.log (smoothAbs x)) *
      shiftLog k (Real.log (smoothAbs x)) ^ 2)) = rawTail (ladderGen k) x := by
    unfold rawTail ladderGen
    rw [div_div, mul_comm (smoothAbs x)]
  funext x
  unfold ladderDensity tailDensity
  simp_rw [h]

theorem iterate_log_lim : ∀ k : ℕ, Tendsto (Real.log^[k]) atTop atTop
  | 0 => tendsto_id
  | k + 1 => by
    rw [Function.iterate_succ']; exact Real.tendsto_log_atTop.comp (iterate_log_lim k)

/-- The shift is harmless: ℓ_k(2y) ≤ C log_k y for large y. -/
theorem shiftLog_le_iterate : ∀ k : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ᶠ y in atTop, shiftLog k (2 * y) ≤ C * Real.log^[k] y
  | 0 => ⟨2, by norm_num, Eventually.of_forall fun _ => le_rfl⟩
  | k + 1 => by
    obtain ⟨C, hC, h⟩ := shiftLog_le_iterate k
    refine ⟨2, by norm_num, ?_⟩
    filter_upwards [h, (iterate_log_lim k).eventually_gt_atTop 0, eventually_ge_atTop 1,
      (iterate_log_lim (k + 1)).eventually_ge_atTop (1 + Real.log C)] with y h1 h2 h3 h4
    have h5 := one_pos.trans_le (shiftLog_ge (show 1 ≤ 2 * y by linarith) k)
    have h6 := Real.log_le_log h5 h1
    rw [Real.log_mul (by linarith) h2.ne'] at h6
    rw [Function.iterate_succ', Function.comp] at h4 ⊢
    change 1 + Real.log (shiftLog k (2 * y)) ≤ _
    linarith

theorem shiftLog_smooth {m : WithTop ℕ∞} (hy : 1 ≤ y) : ∀ k, ContDiffAt ℝ m (shiftLog k) y
  | 0 => contDiffAt_id
  | k + 1 => contDiffAt_const.add
    ((shiftLog_smooth hy k).log (one_pos.trans_le (shiftLog_ge hy k)).ne')

theorem shiftProd_smooth {m : WithTop ℕ∞} (hy : 1 ≤ y) : ∀ k, ContDiffAt ℝ m (shiftProd k) y
  | 0 => by
    rw [show shiftProd 0 = fun _ => 1 from funext shiftProd_zero]; exact contDiffAt_const
  | k + 1 => by
    rw [show shiftProd (k + 1) = fun z => shiftProd k z * shiftLog k z from funext (shiftProd_succ k)]
    exact (shiftProd_smooth hy k).mul (shiftLog_smooth hy k)

/-- The ladder densities are smooth, decreasing, symmetric and in H¹(ℝ). -/
theorem ladder_nice (k : ℕ) : NiceDensity (ladderDensity k) := by
  have hp {y : ℝ} (hy : 1 ≤ y) : 0 < shiftProd k y * shiftLog k y ^ 2 :=
    mul_pos (one_pos.trans_le (shiftProd_ge hy k)) (pow_pos (one_pos.trans_le (shiftLog_ge hy k)) 2)
  have hsm (m : ℕ) (y : ℝ) (hy : y ≥ Real.exp 1) : ContDiffAt ℝ m (ladderGen k) y :=
    contDiffAt_const.div ((shiftProd_smooth (one_le_of_exp hy) k).mul
      ((shiftLog_smooth (one_le_of_exp hy) k).pow 2)) (hp (one_le_of_exp hy)).ne'
  rw [ladderDensity_eq]
  refine (ladder_tailGen k).nice (C := k + 2) hsm (fun y hy => ladderGen_deriv (one_le_of_exp hy) k)
    (fun y hy => ?_) fun y hy => ?_
  · have h1 := one_le_of_exp hy
    have h2 (j) := (shiftProd_deriv h1 j).continuousAt
    have h3 (j) : shiftProd j y ≠ 0 := (one_pos.trans_le (shiftProd_ge h1 j)).ne'
    refine ContinuousAt.continuousWithinAt ?_
    refine ((ContinuousAt.add ?_ (continuousAt_const.div (h2 _) (h3 _))).mul
      (ladderGen_deriv h1 k).continuousAt).neg
    exact tendsto_finsetSum _ fun j _ => continuousAt_const.div (h2 _) (h3 _)
  · have h1 := one_le_of_exp hy
    have h2 := ladderRate_mem h1 k
    have h3 : 0 < ladderGen k y := one_div_pos.mpr (hp h1)
    rw [abs_neg, abs_of_nonneg (mul_nonneg h2.1 h3.le)]
    exact mul_le_mul_of_nonneg_right h2.2 h3.le

/-- **The ladder.** For each k ≥ 1 the density 1/(s ℓ_0 ⋯ ℓ_{k-1} ℓ_k²), ℓ_j = ℓ_j(log s), has
m⁻ ≥ c n / log_k n with probability tending to one, where log_k is the k-fold logarithm. -/
theorem ladder_counts {k : ℕ} (hk : 1 ≤ k) : ∃ c > 0, Tendsto (fun n : ℕ =>
    sampleLaw n (tailLaw (ladderDensity k))
      {X | (leastCount (ladderDensity k) X : ℝ) < c * (n / Real.log^[k] n)}) atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ n : ℕ in atTop, n * ladderGen k n ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h1 : (n : ℝ) ≤ shiftProd (1 + j) n := by rw [add_comm]; exact le_shiftProd hn' j
    have h2 : 1 ≤ shiftLog (1 + j) (n : ℝ) ^ 2 := one_le_pow₀ (shiftLog_ge hn' _)
    unfold ladderGen
    rw [mul_one_div, div_le_one (by nlinarith)]
    nlinarith
  have hlarge : Tendsto (fun n : ℕ => (n : ℝ) * (1 / shiftLog k (2 * n))) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => (1 + Real.log (2 * x)) / x) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have e1 : Tendsto (fun x : ℝ => (1 + Real.log 2) / x) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have e2 := e1.add Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
        rw [add_zero] at e2
        refine e2.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with x hx
        rw [Real.log_mul two_ne_zero hx.ne']; simp only [id]; ring
      · filter_upwards [eventually_ge_atTop 1] with x hx
        have := Real.log_nonneg (show 1 ≤ 2 * x by linarith)
        exact div_pos (by linarith) (by linarith)
    refine tendsto_atTop_mono' atTop ?_ (h1.inv_tendsto_nhdsGT_zero.comp hcast)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ 2 * n := by linarith
    have h3 := shiftLog_le_one h2 hk
    have h4 := one_pos.trans_le (shiftLog_ge h2 k)
    simp only [Function.comp, Pi.inv_apply, inv_div]
    rw [div_eq_mul_one_div]
    gcongr
  obtain ⟨c, hc, h⟩ := (ladder_tailGen k).counts hcast zero_le_one hsmall hlarge
  obtain ⟨C, hC, hlog⟩ := shiftLog_le_iterate k
  have hC0 : 0 < C := by linarith
  rw [ladderDensity_eq]
  refine ⟨c / C, by positivity, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_⟩
  filter_upwards [hcast.eventually hlog, eventually_ge_atTop 1,
    hcast.eventually ((iterate_log_lim k).eventually_gt_atTop 0)] with n h1 hn h2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 := one_pos.trans_le (shiftLog_ge (show (1 : ℝ) ≤ 2 * n by linarith) k)
  refine measure_mono fun X hX => lt_of_lt_of_le (show (leastCount (tailDensity (ladderGen k)) X : ℝ) <
    c / C * (n / Real.log^[k] n) from hX) ?_
  calc c / C * ((n : ℝ) / Real.log^[k] n) = c * (n * (1 / (C * Real.log^[k] n))) := by field_simp
    _ ≤ _ := by gcongr

/-- **The ladder for iid data**, in probability and in mean. -/
theorem ladder_counts_iid {k : ℕ} (hk : 1 ≤ k) : ∃ c > 0, ∀ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}, (∀ i, Measurable (Y i)) →
    ProbabilityTheory.iIndepFun Y P → (∀ i, P.map (Y i) = tailLaw (ladderDensity k)) →
    Tendsto (fun n : ℕ => P {w | (leastCount (ladderDensity k) (fun i : Fin n => Y i w) : ℝ) <
        c * (n / Real.log^[k] n)}) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * (n / Real.log^[k] n) / 2) ≤
        ∫⁻ w, (leastCount (ladderDensity k) (fun i : Fin n => Y i w) : ℝ≥0∞) ∂P := by
  obtain ⟨c, hc, h⟩ := ladder_counts hk
  exact ⟨c, hc, fun hY hi hl => iid_counts (ladder_nice k).density h hY hi hl⟩

end OracleCount
