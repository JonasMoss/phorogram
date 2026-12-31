import TwoNormal.PinBClt
import PricedTree.Field
import Mathlib.Tactic

/-! # A binomial number and a normal variable on one space

For a large number of trials the squares of the standardized binomial number and of a normal
variable are close in the mean, uniformly over the chance of a success away from 0 and 1. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace OracleCount.OneFraction
open TwoNormal PricedTree

/-- The standardized number of successes in N trials. -/
def st (q : ℝ) (N : ℕ) (a : ℕ) : ℝ := (√(N*(q*(1-q))))⁻¹*((a:ℝ) - N*q)

abbrev γ : Measure ℝ := gaussianReal 0 1

/-- The map Q sends the normal law to the law of the standardized number. -/
structure Couple (q : ℝ) (N : ℕ) (Q : ℝ → ℝ) : Prop where
  meas : Measurable Q
  int : ∀ f : ℝ → ℝ, Measurable f → Integrable (fun z => f (Q z)) γ
  mean : ∀ f : ℝ → ℝ, Measurable f → ∫ z, f (Q z) ∂γ = binMean q N fun a => f (st q N a)

theorem st_sq {q : ℝ} {N : ℕ} (h : 0 < N*(q*(1-q))) (a : ℕ) :
    st q N a^2 = ((a:ℝ)-N*q)^2/(N*(q*(1-q))) := by
  unfold st; rw [mul_pow, inv_pow, Real.sq_sqrt h.le]; ring

theorem couple_exists {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ q, η ≤ q → q ≤ 1-η →
    ∃ Q, Couple q N Q ∧ ∫ z, |Q z^2 - z^2| ∂γ ≤ ε := by
  by_contra! hc
  have hc' (i : ℕ) := hc (i+1) (Nat.succ_pos i)
  choose N hN q hq1 hq2 hbad using hc'
  have v0 (i : ℕ) : 0 < q i*(1-q i) := mul_pos (by linarith [hq1 i]) (by linarith [hq2 i])
  have v1 (i : ℕ) : η*η ≤ q i*(1-q i) := mul_le_mul (hq1 i) (by linarith [hq2 i]) hη.le (by linarith [hq1 i])
  have n0 (i : ℕ) : (0:ℝ) < N i := by exact_mod_cast (Nat.succ_pos i).trans_le (hN i)
  have nv (i : ℕ) : 0 < N i*(q i*(1-q i)) := mul_pos (n0 i) (v0 i)
  have h0 (i : ℕ) : 0 ≤ q i := by linarith [hq1 i]
  have h1 (i : ℕ) : q i ≤ 1 := by linarith [hq2 i]
  let c (i : ℕ) : ℝ := (√(N i*(q i*(1-q i))))⁻¹
  have hcl : Tendsto c atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
    refine tendsto_atTop_mono (f := fun i : ℕ => (η*η)*(i:ℝ)) (fun i => ?_)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
    have a : (i:ℝ) ≤ N i := by exact_mod_cast (Nat.le_succ i).trans (hN i)
    rw [mul_comm]
    exact mul_le_mul a (v1 i) (by positivity) (n0 i).le
  have hV : Tendsto (fun i => N i*(q i*(1-q i))*c i^2) atTop (𝓝 ((1:ℝ≥0):ℝ)) := by
    refine tendsto_const_nhds.congr fun i => ?_
    simp only [c]
    rw [inv_pow, Real.sq_sqrt (nv i).le, mul_inv_cancel₀ (nv i).ne']; rfl
  let P (i : ℕ) : Measure ℝ := binLaw (q i) (N i) (st (q i) (N i))
  have hs := normal_mono 0 (V := 1) one_ne_zero
  have hct := normal_cont 0 (V := 1) one_ne_zero
  have hP (x : ℝ) : Tendsto (fun i => ProbabilityTheory.cdf (P i) x) atTop (𝓝 (ProbabilityTheory.cdf γ x)) := by
    have h2 : Tendsto (β := ProbabilityMeasure ℝ) (fun i => ⟨P i, inferInstance⟩) atTop
        (𝓝 ⟨γ, inferInstance⟩) := by
      refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
      have h3 := bin_char h0 h1 hcl hV (β := fun _ => 0) (b := 0) tendsto_const_nhds t
      have e : charFun γ t = Complex.exp ((t * (0:ℝ) : ℝ) * Complex.I) *
          (Real.exp (-(((1:ℝ≥0):ℝ) * t ^ 2 / 2)) : ℝ) := by
        rw [charFun_gaussianReal, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      change Tendsto (fun i => charFun (P i) t) atTop (𝓝 (charFun γ t))
      rw [e]
      refine h3.congr fun i => ?_
      rw [binLaw_char (h0 i) (h1 i)]; simp only [st, c, add_zero]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have h3 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h2 (E := Iic x)
      (by rw [frontier_Iic]; exact measure_singleton (μ := γ) x)
    have h4 := (ENNReal.tendsto_toReal (measure_ne_top γ (Iic x))).comp h3
    rw [cdf_eq_real]
    exact h4.congr fun i => (cdf_eq_real (P i) x).symm
  let Q (i : ℕ) : ℝ → ℝ := quant γ (P i)
  have mQ (i : ℕ) : Measurable (Q i) := quant_meas hs
  have lQ (i : ℕ) : γ.map (Q i) = P i := quant_law hs hct
  have tQ (x : ℝ) : Tendsto (fun i => Q i x) atTop (𝓝 x) := quant_tendsto hs hP x
  let G (i : ℕ) : Finset ℝ := (Finset.range (N i + 1)).image (st (q i) (N i))
  have vals (i : ℕ) : ∀ᵐ x ∂γ, Q i x ∈ G i := by
    refine ae_of_ae_map (mQ i).aemeasurable ?_
    rw [lQ]
    refine (ae_map_iff (measurable_binZ _ _ _).aemeasurable (G i).measurableSet).2
      (.of_forall fun X => ?_)
    refine Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le ?_))
    simpa using (inside X (Ico 0 (q i))).card_le_univ
  have hQ (i : ℕ) : Couple (q i) (N i) (Q i) := by
    refine ⟨mQ i, fun f hf => ?_, fun f hf => ?_⟩
    · refine (integrable_const (∑ z ∈ G i, |f z|)).mono' (hf.comp (mQ i)).aestronglyMeasurable ?_
      filter_upwards [vals i] with x hx
      exact Finset.single_le_sum (f := fun z => |f z|) (fun _ _ => abs_nonneg _) hx
    · rw [← binLaw_mean (h0 i) (h1 i) _ _ hf, ← integral_map (mQ i).aemeasurable
        hf.aestronglyMeasurable, lQ]
  have i2 (i : ℕ) : Integrable (fun z => Q i z^2) γ := (hQ i).int (fun x => x^2) (by fun_prop)
  have m2 (i : ℕ) : ∫ z, Q i z^2 ∂γ = 1 := by
    rw [(hQ i).mean (fun x => x^2) (by fun_prop)]
    simp only [st_sq (nv i), div_eq_inv_mul]
    have := binMean_smul (q i) (N i) (N i*(q i*(1-q i)))⁻¹ fun a => ((a:ℝ)-N i*q i)^2
    simp only [smul_eq_mul] at this
    rw [this, bin_var, mul_assoc, inv_mul_cancel₀ (nv i).ne']
  have i3 (i : ℕ) : Integrable (fun z => min (Q i z^2) (z^2)) γ := (i2 i).inf sq_int
  have hm : Tendsto (fun i => ∫ z, min (Q i z^2) (z^2) ∂γ) atTop (𝓝 (∫ z : ℝ, z^2 ∂γ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => z^2) (fun i => (i3 i).aestronglyMeasurable)
      sq_int (fun i => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]; exact min_le_right _ _
    · have h := ((tQ z).pow 2).min (tendsto_const_nhds (x := z^2))
      rwa [min_self] at h
  have e (i : ℕ) : ∫ z, |Q i z^2 - z^2| ∂γ = 2 - 2*∫ z, min (Q i z^2) (z^2) ∂γ := by
    have h2 : (fun z => |Q i z^2 - z^2|) = fun z => Q i z^2 + z^2 - 2*min (Q i z^2) (z^2) := by
      funext z
      rcases le_total (Q i z^2) (z^2) with h | h
      · rw [abs_of_nonpos (by linarith), min_eq_left h]; ring
      · rw [abs_of_nonneg (by linarith), min_eq_right h]; ring
    have h3 : ∫ z, (Q i z^2 + z^2) ∂γ = 2 := by
      rw [integral_add (i2 i) sq_int, m2, sq_mean]; norm_num
    rw [h2]
    refine (integral_sub ((i2 i).add sq_int) ((i3 i).const_mul 2)).trans ?_
    rw [integral_const_mul]
    exact congrArg (· - _) h3
  rw [sq_mean] at hm
  obtain ⟨i, hi⟩ := (hm.eventually (lt_mem_nhds (show 1-ε/2 < 1 by linarith))).exists
  have := hbad i (Q i) (hQ i)
  rw [e] at this
  linarith
end OracleCount.OneFraction
