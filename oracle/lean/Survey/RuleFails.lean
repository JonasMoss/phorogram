import Survey.RoughRate
import RuleFails.Main

/-! # No rule at the border

Under condition (A) the best bins after the data have the limit C J, by `OracleCount.RoughRisk.bestBins`.
No rule has this limit for all these densities. This is Theorem 3 of oracle/explore/rule-for-rough-densities.md. The
densities of `Survey.log_needed` depend on n. Here one density serves all n. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Survey
open OracleCount

/-- A density on [0,1] between 1/2 and 3/2 for which the best bins have J = 0: f and f² have condition (A), the slope is 0
almost everywhere, and the best bins after the data have a mean loss of smaller order than n^(-2/3). -/
structure EasyForBins (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bounds : ∀ x, 1/2 ≤ f x ∧ f x ≤ 3/2
  mass : ∫ x in (0:ℝ)..1, f x = 1
  conditionA : ConditionA f
  conditionA_sq : ConditionA fun x => f x ^ 2
  slope : ∀ᵐ x ∂volume.restrict (Ioc 0 1), IsSlope f x 0
  J_zero : J f = 0
  best : HasRisk f (fun _ => oracle f) 0

theorem conditionA_of {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 1)) (h : RoughRisk.NoGather g) : ConditionA g :=
  fun ε hε => by
    obtain ⟨η, hη, h⟩ := h ε hε
    refine ⟨η, hη, fun S hS hl => ?_⟩
    rw [roughSum_eq hg hS]
    exact h S ⟨hS.inside, hS.disjoint⟩ hl

/-- **No rule at the border.** Take one estimator h n for each sample size n: any measurable function of the sample and the
place. There is one density f, as in `EasyForBins`, at which n^(2/3) times its mean loss is not bounded in n. -/
theorem rule_fails (h : ∀ n, Sample n → ℝ → ℝ) (hm : ∀ n, Measurable (Function.uncurry (h n))) :
    ∃ f, EasyForBins f ∧
      limsup (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
        ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((h n X x - f x)^2)) ∂samples f n) atTop = ⊤ := by
  obtain ⟨f, fm, fb, mf, hA, hA2, hs, hl, hb⟩ := RuleFails.rule_fails hm
  have f0 (x) : 0 ≤ f x := by linarith [(fb x).1]
  have hi (k : ℕ) : IntegrableOn (fun x => f x ^ k) (Ioc 0 1) :=
    (integrable_const ((3/2:ℝ)^k)).mono' (fm.pow_const k).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (f0 x) k)]; exact pow_le_pow_left₀ (f0 x) (fb x).2 k)
  have hq : SquareRisk.QDens f := qdens_iff.mpr ⟨fm, f0, mf, hi 4⟩
  have hB : JumpRisk.BDens f (3/2) := ⟨fm, f0, fun x => (fb x).2, mf⟩
  refine ⟨f, ⟨fm, fb, mf, conditionA_of (by simpa using hi 1) hA, conditionA_of (hi 2) hA2, hs, ?_, hasRisk_iff.mpr ⟨?_, ?_⟩⟩, ?_⟩
  · rw [J, intervalIntegral.integral_of_le zero_le_one]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hs] with x hx
    have : deriv f x = 0 := by
      by_cases hd : DifferentiableAt ℝ f x
      · exact (RoughRisk.slopeAt_of_hasDerivAt hd.hasDerivAt).unique hx hB
      · exact deriv_zero_of_not_differentiableAt hd
    rw [this]; simp
  · simp only [show ∀ n, (oracle f : Sample n → ℝ) = GeneralPilot.oracleLoss f from fun n => funext (oracle_eq f)]
    exact .of_forall fun n => hq.oracle_integrable n
  · simp only [oracle_eq]; exact hb
  · simp only [samples_eq, unit_eq]; exact hl

/-- **No histogram rule at the border.** Every rule that computes bins from the sample has a density f as in `EasyForBins`
at which n^(2/3) times its mean loss is not bounded. For this f the best bins have the limit C J = 0, and the rule has no
limit. -/
theorem histogram_rule_fails {B : ∀ n, Sample n → Bins} (hB : IsRule B) :
    ∃ f, EasyForBins f ∧
      limsup (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
        ∫⁻ X, ENNReal.ofReal (loss f (hist X (B n X))) ∂samples f n) atTop = ⊤ ∧
      ∀ c, ¬ HasRisk f (fun n X => loss f (hist X (B n X))) c := by
  have hm (n : ℕ) : Measurable (Function.uncurry fun (X : Sample n) x => hist X (B n X) x) := by
    intro s hs
    have e : (Function.uncurry fun (X : Sample n) x => hist X (B n X) x) ⁻¹' s =
        ⋃ b ∈ range (B n), (Prod.fst ⁻¹' {X | B n X = b}) ∩ (Function.uncurry fun (X : Sample n) x => hist X b x) ⁻¹' s := by
      ext z
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop, Function.uncurry]
      exact ⟨fun hz => ⟨B n z.1, ⟨z.1, rfl⟩, rfl, hz⟩, fun ⟨b, _, hb, hz⟩ => by rwa [hb]⟩
    rw [e]
    refine MeasurableSet.biUnion (hB.countable n) fun b _ => (measurable_fst (hB.event n b)).inter ?_
    simp only [hist_eq]
    exact GeneralPilot.histogram_joint n b hs
  obtain ⟨f, hf, hl⟩ := rule_fails _ hm
  have f2 : MemLp f 2 (volume.restrict (Icc 0 1)) := MemLp.of_bound hf.meas.aestronglyMeasurable (3/2) (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (by linarith [(hf.bounds x).1])]; exact (hf.bounds x).2)
  have e (n : ℕ) (X : Sample n) : ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2) =
      ENNReal.ofReal (loss f (hist X (B n X))) := by
    have h : MemLp (hist X (B n X)) 2 (volume.restrict (Icc 0 1)) := by
      rw [unit_eq, hist_eq]; exact GeneralPilot.histogram_memLp X (B n X)
    rw [loss, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact (ofReal_integral_eq_lintegral_ofReal (h.sub f2).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).symm
  simp only [e] at hl
  refine ⟨f, hf, hl, fun c hc => ?_⟩
  have h1 := hc.2.eventually_le_const (lt_add_one c)
  refine absurd hl (ne_of_lt (lt_of_le_of_lt (limsup_le_of_le (a := ENNReal.ofReal (c+1)) (by isBoundedDefault) ?_)
    ENNReal.ofReal_lt_top))
  filter_upwards [h1, hc.1] with n h1 h2
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun X =>
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h1

end Survey
