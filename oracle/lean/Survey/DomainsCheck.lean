import Survey.Domains
import JumpRisk.AverageMain
import LineCount.Examples

/-! The hypotheses of `Survey.Domains` hold for a density with a jump, for the exponential density on [0,∞) and for the
normal density on ℝ. Run with `lake env lean oracle/lean/Survey/DomainsCheck.lean`. -/

open MeasureTheory Set Survey

/-- 3/2 on [0,1/2] and 1/2 on (1/2,1]. -/
noncomputable def jump (x : ℝ) : ℝ := if x ≤ 1/2 then 3/2 else 1/2

example : HasRisk jump (fun _ => oracle jump) (C * J jump) := by
  have h : OracleCount.JumpRisk.BVDensity jump := OracleCount.JumpRisk.jump_bv
  refine (jumps.1 _ ⟨h.nonneg, ?_⟩ h.bv).2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]; exact h.mass

/-- The exponential density is in both classes on [0,∞). -/
theorem exp_class (c : Survey.Class) : DensityOn (Ici 0) (fun x => Real.exp (-x)) ∧
    c.On (Ici 0) fun x => Real.exp (-x) := by
  refine ⟨⟨fun x _ => (Real.exp_pos _).le, by
    rw [integral_Ici_eq_integral_Ioi]; exact integral_exp_neg_Ioi_zero⟩, ?_⟩
  cases c with
  | variation =>
    have hm : MonotoneOn (fun x : ℝ => -Real.exp (-x)) (Ici 0) := fun x _ y _ h => by
      simpa using h
    have h := LipschitzWith.id.neg.comp_boundedVariationOn (hm.boundedVariationOn (C := 1) fun x hx => by
      rw [abs_neg, abs_of_pos (Real.exp_pos _)]; simpa using hx)
    change BoundedVariationOn _ _
    simpa [Function.comp_def] using h
  | sobolev =>
    have hi : IntegrableOn (fun x : ℝ => Real.exp (-x)^2) (Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).congr_fun (fun x _ => ?_) measurableSet_Ioi
      simp only
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have hd (x : ℝ) : deriv (fun x : ℝ => Real.exp (-x)) x = -Real.exp (-x) := by
      simpa using ((hasDerivAt_id x).neg.exp).deriv
    have hs : ContDiff ℝ 1 fun x : ℝ => Real.exp (-x) := by fun_prop
    exact ⟨fun a _ b _ => hs.contDiffOn.absolutelyContinuousOnInterval, hi, by simpa only [hd, neg_sq] using hi⟩

example (c : Survey.Class) := (unbounded (.inl rfl) c).1 _ (exp_class c).1 (exp_class c).2

/-- The standard normal density on ℝ. -/
example : HasRiskOn univ (ProbabilityTheory.gaussianPDFReal 0 1) 
    (fun _ => oracleOn univ (ProbabilityTheory.gaussianPDFReal 0 1))
    (C * JOn univ (ProbabilityTheory.gaussianPDFReal 0 1)) := by
  have h := OracleCount.LineCount.normal_h1 (μ := 0) (v := 1) one_ne_zero
  exact ((unbounded (.inr rfl) .sobolev).1 _ ⟨fun x _ => h.density.nonneg x, by simpa using h.density.total⟩
    ⟨fun a _ b _ => h.ac a b, h.density.sq.integrableOn, h.deriv_sq.integrableOn⟩).2

#print axioms jumps
#print axioms unbounded
