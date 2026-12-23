module

public import LineRisk.Risk
public import KernelPilot.Rule

/-! # The Gaussian pilot rule has the sharp risk

`gauss_pilot_rule` assumes that the scaled oracle risk has a limit. By `line_sharp_risk` the limit
exists for every density in H¹(ℝ). So the assumption can be dropped and the limit is explicit. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineRisk
open GeneralPilot SharpRisk
variable {f f' : ℝ → ℝ} {A a : ℝ}

/-- The slope in the class is the derivative almost everywhere. -/
theorem modulus_deriv (h : ModulusClass f f' A a) : ∀ᵐ x, deriv f x = f' x := by
  have hl : LocallyIntegrable f' volume := h.sq.locallyIntegrable (by norm_num)
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hl] with x hx
  have h1 := (hx 0).const_add (f 0)
  have e : (fun y => f 0 + ∫ t in (0:ℝ)..y, f' t) = f := funext fun y => by
    rw [← h.ftc 0 y]; ring
  rw [e] at h1
  exact h1.deriv

/-- A density with a square integrable slope of the class lies in H¹(ℝ). -/
theorem lineH1_of_modulus (hf : SquareDensity f) (h : ModulusClass f f' A a) : LineH1 f := by
  refine ⟨hf, fun x y => ?_, ?_⟩
  · have h1 := (h.intervalIntegrable x y).absolutelyContinuousOnInterval_intervalIntegral
      (c := x) left_mem_uIcc
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => f x) x y :=
      ((LipschitzWith.const (f x)).lipschitzOnWith).absolutelyContinuousOnInterval
    refine (h2.add h1).congr fun z _ => ?_
    have := h.ftc x z
    simp only [Pi.add_apply]
    linarith
  · exact h.sq.integrable_sq.congr ((modulus_deriv h).mono fun x hx => by simp only [hx])

/-- The limit in terms of the slope of the class. -/
theorem lineLimit_modulus (h : ModulusClass f f' A a) :
    lineLimit f = sharpC * ∫ x, (f x * |f' x|)^(2/3:ℝ) :=
  congrArg _ (integral_congr_ae ((modulus_deriv h).mono fun x hx => by simp only [hx]))

/-- The oracle risk of an iid sample on any probability space is the risk under the sample law. -/
theorem oracle_transfer (hf : SquareDensity f) {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hind : iIndepFun X P) (hlaw : ∀ k, P.map (X k) = tailLaw f) :
    ∫ w, lineOracle f (fun k => X k w) ∂P = ∫ x, lineOracle f x ∂sampleLaw n (tailLaw f) := by
  have hm : Measurable fun w => fun k => X k w := measurable_pi_iff.mpr hX
  have he : P.map (fun w => fun k => X k w) = sampleLaw n (tailLaw f) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun k => (hX k).aemeasurable).mp hind]
    congr 1; funext k; exact hlaw k
  rw [← he, integral_map hm.aemeasurable
    (measurable_lineOracle hf.integrable hf.sq).aestronglyMeasurable]

/-- **A data-only rule with the sharp risk.** For tolerances τ n > 0 with n^{2/3} τ n → 0 there are
rules B n, functions of the observations only, that fit the Gaussian kernel estimate with bandwidth
n^{-1/3} log(e n) within τ n. For every density with ∫ f'² < ∞ and
‖f'(·+h) - f'‖₂ ≤ A|h|^a for some 0 < a ≤ 1, n^{2/3} times the expected loss of B n tends to
sharpC ∫ (f |f'|)^{2/3}. Nothing is assumed about the oracle risk. -/
theorem gauss_pilot_sharp {τ : ℕ → ℝ} (hτ : ∀ n, 0 < τ n)
    (htol : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ B : ∀ n, (Fin n → ℝ) → Bins,
      (∀ n X, LineNear (gaussPilot (pilotWidth n) X) X (τ n) (B n X)) ∧
      ∀ {f f' : ℝ → ℝ} {A a : ℝ}, SquareDensity f → ModulusClass f f' A a → 0 < a → a ≤ 1 →
        ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
          [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Fin n → Ω n → ℝ},
        (∀ n k, Measurable (X n k)) → (∀ n, iIndepFun (X n) (P n)) →
        (∀ n k, (P n).map (X n k) = tailLaw f) →
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
          ∫ w, lineLoss f (fun k => X n k w) (B n (fun k => X n k w)) ∂P n) atTop
            (𝓝 (lineLimit f)) := by
  obtain ⟨B, hB, h⟩ := gauss_pilot_rule hτ htol
  refine ⟨B, hB, fun {f f' A a} hf hc ha ha1 {Ω} _ {P} _ {X} hX hind hlaw => ?_⟩
  refine h hf hc ha ha1 hX hind hlaw ?_
  exact (line_sharp_risk (lineH1_of_modulus hf hc)).2.2.2.congr fun n => by
    rw [oracle_transfer hf (hX n) (hind n) (hlaw n)]

end OracleCount.LineRisk
