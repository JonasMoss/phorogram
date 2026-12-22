module

public import KernelPilot.Transfer

/-! # A rule that depends on the data only

Measurable near-minimizers for the kernel pilot exist, so the measurability assumption in
`gauss_pilot_transfer` can be met. The rule below uses neither f nor its smoothness. -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount

theorem gaussKernel_integrable {b : ℝ} (hb : 0 < b) : Integrable (gaussKernel b) := by
  have h := (integrable_exp_neg_mul_sq (show 0 < 1 / (2 * b ^ 2) by positivity)).div_const
    (b * √(2 * Real.pi))
  refine h.congr (ae_of_all _ fun u => ?_)
  unfold gaussKernel
  simp only
  congr 2
  field_simp

theorem pilot_integrable {n : ℕ} (X : Fin n → ℝ) : Integrable (gaussPilot (pilotWidth n) X) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show gaussPilot (pilotWidth 0) X = fun _ => 0 from funext fun x => gaussPilot_zero _ X x]
    exact integrable_zero _ _ _
  · exact (integrable_finsetSum _ fun k _ =>
      (gaussKernel_integrable (pilotWidth_pos hn)).comp_sub_right (X k)).div_const _

theorem pilot_continuous (n : ℕ) :
    Continuous fun p : (Fin n → ℝ) × ℝ => gaussPilot (pilotWidth n) p.1 p.2 := by
  have := gaussKernel_continuous (pilotWidth n)
  unfold gaussPilot
  fun_prop

/-- **A data-only rule that attains the oracle limit.** For tolerances τ n > 0 with n^{2/3} τ n → 0
there is a sequence of rules B n, each a function of the n observations only, such that B n X is
within τ n of the best fit to the Gaussian kernel estimate with bandwidth n^{-1/3} log(e n), and as
follows. Let f be any density with f' square integrable and ‖f'(·+h) - f'‖₂ ≤ A|h|^a for some
0 < a ≤ 1. If n^{2/3} times the expected oracle loss tends to ℓ, then n^{2/3} times the expected loss
of B n tends to ℓ as well. -/
theorem gauss_pilot_rule {τ : ℕ → ℝ} (hτ : ∀ n, 0 < τ n)
    (htol : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) * τ n) atTop (𝓝 0)) :
    ∃ B : ∀ n, (Fin n → ℝ) → Bins,
      (∀ n X, LineNear (gaussPilot (pilotWidth n) X) X (τ n) (B n X)) ∧
      ∀ {f f' : ℝ → ℝ} {A a ℓ : ℝ}, SquareDensity f → ModulusClass f f' A a → 0 < a → a ≤ 1 →
        ∀ {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
          [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Fin n → Ω n → ℝ},
        (∀ n k, Measurable (X n k)) → (∀ n, iIndepFun (X n) (P n)) →
        (∀ n k, (P n).map (X n k) = tailLaw f) →
        Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) *
          ∫ w, lineOracle f (fun k => X n k w) ∂P n) atTop (𝓝 ℓ) →
        Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) *
          ∫ w, lineLoss f (fun k => X n k w) (B n (fun k => X n k w)) ∂P n) atTop (𝓝 ℓ) := by
  have hB (n : ℕ) := exists_measurable_fit (g := gaussPilot (n := n) (pilotWidth n)) pilot_integrable
    (fun X => (pilot_memLp X).integrable_sq)
    ((pilot_continuous n).pow 2).stronglyMeasurable.integral_prod_right'.measurable
    (fun l r => ((pilot_continuous n).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ico l r))).measurable) (hτ n)
  choose B hB hBm using hB
  refine ⟨B, hB, fun {f f' A a ℓ} hf hc ha ha1 {Ω} _ {P} _ {X} hX hind hlaw horacle => ?_⟩
  refine (gauss_pilot_transfer (P := P) hf hc ha ha1 hX hind hlaw (B := fun n w => B n fun k => X n k w)
    (τ := fun n _ => τ n) (fun n _ => (hτ n).le) (fun n w => hB n _) (fun n => ?_)
    (fun n => integrable_const _) ?_ horacle).2
  · exact ((hBm n f hf.integrable hf.sq).comp (measurable_pi_iff.mpr (hX n))).aestronglyMeasurable
  · simpa using htol

end OracleCount
