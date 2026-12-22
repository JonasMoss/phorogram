module

public import KernelPilot.Bandwidth
public import KernelPilot.Oracle

/-! # Histograms fitted to the kernel pilot attain the oracle limit

`pilot_transfer` with the Gaussian kernel estimate as pilot. The pilot error is proved, not assumed.
Integrability of the oracle loss, of the pilot error and of the realized loss is proved as well. The
limit of the normalized oracle risk remains a hypothesis. -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount

theorem integrable_lineOracle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ} {f : ℝ → ℝ} (hf : SquareDensity f) (hX : ∀ k, Measurable (X k)) :
    Integrable (fun w => lineOracle f (fun k => X k w)) P := by
  refine Integrable.of_bound ((measurable_lineOracle hf.integrable hf.sq).comp
    (measurable_pi_iff.mpr hX)).aestronglyMeasurable (∫ x, f x ^ 2) (ae_of_all _ fun w => ?_)
  change ‖lineOracle f (fun k => X k w)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (lineOracle_nonneg _ _)]
  exact lineOracle_le_sq hf.integrable hf.sq hf.nonneg _

theorem gaussPilot_zero (b : ℝ) (X : Fin 0 → ℝ) (x : ℝ) : gaussPilot b X x = 0 := by
  simp [gaussPilot]

theorem pilot_memLp {n : ℕ} (X : Fin n → ℝ) : MemLp (gaussPilot (pilotWidth n) X) 2 volume := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show gaussPilot (pilotWidth 0) X = fun _ => 0 from funext fun x => gaussPilot_zero _ X x]
    exact MemLp.zero
  · exact gaussPilot_memLp (pilotWidth_pos hn) X

/-- **The kernel pilot attains the oracle limit.** Let f be a density with f and f' square integrable
and ‖f'(·+h) - f'‖₂ ≤ A|h|^a, 0 < a ≤ 1. For each n let X n be iid from f, let g be the Gaussian
kernel estimate with bandwidth n^{-1/3} log(e n), and let B n be any fit whose distance ∫ (H-g)² is
within τ n of the infimum over all fits. If n^{2/3} E τ n → 0 and n^{2/3} times the expected oracle
loss tends to ℓ, then n^{2/3} times the expected loss of B n tends to ℓ, and the expected excess is
o(n^{-2/3}). The assumption `hBm` only asks that the realized loss is a random variable. -/
theorem gauss_pilot_transfer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Fin n → Ω n → ℝ} {f f' : ℝ → ℝ} {A a : ℝ}
    (hf : SquareDensity f) (hc : ModulusClass f f' A a) (ha : 0 < a) (ha1 : a ≤ 1)
    (hX : ∀ n k, Measurable (X n k)) (hind : ∀ n, iIndepFun (X n) (P n))
    (hlaw : ∀ n k, (P n).map (X n k) = tailLaw f)
    {B : ∀ n, Ω n → Bins} {τ : ∀ n, Ω n → ℝ} (hτ : ∀ n w, 0 ≤ τ n w)
    (hB : ∀ n w, LineNear (gaussPilot (pilotWidth n) (fun k => X n k w)) (fun k => X n k w)
      (τ n w) (B n w))
    (hBm : ∀ n, AEStronglyMeasurable (fun w => lineLoss f (fun k => X n k w) (B n w)) (P n))
    (hτi : ∀ n, Integrable (τ n) (P n))
    (htol : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) * ∫ w, τ n w ∂P n) atTop (𝓝 0))
    {ℓ : ℝ} (horacle : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) *
      ∫ w, lineOracle f (fun k => X n k w) ∂P n) atTop (𝓝 ℓ)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) * ∫ w, |lineLoss f (fun k => X n k w) (B n w) -
        lineOracle f (fun k => X n k w)| ∂P n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) *
        ∫ w, lineLoss f (fun k => X n k w) (B n w) ∂P n) atTop (𝓝 ℓ) := by
  have hfL : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq hf.integrable.aestronglyMeasurable).mpr hf.sq
  have i₂ (n) := integrable_lineOracle (P := P n) hf (hX n)
  have i₃ (n) : Integrable (fun w => ∫ x,
      (gaussPilot (pilotWidth n) (fun k => X n k w) x - f x) ^ 2) (P n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp_rw [gaussPilot_zero]; exact integrable_const _
    · exact (gauss_risk hf hc ha ha1 hn (pilotWidth_pos hn) (hX n) (hind n) (hlaw n)).1
  have i₁ (n) : Integrable (fun w => lineLoss f (fun k => X n k w) (B n w)) (P n) := by
    refine Integrable.mono' ((((i₂ n).const_mul 3).add ((i₃ n).const_mul 12)).add
      ((hτi n).const_mul 3)) (hBm n) (ae_of_all _ fun w => ?_)
    have h0 := (hB n w).attainment (hτ n w) hfL (pilot_memLp _)
    have p0 := lineLoss_nonneg f (fun k => X n k w) (B n w)
    have p1 := lineOracle_nonneg f (fun k => X n k w)
    have p2 : 0 ≤ ∫ x, (gaussPilot (pilotWidth n) (fun k => X n k w) x - f x) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg p0]
    change _ ≤ 3 * lineOracle f (fun k => X n k w) + 12 * (∫ x,
      (gaussPilot (pilotWidth n) (fun k => X n k w) x - f x) ^ 2) + 3 * τ n w
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h0 2
    rw [Real.sq_sqrt p0] at h1
    refine h1.trans ?_
    have q1 := Real.sq_sqrt p1
    have q2 := Real.sq_sqrt p2
    have q3 := Real.sq_sqrt (hτ n w)
    generalize √(lineOracle f (fun k => X n k w)) = u at *
    generalize √(∫ x, (gaussPilot (pilotWidth n) (fun k => X n k w) x - f x) ^ 2) = v at *
    generalize √(τ n w) = t at *
    rw [← q1, ← q2, ← q3]
    nlinarith [sq_nonneg (u - 2 * v), sq_nonneg (u - t), sq_nonneg (2 * v - t)]
  exact pilot_transfer (P := P) (X := fun n w k => X n k w)
    (G := fun n w => gaussPilot (pilotWidth n) (fun k => X n k w)) (fun n => by positivity) hfL
    (fun n w => pilot_memLp _) hτ hB i₁ i₂ i₃ hτi horacle
    (pilot_error hf hc ha ha1 hX hind hlaw) htol

end OracleCount
