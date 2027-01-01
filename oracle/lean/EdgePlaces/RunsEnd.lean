module

public import EdgePlaces.BinsEnd
public import PseudoRegular.RunLaw
import Mathlib.Tactic

/-! # Many runs: `ends_limit` with p = 5

As in `BinsEnd`, with the price U of a run for the price P of a bin (`runs_law_end`). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.EdgePlaces
open GeneralPilot SharpRisk GridGeneral ScoreWeight Budget PseudoRegular
variable {f : ℝ → ℝ} {c ν t : ℝ}

theorem run_int (h : H1Density f) (ht : 0 ≤ t) :
    Integrable (fun x => theta f x * f x * priceU (t / f x)) unitVol := by
  have h1 : Integrable (fun x => (f x * |deriv f x|)^(2/3:ℝ) * priceU (t / f x)) unitVol :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (run_integrable h ht)
  exact h1.congr ((theta_mul h).mono fun x hx => by dsimp only; rw [hx])

theorem runG_theta (h : H1Density f) (t : ℝ) :
    ∫ x, theta f x * f x * priceU (t / f x) ∂unitVol = runG f t := by
  rw [runG, unit_integral]
  exact integral_congr_ae ((theta_mul h).mono fun x hx => by dsimp only; rw [hx])

theorem runs_leastLoss (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hν : 0 < ν) :
    leastLoss f (conj priceU) ν = ENNReal.ofReal (capG f ν) := by
  obtain ⟨t, ht, hm, hmass⟩ := positive_max h (by push Not at hne; exact hne) hν
  rw [capG_eq ht.le hm, ← runG_theta h]
  refine leastLoss_conj h priceU_concave (fun a ha b hb hab => priceU_mono ha hb hab)
    (priceU_nonneg le_rfl) hν ht (run_int h ht.le) ?_
  rw [← hmass, unit_integral]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : f x = 0
  · simp [startDens, theta, hx]
  · simp only [theta, slopeAt, startDens, sq_abs, hx, ite_false]

theorem RunLaw.curve (hP : RunLaw c) : EndLaw (conj priceU) sharpC (5^5/6^6 * c^6) 5 := by
  obtain ⟨-, K, -, -, hK⟩ := priceU_order
  exact conj_end (priceP_zero ▸ priceP_nonneg le_rfl) priceU_zero hP.pos hP hK
    fun s h hs hh => (priceU_le_priceP hs).trans (price_bin hs hh)

/-- The end for runs, for the constant c of the price of a run. -/
theorem runs_law_end (hP : RunLaw c) (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    (edgeInt f 5 ≠ ⊤ → Tendsto (fun ν : ℝ => ν^5 * (capG f ν - Tolerance.oracleC f)) atTop
      (𝓝 (5^5/6^6 * c^6 * (edgeInt f 5).toReal^6))) ∧
    (edgeInt f 5 = ⊤ →
      Tendsto (fun ν : ℝ => ν^5 * (capG f ν - Tolerance.oracleC f)) atTop atTop) :=
  fifth_end (RunLaw.curve hP) h fun _ hν =>
    ⟨(runG_nonneg h le_rfl).trans (capG_ge_zero h hν), runs_leastLoss h hne hν⟩

end OracleCount.EdgePlaces
