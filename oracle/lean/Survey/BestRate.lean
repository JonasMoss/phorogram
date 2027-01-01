import Survey.Poles
import TameRate

/-! # The rate of the best bins for every tame density

The mean loss of the best bins is of order Mₙ = ∫ min{f², n^(-2/3) (f|f'|)^(2/3)}, also if J(f) is infinite. At the pole
x^(-β) this gives a rate for each β < 1/2. No sample-dependent choice of bins does better, even with f known. -/

open MeasureTheory Set Filter FirstOrder OracleCount
open scoped Topology
noncomputable section
namespace Survey

/-- a(n) lies between two positive multiples of b(n) for all large n. -/
def SameOrder (a b : ℕ → ℝ) : Prop := ∃ c A : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * b n ≤ a n ∧ a n ≤ A * b n

/-- The smaller one of f² and n^(-2/3) (f|f'|)^(2/3). -/
def smaller (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := min (f x ^ 2) ((n:ℝ)^(-(2/3):ℝ) * (f x * |deriv f x|)^(2/3:ℝ))

/-- Mₙ, the integral of `smaller`. -/
def M (f : ℝ → ℝ) (n : ℕ) : ℝ := ∫ x in (0:ℝ)..1, smaller f n x

/-- The mean loss of the best bins after the data. -/
def bestRisk (f : ℝ → ℝ) (n : ℕ) : ℝ := ∫ X, oracle f X ∂samples f n

/-- f is constant between finitely many points of [0,1]. -/
def PiecewiseConstant (f : ℝ → ℝ) : Prop := ∃ E : Finset ℝ, ∀ a b, 0 ≤ a → a < b → b ≤ 1 →
  Disjoint (Ioo a b) (E : Set ℝ) → ∃ c, ∀ x ∈ Ioo a b, f x = c

theorem order_iff {f : ℝ → ℝ} (h : TameRate.HasOrder f) :
    SameOrder (bestRisk f) (M f) ∧ SameOrder (fixedRisk f) (M f) := by
  obtain ⟨h1, h2⟩ := h.both
  have e : M f = TameRate.M f := rfl
  have e1 : bestRisk f = fun n => ∫ X, GeneralPilot.oracleLoss f X ∂GeneralPilot.sampleLaw f n := by
    funext n; simp only [bestRisk, oracle_eq, samples_eq]
  have e2 : fixedRisk f = TameRisk.fixedLoss f := funext (fixedRisk_eq f)
  rw [e, e1, e2]
  exact ⟨h1, h2⟩

/-- **The rate for every tame density.** Let f be a density on [0,1] with ∫f² finite, definable in an o-minimal structure
on the reals, and not piecewise constant. Then the mean loss of the best bins after the data and that of the best bins
before the data are both of order Mₙ. -/
theorem best_rate.{u, v} (L : FirstOrder.Language.{u, v}) [L.Structure ℝ] (hL : TameBins.OMinimal L) {f : ℝ → ℝ}
    (hf : TameBins.DefinableFun L f) (h0 : ∀ x, 0 ≤ f x) (h2 : MemLp f 2 (volume.restrict (Ioc 0 1)))
    (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hne : ¬ PiecewiseConstant f) :
    SameOrder (bestRisk f) (M f) ∧ SameOrder (fixedRisk f) (M f) :=
  order_iff (TameRate.tame_order hL hf h0 h2 h1 hne)

/-- **If ∫f² is infinite**, then Mₙ is infinite, and so is the loss of every histogram at every sample. -/
theorem best_rate_infinite.{u, v} (L : FirstOrder.Language.{u, v}) [L.Structure ℝ] (hL : TameBins.OMinimal L)
    {f : ℝ → ℝ} (hf : TameBins.DefinableFun L f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∫ x in (0:ℝ)..1, f x = 1)
    (h2 : ¬ MemLp f 2 (volume.restrict (Ioc 0 1))) {n : ℕ} (hn : 0 < n) :
    ∫⁻ x in Ioc (0:ℝ) 1, ENNReal.ofReal (smaller f n x) = ⊤ ∧
    ∀ (X : Sample n) (B : Bins), ∫⁻ x in Ioc (0:ℝ) 1, ENNReal.ofReal ((hist X B x - f x)^2) = ⊤ := by
  refine ⟨TameRate.low_top hL hf h0 h1 hn h2, fun X B => ?_⟩
  refine TameRate.loss_top (TameRisk.tamePieces L hL f hf).1 ?_ h2
  exact memLp_finsetSum _ fun e _ => (memLp_const _).indicator measurableSet_Ico.nullMeasurableSet

/-- **The best bins at a pole.** Let f(x) = (1-β) x^(-β) on (0,1], with 0 < β < 1/2. After the data and before the data
the mean loss of the best bins is of order n^(-2/3) for β < 1/4, n^(-2/3) log n for β = 1/4, and n^(-(1-2β)/(1-β)) for
β > 1/4. -/
theorem best_poles {β : ℝ} (h0 : 0 < β) (h1 : β < 1/2) :
    (β < 1/4 → SameOrder (bestRisk (pole β)) (fun n => (n:ℝ)^(-(2/3):ℝ)) ∧
      SameOrder (fixedRisk (pole β)) (fun n => (n:ℝ)^(-(2/3):ℝ))) ∧
    (β = 1/4 → SameOrder (bestRisk (pole β)) (fun n => (n:ℝ)^(-(2/3):ℝ) * Real.log n) ∧
      SameOrder (fixedRisk (pole β)) (fun n => (n:ℝ)^(-(2/3):ℝ) * Real.log n)) ∧
    (1/4 < β → SameOrder (bestRisk (pole β)) (fun n => (n:ℝ)^(-((1-2*β)/(1-β)))) ∧
      SameOrder (fixedRisk (pole β)) (fun n => (n:ℝ)^(-((1-2*β)/(1-β))))) := by
  obtain ⟨a, b⟩ := order_iff (TameRate.pow_order h0 h1)
  have key {d : ℕ → ℝ} (h : TameRate.SameOrder (TameRate.M (pole β)) d) :
      SameOrder (bestRisk (pole β)) d ∧ SameOrder (fixedRisk (pole β)) d :=
    ⟨TameRate.SameOrder.trans a h (TameRate.M_nonneg h1), TameRate.SameOrder.trans b h (TameRate.M_nonneg h1)⟩
  refine ⟨fun h => key (TameRate.M_weak h0 h), fun h => ?_, fun h => key (TameRate.M_strong h h1)⟩
  subst h
  exact key TameRate.M_log

/-- **Every choice of bins.** If the best bins have a mean loss of order b, then all bins that depend on the sample in any
way, also on f, have a mean loss of at least a multiple of b. The mean is an upper integral, so the choice need not be
measurable. -/
theorem every_choice {f : ℝ → ℝ} {b : ℕ → ℝ} (h : SameOrder (bestRisk f) b) : ∃ c > 0, ∀ᶠ n in atTop,
    ∀ B : Sample n → Bins, (∀ X, IsPartition (B X)) →
      ENNReal.ofReal (c * b n) ≤ ∫⁻ X, ENNReal.ofReal (loss f (hist X (B X))) ∂samples f n := by
  obtain ⟨c, A, hc, h⟩ := h
  refine ⟨c, hc, h.mono fun n hn B hB => ?_⟩
  have h0 (X : Sample n) (D : Bins) : 0 ≤ loss f (hist X D) :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have h1 : ENNReal.ofReal (bestRisk f n) ≤ ∫⁻ X, ENNReal.ofReal (oracle f X) ∂samples f n := by
    by_cases hi : Integrable (fun X => oracle f X) (samples f n)
    · exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun X => Real.iInf_nonneg fun D => h0 X D)).le
    · rw [bestRisk, integral_undef hi, ENNReal.ofReal_zero]; exact zero_le
  refine (ENNReal.ofReal_le_ofReal hn.1).trans (h1.trans (lintegral_mono fun X => ?_))
  exact ENNReal.ofReal_le_ofReal (ciInf_le ⟨0, by rintro _ ⟨D, rfl⟩; exact h0 X D⟩ (⟨B X, hB X⟩ : partitions))

end Survey
