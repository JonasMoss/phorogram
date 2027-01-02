module

public import EdgePlaces.RunsEnd
import Mathlib.Tactic

/-! # From the run price law to the exact fifth power coefficient

Both steps are the general ones for a price: `dens_gain_law` and `runs_law_end`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk Budget Tolerance PriceLimit

variable {f : ℝ → ℝ} {c : ℝ}

/-- The gain at x, scaled by t^{-5/6}. -/
theorem extraD_scaled {x : ℝ} (hx : 0 ≤ f x) (ht : 0 < t) : t^(-(5/6):ℝ) * extraD f t x =
    qDens f x * ((t / f x)^(-(5/6):ℝ) * (priceU (t / f x) - SharpRisk.sharpC)) :=
  dens_scaled priceU hx ht

/-- **The gain of a small price**: G*(t) - G*(0) is about c Q t^{5/6}. -/
theorem RunLaw.gain (hP : RunLaw c) (h : H1Density f) (hQ : budgetQ f ≠ ⊤) :
    Tendsto (fun t : ℝ => t^(-(5/6):ℝ) * (runG f t - oracleC f)) (𝓝[>] 0)
      (𝓝 (c * (budgetQ f).toReal)) := by
  unfold oracleC
  rw [← runG_free]
  obtain ⟨-, K, -, -, hK⟩ := priceU_order
  refine (dens_gain_law hP (fun s hs => priceU_zero ▸ priceU_mono (mem_Ici.2 le_rfl) hs hs) hK h
    (fun t ht => ?_) hQ).congr' ?_
  · refine ((run_integrable h ht.le).sub (run_integrable h le_rfl)).congr fun x _ => ?_
    simp only [zero_div, priceU_zero, mul_sub]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [runG_gain h (le_of_lt ht)]

/-! ### The supremum -/

/-- The bound for all prices, with a constant that does not depend on f. -/
theorem run_gain_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ f : ℝ → ℝ, H1Density f → budgetQ f ≠ ⊤ → ∀ t, 0 ≤ t →
    runG f t - runG f 0 ≤ K * (budgetQ f).toReal * t^(5/6:ℝ) := by
  obtain ⟨-, K, -, -, hK⟩ := priceU_order
  exact ⟨max K 0, le_max_right _ _, fun f h hQ t ht => extra_le (fun s hs => (hK s hs).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (le_max_right _ _) h hQ ht⟩

/-- The bounds for small prices that follow from `RunLaw.gain`. -/
theorem run_gain_near {a κ κ' : ℝ} (h : Tendsto (fun t : ℝ => t^(-(5/6):ℝ) *
    (runG f t - runG f 0)) (𝓝[>] 0) (𝓝 a)) (hκ : κ < a) (hκ' : a < κ') :
    ∃ r : ℝ, 0 < r ∧ ∀ t, 0 < t → t ≤ r → κ * t^(5/6:ℝ) ≤ runG f t - runG f 0 ∧
      runG f t - runG f 0 ≤ κ' * t^(5/6:ℝ) :=
  EdgePlaces.price_near h hκ hκ'

/-- **Many runs, the exact limit.** If U(s) - U(0) is about c s^{5/6} and Q is finite, then the loss
constant capG(l) with l n^{1/3} runs exceeds the constant O of the oracle by about
5^5/6^6 c^6 Q^6 l^{-5}. -/
theorem RunLaw.fifth (hP : RunLaw c) (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hQ : budgetQ f ≠ ⊤) : Tendsto (fun l : ℝ => l^5 * (capG f l - oracleC f)) atTop
      (𝓝 (5^5/6^6 * c^6 * (budgetQ f).toReal^6)) := by
  rw [← EdgePlaces.edgeInt_five h] at hQ ⊢
  exact (EdgePlaces.runs_law_end hP h (by push Not; exact hne)).1 hQ

end OracleCount.PseudoRegular
