module

public import PseudoRegular.RareCount
public import PseudoRegular.StartCount
import Mathlib.Tactic

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

open scoped Topology ENNReal
open GeneralPilot Budget
open BudgetPilot (Rule)

variable {f : ℝ → ℝ} {l : ℝ} {K : ℕ → ℕ} {B : Rule}

theorem priceU_order :
    ∃ c K : ℝ, 0 < c ∧ (∀ s : ℝ, 0 < s → s ≤ 1 →
        c * s^(5/6:ℝ) ≤ priceU s - sharpC) ∧
      ∀ s : ℝ, 0 < s → priceU s - sharpC ≤ K * s^(5/6:ℝ) :=
  priceU_order_of_six six_comparison

/-- Universal comparison constants, with a density-dependent onset. -/
theorem cap_order :
    ∃ c K : ℝ, 0 < c ∧ ∀ f : ℝ → ℝ, H1Density f →
    (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → budgetQ f ≠ ⊤ →
      (∀ᶠ l : ℝ in atTop, c * (budgetQ f).toReal^6 / l^5 ≤
        capG f l - SharpRisk.sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) ∧
      ∀ l : ℝ, 0 < l → capG f l - SharpRisk.sharpC *
        ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) ≤ K * (budgetQ f).toReal^6 / l^5 :=
  cap_order_of priceU_order

theorem cap_slow (h : H1Density f) (hQ : budgetQ f = ⊤) :
    Tendsto (fun l : ℝ => l^5 * (capG f l - SharpRisk.sharpC *
      ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) atTop atTop :=
  cap_slow_of priceU_order h hQ

theorem positive_max (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hl : 0 < l) :
    ∃ t, 0 < t ∧ (∀ s, 0 ≤ s → runG f s - l*s ≤ runG f t - l*t) ∧
      (∫ x in (0:ℝ)..1, startDens f t x) = l :=
  positive_max_of_six six_comparison h hne hl

/-- Every strictly larger positive run budget improves the critical risk. -/
theorem capG_strictAnti (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    StrictAntiOn (capG f) (Ioi 0) := by
  intro a ha b hb hab
  obtain ⟨t,ht,hm,_⟩ := positive_max h hne hb
  rw [capG_eq ht.le hm]
  exact (sub_lt_sub_left (mul_lt_mul_of_pos_right hab ht) _).trans_le (capG_ge h ha ht.le)

theorem starts_exhaust (h : H1Density f) (hl : 0 < l) (hk : CriticalRatio K l)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hc : ∀ n k, CountableRule (B n k))
    (hf : ∀ᶠ n in atTop, ∀ X, FreePartition (B n (K n) X) ∧ runs (B n (K n) X) ≤ K n)
    (hi : ∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n (K n) X)) (sampleLaw f n))
    (ho : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, histLoss f X (B n (K n) X) ∂sampleLaw f n) atTop (𝓝 (capG f l))) :
    Tendsto (fun n : ℕ => ∫ X, |(runs (B n (K n) X):ℝ) / scale n - l| ∂sampleLaw f n)
      atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | ε ≤ |(runs (B n (K n) X):ℝ) / scale n - l|}) atTop (𝓝 0) :=
  starts_mass h hl hk (capG_above_free six_comparison h hne hl) hc hf hi ho

end OracleCount.PseudoRegular
