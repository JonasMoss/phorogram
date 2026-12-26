module

public import PseudoRegular.ContactTransfer
public import PseudoRegular.RunLawPlace
public import PriceLimit.Law
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

open Budget PriceLimit Tolerance

/-- The excess ratio cancels the density and common dual coefficient. -/
theorem RunLaw.excess_ratio {u p : ℝ} (hu : RunLaw u) (hp : PriceLaw p)
    {f : ℝ → ℝ} (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hQ : budgetQ f ≠ ⊤) :
    Tendsto (fun l => (capG f l - oracleC f) / (budgetG f l - oracleC f))
      atTop (𝓝 ((u/p)^6)) := by
  have hq := q_pos h hne hQ
  have hp0 := hp.pos
  have hd : 5^5/6^6 * p^6 * (budgetQ f).toReal^6 ≠ 0 := by positivity
  have hr := (hu.fifth h hne hQ).div (few_limit hp h hne hQ) hd
  rw [mul_div_mul_right _ _ (by positivity : (budgetQ f).toReal^6 ≠ 0),
      mul_div_mul_left _ _ (by norm_num : (5^5/6^6:ℝ) ≠ 0), ← div_pow] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  exact mul_div_mul_left _ _ (by positivity : l^5 ≠ 0)

/-- A sufficient criterion for the sharp comparison. Stage H proves it for the Brownian rates. -/
structure ThinningComparison (r b : ℝ) : Prop where
  pos : 0 < b
  half : b/2 < r
  saving : r < b
  upper : ContactTransfer priceU priceP r b
  lower : ContactTransfer priceP priceU b r

variable {r b : ℝ}

theorem ThinningComparison.price (hc : ThinningComparison r b) {p : ℝ} (hp : PriceLaw p) :
    RunLaw (r/b*p) ∧ p/2 < r/b*p ∧ r/b*p < p := by
  have hb := hc.pos
  have hr := hc.half
  have hp0 := hp.pos
  refine ⟨hc.upper.limit hc.lower (by linarith) hb hp, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hb]
    nlinarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hb]
    nlinarith [hc.saving]

/-- One universal pair of constants works for every nonconstant density
with finite Q and every choice of maximizing prices. -/
theorem ThinningComparison.large_budget (hc : ThinningComparison r b) :
    ∃ p u : ℝ, PriceLaw p ∧ RunLaw u ∧ p/2 < u ∧ u < p ∧ u/p = r/b ∧
      (1:ℝ)/64 < (r/b)^6 ∧ (r/b)^6 < 1 ∧
      ∀ f : ℝ → ℝ, H1Density f → (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → budgetQ f ≠ ⊤ →
      Tendsto (fun l : ℝ => l^5 * (capG f l - oracleC f)) atTop
        (𝓝 (5^5/6^6 * u^6 * (budgetQ f).toReal^6)) ∧
      Tendsto (fun l => (capG f l - oracleC f) / (budgetG f l - oracleC f))
        atTop (𝓝 ((r/b)^6)) ∧
      ∀ T, Maximizes f T →
        Tendsto (fun l => l^6 * T l) atTop (𝓝 ((5/6*u*(budgetQ f).toReal)^6)) ∧
        Tendsto (fun l => ∫ x, |startDens f (T l) x / l -
          qDens f x / (budgetQ f).toReal| ∂unitVol) atTop (𝓝 0) := by
  obtain ⟨p,hp0,hp⟩ := exists_priceLaw
  obtain ⟨hu,h1,h2⟩ := hc.price hp
  have he := mul_div_cancel_right₀ (r/b) hp0.ne'
  have hl : 1/2 < r/b := (lt_div_iff₀ hc.pos).2 (by linarith [hc.half])
  refine ⟨p,r/b*p,hp,hu,h1,h2,he,?_,?_,fun f h hn hq => ?_⟩
  · convert pow_lt_pow_left₀ hl (by norm_num) (by decide : (6:ℕ) ≠ 0) using 1
    norm_num
  · exact pow_lt_one₀ (by linarith) ((div_lt_one hc.pos).2 hc.saving) (by decide)
  · refine ⟨hu.fifth h hn hq, ?_, fun T hm =>
      ⟨hm.large_budget_price hu h hq,hm.large_placement hu h hn hq⟩⟩
    simpa only [he] using hu.excess_ratio hp h hn hq

end OracleCount.PseudoRegular
