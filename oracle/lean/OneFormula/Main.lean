import OneFormula.Basic
import FixedPlaces.Main
import WidthPower.Mean
import PseudoRegular.StageD
import TautString.Risk
import ScoreWeight.Point
import Penalised.Homogeneous

/-! # The first-order limits as one formula

Every limit below is `formula f ψ r` = ∫ θ f ψ(r) over [0,1], and only the curve ψ and the resource r
per natural length change. No limit is proved here. They are theorems of other files, rewritten with
`one_formula`, which is a change of units.

| What the rule may do                 | ψ(r)                   | r at x      | flat pieces  |
| any bins, after the data             | C                      |             | 0            |
| the best bins fixed before the data  | (3/2) 6^(-1/3)         |             | 0            |
| x n^(1/3) bins placed by ρ           | r + 1/(12r²)           | x ρ/θ       | x ∫ f ρ      |
| allowed edges, l n^(1/3) placed by ρ | φ(r)                   | l ρ/θ       | 0            |
| a price t per bin                    | P(price)               | t/f, a price| 0            |
| at most l n^(1/3) bins               | E(r), the best shares  | ∫ θ r ≤ l   | 0            |
| a price t per run of equal bins      | U(price)               | t/f, a price| 0            |
| least width c n^(-1/3), price p      | R(width, p)            | c θ, a width| C(0,p)/c ∫ f |
| the taut string                      | G                      |             | 0            | -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.OneFormula
open GeneralPilot SharpRisk GridGeneral ScoreWeight EdgePlaces
variable {f ρ : ℝ → ℝ} {c l p t x : ℝ}

/-! ### One number: the free oracle, the best fixed bins, the taut string -/

/-- The free oracle. -/
theorem free_oracle (h : H1Density f) (r : ℝ → ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n) atTop
      (𝓝 (formula f (fun _ => sharpC) r)) := by
  rw [formula_const h]; exact oracle_tendsto h

/-- The best bins fixed before the data. -/
theorem best_fixed (h : H1Density f) (r : ℝ → ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * Information.fixedRisk f n) atTop
      (𝓝 (formula f (fun _ => 3 / (2 * (6:ℝ)^(1/3:ℝ))) r)) := by
  rw [formula_const h]; exact Information.fixed_tendsto h

/-- The taut string histogram, for piecewise monotone densities. -/
theorem taut_string (h : H1Density f) (hp : TautString.PiecewiseMonotone f) {ε : ℕ → ℝ}
    (hε : TautString.Radius ε) (B : (n : ℕ) → (Fin n → ℝ) → Bins)
    (v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ)
    (hs : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, TautString.IsString X (ε n) (B n X) (v n X))
    (r : ℝ → ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X,
      (∫ x in (0:ℝ)..1, (TautString.tautHist X (B n X) (v n X) x - f x)^2) ∂sampleLaw f n) atTop
      (𝓝 (formula f (fun _ => TautString.tautG) r)) := by
  rw [formula_const h]; exact (TautString.taut_string_risk h hp hε B v hs).1.2

/-! ### Bins and allowed edges with a density -/

/-- Bins fixed before the data, s per unit of x: bias a²/(12 s²) and noise b s. -/
theorem fixed_curve : HasCurve (fun a b s => a^2/(12*s^2) + b*s) (fun r => r + 1/(12*r^2)) := by
  intro a b s ha hb hs
  have hu := unitOf_pos ha hb
  have e : (unitOf a b)^3 * b = a^2 := by
    rw [unitOf, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    field_simp
  dsimp only
  rw [← e]; field_simp; ring

/-- **Bins fixed before the data**, x n^(1/3) of them, placed by a density ρ ≥ c > 0. On a flat piece
every bin still costs its noise. -/
theorem fixed_bins (h : H1Density f) (hc : 0 < c) (hρ : Placement ρ c) (hx : 0 < x) {q : ℕ → ℕ → ℝ}
    (hq : ∀ K, 0 < K → FewKnots.PlacedBy ρ (q K) K) {K : ℕ → ℕ}
    (hK : Tendsto (fun n : ℕ => (K n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, histLoss f X (FixedPlaces.binsOf (q (K n)) (K n)) ∂sampleLaw f n) atTop
      (𝓝 (formula f (fun r => r + 1/(12*r^2)) (fun y => x * ρ y / theta f y) +
        x * ∫ y in flat f, f y * ρ y ∂unitVol)) := by
  have e (y : ℝ) : FixedPlaces.pointCost f ρ x y = |deriv f y|^2/(12*(x*ρ y)^2) + f y*(x*ρ y) := by
    rw [FixedPlaces.pointCost, sq_abs, div_div_eq_mul_div, div_one, one_div, inv_pow]; ring
  have hi := FixedPlaces.pointCost_int (x := x) h hc hρ
  simp_rw [funext e] at hi
  have h1 := one_formula h fixed_curve (hρ.low.mono fun y hy => mul_pos hx (hc.trans_le hy)) hi
  convert FixedPlaces.placed_limit h hc hρ hq hx hK using 2
  rw [FixedPlaces.placedCost_integral h hc hρ, funext e, ← integral_const_mul]
  rw [intervalIntegral.integral_of_le zero_le_one] at h1
  refine Eq.trans ?_ h1.symm
  congr 2; funext y; ring

/-- Allowed edges, s per unit of x. -/
theorem menu_curve : HasCurve (fun a b s => gridC a b (1/s)) GridGeneral.phi :=
  fun a b s ha hb hs => (gridC_unit ha hb hs).trans (by ring)

/-- **Allowed edges fixed before the data**, l n^(1/3) cells, placed by a density ρ ≥ c > 0. -/
theorem allowed_edges (h : H1Density f) (hc : 0 < c) (hl : 0 < l) (hρ : Placement ρ c) {G : ℕ → ℕ}
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, knotLoss f X (placed ρ (G n)) ∂sampleLaw f n) atTop
      (𝓝 (formula f GridGeneral.phi (fun y => l * ρ y / theta f y))) := by
  have h1 := (hρ.meshFn hc hl).grid_integrable h.dens
  rw [← one_formula_free h menu_curve (hρ.low.mono fun y hy => mul_pos hl (hc.trans_le hy))
    (fun b s hb hs => gridC_flat hb (one_div_pos.2 hs))
    (h1.congr ((GridGeneral.ext_ae f).mono fun y hy => by simp only [hy.1, hy.2]))]
  exact placed_critical_risk h hc hl hρ hG

/-! ### A price per bin or per run, and a budget -/

/-- **A price t per bin.** In natural units the price at x is t/f(x). -/
theorem priced_bins (h : H1Density f) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (∫ X, Budget.pricedLoss f t X ∂sampleLaw f n) / (n:ℝ)^(1/3:ℝ)) atTop
      (𝓝 (formula f Budget.priceP (fun y => t / f y))) := by
  rw [formula, intervalIntegral.integral_of_le zero_le_one]
  change Tendsto _ _ (𝓝 (∫ y, _ ∂unitVol))
  rw [priceG_theta h]; exact (Budget.priced_tendsto h ht).1

theorem run_price (h : H1Density f) (t : ℝ) :
    PseudoRegular.runG f t = formula f PseudoRegular.priceU (fun y => t / f y) := by
  rw [formula, PseudoRegular.runG, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  exact (integral_congr_ae ((theta_mul h).mono fun y hy => by simp only [hy])).symm

/-- **A price t per run** of neighbouring bins of the same width. -/
theorem priced_runs (h : H1Density f) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => ∫ X, |PseudoRegular.runPricedLoss f t X / (n:ℝ)^(1/3:ℝ) -
      formula f PseudoRegular.priceU (fun y => t / f y)| ∂sampleLaw f n) atTop (𝓝 0) := by
  rw [← run_price h]; exact PseudoRegular.priced_sample_l1 h ht

/-- **At most l n^(1/3) bins.** The limit is the least value of ∫ θ f E(r) over all ways r ≥ 0 to
share the bins, ∫ θ r ≤ l. -/
theorem bin_budget (h : H1Density f) (hl : 0 < l) :
    ∃ L, 0 ≤ L ∧ Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, Budget.budgetLoss f X ⌊l * (n:ℝ)^(1/3:ℝ)⌋₊ ∂sampleLaw f n) atTop (𝓝 L) ∧
      IsLeast {v | ∃ r, Share f l r ∧ v = shareLoss f r} (ENNReal.ofReal L) :=
  have h1 := (Budget.budget_tendsto h hl).1
  ⟨_, ge_of_tendsto' h1 fun n => mul_nonneg (by positivity)
    (integral_nonneg fun X => Budget.budgetLoss_nonneg f X _), h1, share_least h hl⟩

/-- **At most l n^(1/3) runs.** The limit is the dual of the priced formula. -/
theorem run_budget (h : H1Density f) (hl : 0 < l) {K : ℕ → ℕ} (hK : PseudoRegular.CriticalRatio K l) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, PseudoRegular.runLoss f X (K n) ∂sampleLaw f n) atTop
      (𝓝 (⨆ t : {t : ℝ // 0 ≤ t},
        (formula f PseudoRegular.priceU (fun y => t / f y) - l * t))) := by
  simp_rw [← run_price h]; exact PseudoRegular.critical_mean h hl hK

/-! ### A least width and a price -/

/-- Least width 1/s and price p, where s bins of least width fit into a unit of x. -/
theorem width_curve (p : ℝ) :
    HasCurve (fun a b s => b * Penalised.Local.lossConstant ((1/s)^(3/2:ℝ) * a / √b) p * s)
      (fun r => Penalised.unitRisk (1/r) p) := by
  intro a b s ha hb hs
  have hu := unitOf_pos ha hb
  have e : (1/(s/unitOf a b))^(3/2:ℝ) = (1/s)^(3/2:ℝ) * a / √b := by
    rw [one_div_div, unitOf, div_eq_mul_one_div, mul_comm, Real.mul_rpow (by positivity)
      (by positivity), ← Real.rpow_mul (by positivity), mul_div_assoc]
    norm_num
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
    exact Or.inl rfl
  dsimp only
  rw [Penalised.unitRisk, e, one_div_div]; field_simp

/-- **The limit in Theorem 1 of the entry on width and price.** The least width c n^(-1/3) is c θ(x)
natural lengths. Flat pieces add their noise. -/
theorem width_constant (h : H1Density f) (hc : 0 < c) (hp : 0 ≤ p) :
    Penalised.miseConstant f c p =
      formula f (fun δ => Penalised.unitRisk δ p) (fun y => c * theta f y) +
        Penalised.Local.lossConstant 0 p / c * ∫ y in flat f, f y ∂unitVol := by
  have e (y : ℝ) : f y * Penalised.Local.lossConstant (Penalised.localSlope f c y) p / c =
      f y * Penalised.Local.lossConstant ((1/(1/c))^(3/2:ℝ) * |deriv f y| / √(f y)) p * (1/c) := by
    rw [← Penalised.lossConstant_abs, Penalised.localSlope, one_div_one_div, abs_div, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity : 0 ≤ c^(3/2:ℝ))]
    ring
  have hi : Integrable _ unitVol := (Penalised.profileLoss_int h c hp).div_const c
  simp_rw [e] at hi
  have h1 := one_formula h (width_curve p) (ae_of_all _ fun _ => one_div_pos.2 hc) hi
  rw [Penalised.miseConstant, Penalised.profileLoss, ← integral_div]
  simp_rw [e]
  rw [intervalIntegral.integral_of_le zero_le_one] at h1
  refine h1.trans (congrArg₂ _ ?_ ?_)
  · simp only [formula, one_div_div]
    simp only [div_div_eq_mul_div, div_one, mul_comm c]
  · rw [← integral_const_mul]
    congr 1; funext y; simp; ring

/-- **A least width c n^(-1/3) and a price p per bin**, for every fitting power a ≥ 0. -/
theorem least_width (h : H1Density f) {a : ℝ} {w Δ : ℕ → ℝ} (hr : WidthPower.Regime a p c w Δ)
    {fit : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hm : ∀ᶠ n in atTop, Measurable fun X => histLoss f X (fit n X))
    (hfit : ∀ᶠ n in atTop, ∀ X, Penalised.NearMax (w n) (Δ n)
      (Penalised.Extreme.Fast.criterion a p X) (fit n X)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * Penalised.mise f (fit n)) atTop
      (𝓝 (formula f (fun δ => Penalised.unitRisk δ p) (fun y => c * theta f y) +
        Penalised.Local.lossConstant 0 p / c * ∫ y in flat f, f y ∂unitVol)) := by
  rw [← width_constant h hr.c0 hr.p0]; exact WidthPower.power_mise_limit h hr hm hfit

end OracleCount.OneFormula
