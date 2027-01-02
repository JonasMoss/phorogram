module

public import PseudoRegular.NormalizedTransfer
public import PseudoRegular.GapCubes
public import PseudoRegular.ContactLimit
public import PseudoRegular.ThinningComparison
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open scoped Topology
open GeneralPilot Real SharpRisk Budget PriceLimit Tolerance

/-! # The sharp price of runs

Both constants below are defined by their respective price functions. The
common-block comparison proves existence of the second limit from the first.
The Brownian identity is therefore an equality of independently defined limits.
-/

/-- The coefficient of the ordinary bin price at zero. -/
def cP : ℝ := limUnder (𝓝[>] 0) (priceGap priceP)

/-- The coefficient of the run price at zero. -/
def cU : ℝ := limUnder (𝓝[>] 0) (priceGap priceU)

theorem cP_law : PriceLaw cP := by
  obtain ⟨p,_,hp⟩ := exists_priceLaw
  have he : cP = p := (show Tendsto (priceGap priceP) (𝓝[>] 0) (𝓝 p) from hp).limUnder_eq
  rw [he]
  exact hp

/-- Either price can play the role of the less expensive comparison price. -/
theorem price_step (r : Bool) : PriceStep r :=
  NormalizedStep.priceStep canonical_brownian (normalized_step canonical_brownian r)

theorem runLaw_of_priceLaw {p : ℝ} (hp : PriceLaw p) :
    RunLaw (thinGamma true / thinGamma false * p) :=
  priceStep_limit price_step hp

theorem cU_eq : cU = thinGamma true / thinGamma false * cP :=
  (show Tendsto (priceGap priceU) (𝓝[>] 0)
    (𝓝 (thinGamma true / thinGamma false * cP)) from runLaw_of_priceLaw cP_law).limUnder_eq

theorem cU_law : RunLaw cU := by
  rw [cU_eq]
  exact runLaw_of_priceLaw cP_law

theorem exists_runLaw : ∃! u, RunLaw u :=
  ⟨cU,cU_law,fun _ hu => tendsto_nhds_unique hu cU_law⟩

theorem cU_ratio : cU / cP = thinGamma true / thinGamma false := by
  rw [cU_eq,mul_div_cancel_right₀ _ cP_law.pos.ne']

/-- The same-price excess ratio converges directly to the thinning ratio. -/
theorem price_excess_ratio :
    Tendsto (fun s => (priceU s - sharpC) / (priceP s - sharpC)) (𝓝[>] 0)
      (𝓝 (thinGamma true / thinGamma false)) := by
  rw [← cU_ratio]
  refine (cU_law.div cP_law cP_law.pos.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hs (-(5/6):ℝ)).ne'

theorem cU_strict : cP / 2 < cU ∧ cU < cP := by
  obtain ⟨hl,hu⟩ := thinGamma_ratio
  rw [← cU_ratio] at hl hu
  exact ⟨by linarith [(lt_div_iff₀ cP_law.pos).mp hl],(div_lt_one cP_law.pos).mp hu⟩

/-- Stage H. The sharp run coefficient exists, lies strictly between
one half and all of the bin coefficient, and is specified by Brownian thinning.
Here true charges runs and false charges individual intervals. -/
theorem stageH :
    PriceLaw cP ∧ RunLaw cU ∧ 0 < cP ∧ cP/2 < cU ∧ cU < cP ∧
    cU / cP = thinGamma true / thinGamma false ∧
    ∀ r, Tendsto (thinRate (fun t x => DyadicPath.path x t) preLaw r) atTop
      (𝓝 (thinGamma r)) :=
  ⟨cP_law,cU_law,cP_law.pos,cU_strict.1,cU_strict.2,cU_ratio,thinRate_tendsto canonical_brownian⟩

/-- The ratio can be evaluated using any standard Brownian motion. -/
theorem brownian_ratio {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal W P) :
    Tendsto (fun N => thinRate W P true N / thinRate W P false N) atTop (𝓝 (cU / cP)) := by
  rw [cU_ratio]
  exact (thinRate_tendsto h true).div (thinRate_tendsto h false) (thinGamma_pos false).ne'

/-- Equivalent unit-interval formula, integrating the mean over all initial heights. -/
theorem thinMean_integral_tendsto (r : Bool) :
    Tendsto (fun N => ∫ x, thinMean r N x) atTop (𝓝 (thinGamma r)) :=
  (thinRate_tendsto canonical_brownian r).congr' ((eventually_gt_atTop 0).mono
    fun _ hN => (thinMean_integral canonical_brownian r hN).symm)

/-- The original two-sided contact criterion follows from the proved price
laws. Its common scale is cP divided by the bin thinning rate. -/
theorem thinningComparison : ThinningComparison (thinGamma true) (thinGamma false) := by
  have hb := thinGamma_pos false
  have hu := thinGamma_pos true
  have hc := div_pos cP_law.pos hb
  have hp : Tendsto (priceGap priceP) (𝓝[>] 0)
      (𝓝 (thinGamma false * (cP / thinGamma false))) := by
    rw [mul_div_cancel₀ _ hb.ne']
    exact cP_law
  have hr : Tendsto (priceGap priceU) (𝓝[>] 0)
      (𝓝 (thinGamma true * (cP / thinGamma false))) := by
    rw [← mul_div_assoc,← div_mul_eq_mul_div,← cU_eq]
    exact cU_law
  exact ⟨hb,thinGamma_strict.2.1,thinGamma_strict.2.2,
    contactTransfer_of_limit hu hb hc hr hp,contactTransfer_of_limit hb hu hc hp hr⟩

/-- The horizon-D integrand has the explicit sum over all open gaps
in the convex hull of the Brownian zero set. -/
theorem thinRate_gapCubes {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal W P) (r : Bool) {D : ℝ} (hd : 0 < D) :
    thinRate W P r D =
      (∫ v, (thinRaw r 1 (levelSet W v D) -
        ∑' e : thinGaps (levelSet W v D), gapCube e) ∂(volume.prod P)) / D := by
  unfold thinRate
  congr 1
  apply integral_congr_ae
  filter_upwards [levelSet_compact h hd] with v hv
  exact thinCost_eq_gapCubes r 1 hv

/-- The sixth power is the limiting ratio of the two *excesses* above the
common unrestricted oracle. -/
theorem cU_sixth : (1:ℝ)/64 < (cU / cP)^6 ∧ (cU / cP)^6 < 1 := by
  rw [cU_ratio]
  obtain ⟨hl,hr⟩ := thinGamma_ratio
  constructor
  · convert pow_lt_pow_left₀ hl (by norm_num) (by decide : (6:ℕ) ≠ 0) using 1
    norm_num
  · exact pow_lt_one₀ (by linarith) hr (by decide)

/-- Exact large-budget excess, relative excess, maximizing price and placement
for every nonconstant H¹ density with finite Q. -/
theorem stageH_large_budget {f : ℝ → ℝ} (h : H1Density f)
    (hn : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hq : budgetQ f ≠ ⊤) :
    Tendsto (fun l : ℝ => l^5 * (capG f l - oracleC f)) atTop
      (𝓝 (5^5/6^6 * cU^6 * (budgetQ f).toReal^6)) ∧
    Tendsto (fun l => (capG f l - oracleC f) / (budgetG f l - oracleC f))
      atTop (𝓝 ((thinGamma true / thinGamma false)^6)) ∧
    ∀ T, Maximizes f T →
      Tendsto (fun l => l^6 * T l) atTop (𝓝 ((5/6*cU*(budgetQ f).toReal)^6)) ∧
      Tendsto (fun l => ∫ x, |startDens f (T l) x / l -
        qDens f x / (budgetQ f).toReal| ∂unitVol) atTop (𝓝 0) := by
  rw [← cU_ratio]
  exact ⟨cU_law.fifth h hn hq,cU_law.excess_ratio cP_law h hn hq,fun T hm =>
    ⟨hm.large_budget_price cU_law h hq,hm.large_placement cU_law h hn hq⟩⟩

end OracleCount.PseudoRegular
