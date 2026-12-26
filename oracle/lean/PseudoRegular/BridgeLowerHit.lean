module

public import PseudoRegular.BridgeWindow
public import PseudoRegular.BridgeLowerBand
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

open scoped Real

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

def bridgeLevel (a b : ℝ) (x : Path) (u : I) : ℝ :=
  unitBridge x u + (1-u.val)*a + u.val*b

def bridgeHit (a b : ℝ) (u v : I) (r : ℝ) : Set Path :=
  {x | |bridgeLevel a b x u| ≤ r ∧ |bridgeLevel a b x v| ≤ r}

theorem bridgeLevel_meas (a b : ℝ) (u : I) : Measurable (fun x => bridgeLevel a b x u) :=
  (((ContinuousMap.measurable_eval u).comp unitBridge_meas).add_const _).add_const _

theorem bridgeHit_meas (a b : ℝ) (u v : I) (r : ℝ) : MeasurableSet (bridgeHit a b u v r) :=
  (measurableSet_le (bridgeLevel_meas a b u).norm measurable_const).inter
    (measurableSet_le (bridgeLevel_meas a b v).norm measurable_const)

def bridgePair (u v : I) (x : Path) : ℝ × ℝ :=
  (unitBridge x u, unitBridge x v - bridgeCoeff u v * unitBridge x u)

theorem bridgePair_meas (u v : I) : Measurable (bridgePair u v) := by
  have hm := fun t : I => (ContinuousMap.measurable_eval t).comp unitBridge_meas
  exact (hm u).prodMk ((hm v).sub ((hm u).const_mul _))

theorem windowMk_noise_ae (h : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ u : I, unitBridge (windowMk h 0 1 ω) u = bridgeNoise W u ω := by
  filter_upwards [windowMk_ae h 0 1,h.eval_zero_ae_eq_zero] with ω hw h0 u
  simp [unitBridge,hw,h0,bridgeNoise]

theorem bridgePair_law (h : IsBrownianReal W P) {u v : I} (huv : u < v) :
    (P.map (windowMk h 0 1)).map (bridgePair u v) =
      (gaussianReal 0 (u.val * (1-u.val)).toNNReal).prod
        (gaussianReal 0 ((v.val-u.val)*bridgeCoeff u v).toNNReal) := by
  rw [Measure.map_map (bridgePair_meas u v) (windowMk_meas h _ _),
    ← bridgeInnovation_pair h.toIsPreBrownianReal huv]
  apply Measure.map_congr
  filter_upwards [windowMk_noise_ae h] with ω hw
  simp [bridgePair,hw,bridgeInnovation]

variable {u v : I} {a b r : ℝ}

private theorem coeff_bounds (huv : u < v) (hv : v.val ≤ 3/4) :
    1/4 ≤ bridgeCoeff u v ∧ bridgeCoeff u v ≤ 1 := by
  have hlt : u.val < v.val := huv
  have h0 : 0 < 1 - u.val := by linarith
  rw [bridgeCoeff,le_div_iff₀ h0,div_le_iff₀ h0]
  constructor <;> linarith [u.property.1]

private theorem bridgePair_second (a b : ℝ) (x : Path) (huv : u < v) :
    (bridgePair u v x).2 + (1-bridgeCoeff u v)*b =
      bridgeLevel a b x v - bridgeCoeff u v * bridgeLevel a b x u := by
  have h0 : 0 < 1-u.val := sub_pos.mpr (lt_of_lt_of_le huv v.property.2)
  simp only [bridgePair,bridgeLevel,bridgeCoeff]
  field_simp
  ring

theorem bridgeHit_upper_rect (a b r : ℝ) (huv : u < v) (hv : v.val ≤ 3/4) :
    bridgeHit a b u v r ⊆ bridgePair u v ⁻¹'
      (bridgeBand ((1-u.val)*a+u.val*b) r ×ˢ bridgeBand ((1-bridgeCoeff u v)*b) (2*r)) := by
  obtain ⟨hc,hc'⟩ := coeff_bounds huv hv
  rintro x ⟨hx,hy⟩
  have hp : 0 ≤ bridgeCoeff u v := by linarith
  constructor
  · change |unitBridge x u + ((1-u.val)*a+u.val*b)| ≤ r
    rwa [← add_assoc]
  · change |(bridgePair u v x).2 + (1-bridgeCoeff u v)*b| ≤ 2*r
    rw [bridgePair_second a b x huv]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hp]
    linarith [mul_le_of_le_one_left (abs_nonneg (bridgeLevel a b x u)) hc']

theorem bridgeHit_lower_rect (a b r : ℝ) (huv : u < v) (hv : v.val ≤ 3/4) :
    bridgePair u v ⁻¹' (bridgeBand ((1-u.val)*a+u.val*b) (r/2) ×ˢ
        bridgeBand ((1-bridgeCoeff u v)*b) (r/2)) ⊆ bridgeHit a b u v r := by
  obtain ⟨hc,hc'⟩ := coeff_bounds huv hv
  rintro x ⟨hx,hy⟩
  have hp : 0 ≤ bridgeCoeff u v := by linarith
  change |unitBridge x u + ((1-u.val)*a+u.val*b)| ≤ r/2 at hx
  rw [← add_assoc] at hx
  change |bridgeLevel a b x u| ≤ r/2 at hx
  change |(bridgePair u v x).2 + (1-bridgeCoeff u v)*b| ≤ r/2 at hy
  rw [bridgePair_second a b x huv] at hy
  refine ⟨by linarith [abs_nonneg (bridgeLevel a b x u)],?_⟩
  rw [← sub_zero (bridgeLevel a b x v)]
  refine (abs_sub_le _ (bridgeCoeff u v * bridgeLevel a b x u) 0).trans ?_
  rw [sub_zero,abs_mul,abs_of_nonneg hp]
  linarith [mul_le_of_le_one_left (abs_nonneg (bridgeLevel a b x u)) hc']

theorem bridgeRect_prob (h : IsBrownianReal W P) (huv : u < v) (c d r s : ℝ) :
    (P.map (windowMk h 0 1)).real (bridgePair u v ⁻¹' (bridgeBand c r ×ˢ bridgeBand d s)) =
      (gaussianReal 0 (u.val * (1-u.val)).toNNReal).real (bridgeBand c r) *
      (gaussianReal 0 ((v.val-u.val)*bridgeCoeff u v).toNNReal).real (bridgeBand d s) := by
  rw [measureReal_def,← Measure.map_apply (bridgePair_meas u v)
    ((bridgeBand_meas c r).prod (bridgeBand_meas d s)),bridgePair_law h huv,
    Measure.prod_prod,ENNReal.toReal_mul]
  rfl

private theorem var_central {t : I} (hl : 1/4 ≤ t.val) (hr : t.val ≤ 3/4) :
    1/16 ≤ ((t.val * (1-t.val)).toNNReal : ℝ) ∧ ((t.val * (1-t.val)).toNNReal : ℝ) ≤ 1 := by
  rw [Real.coe_toNNReal _ (mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2))]
  constructor <;> nlinarith

private theorem var_step (huv : u < v) (hv : v.val ≤ 3/4) :
    (v.val-u.val)/16 ≤ (((v.val-u.val)*bridgeCoeff u v).toNNReal : ℝ) ∧
    (((v.val-u.val)*bridgeCoeff u v).toNNReal : ℝ) ≤ v.val-u.val := by
  obtain ⟨hc,hc'⟩ := coeff_bounds huv hv
  have hp : 0 < v.val-u.val := sub_pos.mpr huv
  rw [Real.coe_toNNReal _ (mul_nonneg hp.le (by linarith))]
  constructor <;> nlinarith

theorem bridgePoint_upper (h : IsBrownianReal W P) (a b : ℝ)
    (hu : 1/4 ≤ u.val) (hu' : u.val ≤ 3/4) (hr : 0 ≤ r) :
    (P.map (windowMk h 0 1)).real {x | |bridgeLevel a b x u| ≤ r} ≤ 8*r := by
  let c := (1-u.val)*a+u.val*b
  let X := fun x : Path => unitBridge x u
  have hm : Measurable X := (ContinuousMap.measurable_eval _).comp unitBridge_meas
  have he : {x | |bridgeLevel a b x u| ≤ r} = X ⁻¹' bridgeBand c r := by
    ext
    simp [bridgeBand,c,X,bridgeLevel,add_assoc]
  have he' : P.map (X ∘ windowMk h 0 1) = P.map (bridgeNoise W u) :=
    Measure.map_congr ((windowMk_noise_ae h).mono fun _ h => h u)
  rw [he,measureReal_def,← Measure.map_apply hm (bridgeBand_meas _ _),
    Measure.map_map hm (windowMk_meas h 0 1),he',bridgeNoise_law h.toIsPreBrownianReal]
  exact (bridgeBand_upper one_pos (var_central hu hu').1 hr c).trans_eq (by rw [Real.sqrt_one]; ring)

theorem bridgeHit_upper (h : IsBrownianReal W P) (a b : ℝ)
    (hu : 1/4 ≤ u.val) (huv : u < v) (hv : v.val ≤ 3/4) (hr : 0 ≤ r) :
    (P.map (windowMk h 0 1)).real (bridgeHit a b u v r) ≤ 128*r^2 / √(v.val-u.val) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hp : 0 < v.val-u.val := sub_pos.mpr huv
  refine (measureReal_mono (bridgeHit_upper_rect a b r huv hv)).trans ?_
  rw [bridgeRect_prob h huv]
  have h1 := bridgeBand_upper one_pos (var_central hu (by linarith)).1 hr ((1-u.val)*a+u.val*b)
  have h2 := bridgeBand_upper hp (var_step huv hv).1 (show 0 ≤ 2*r by positivity)
    ((1-bridgeCoeff u v)*b)
  refine (mul_le_mul h1 h2 measureReal_nonneg (by positivity)).trans_eq ?_
  rw [Real.sqrt_one]
  ring

private theorem bridgeCoeff_shift (huv : u < v) (hv : v.val ≤ 3/4) (hb : |b| ≤ 1) :
    |(1-bridgeCoeff u v)*b| ≤ 4*(v.val-u.val) := by
  obtain ⟨hc,hc'⟩ := coeff_bounds huv hv
  have hp : 0 < v.val-u.val := sub_pos.mpr huv
  have hs : 0 < 1-u.val := by linarith
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hc')]
  refine (mul_le_of_le_one_right (sub_nonneg.mpr hc') hb).trans ?_
  rw [show 1-bridgeCoeff u v = (v.val-u.val)/(1-u.val) by
    unfold bridgeCoeff; field_simp; ring,div_le_iff₀ hs]
  nlinarith

/-- Uniform activation probability for one child interval, for endpoints
in the parent square. The constant is independent of its location and width. -/
theorem bridgeHit_lower (h : IsBrownianReal W P) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hu : 1/4 ≤ u.val) (huv : u < v) (hv : v.val ≤ 3/4) :
    bridgeFloor^2/4 * √(v.val-u.val) ≤
      (P.map (windowMk h 0 1)).real (bridgeHit a b u v (√(v.val-u.val)/2)) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hp : 0 < v.val-u.val := sub_pos.mpr huv
  have hr : 0 < √(v.val-u.val) := Real.sqrt_pos.mpr hp
  have hr' : √(v.val-u.val) ≤ 1 := by
    nlinarith [Real.sq_sqrt hp.le]
  have hs : v.val-u.val ≤ √(v.val-u.val) := by
    nlinarith [Real.sq_sqrt hp.le]
  have hm : |(1-u.val)*a+u.val*b| ≤ 1 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr u.property.2),abs_of_nonneg u.property.1]
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr u.property.2) ha,
      mul_le_of_le_one_right u.property.1 hb]
  refine le_trans ?_ (measureReal_mono (bridgeHit_lower_rect a b _ huv hv))
  rw [bridgeRect_prob h huv]
  obtain ⟨h1,h2⟩ := var_central hu (show u.val ≤ 3/4 by linarith)
  obtain ⟨h3,h4⟩ := var_step huv hv
  have h5 := bridgeBand_lower one_pos h1 h2 (show 0 ≤ √(v.val-u.val)/2/2 by positivity)
    (show |(1-u.val)*a+u.val*b| + √(v.val-u.val)/2/2 ≤ 5*√1 by rw [Real.sqrt_one]; linarith)
  have h6 := bridgeBand_lower hp h3 h4 (show 0 ≤ √(v.val-u.val)/2/2 by positivity)
    (show |(1-bridgeCoeff u v)*b| + √(v.val-u.val)/2/2 ≤ 5*√(v.val-u.val) by
      linarith [bridgeCoeff_shift huv hv hb])
  have hc := bridgeFloor_pos
  refine le_trans (le_of_eq ?_) (mul_le_mul h5 h6 (by positivity) measureReal_nonneg)
  rw [Real.sqrt_one]
  field_simp
  ring

end OracleCount.PseudoRegular
