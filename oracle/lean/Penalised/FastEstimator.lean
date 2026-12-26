module
public import Penalised.FastPowerMean
public import Penalised.Countable
public import Penalised.FastSmoothKL
import Mathlib.Tactic

/-! Measurable near-maximizers of the empirical density-power criterion. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology WidthApprox
open scoped Classical

variable {n : ℕ} {w α price δ : ℝ} {B : Bins}

theorem criterion_measurable (ha : 0 ≤ α) (price : ℝ) (n : ℕ) (B : Bins) :
    Measurable fun X : Fin n → ℝ => criterion α price X B := by
  have hh (e : ℝ × ℝ) : Measurable fun X : Fin n → ℝ => sampleHeight X e.1 e.2 :=
    (measurable_sampleMass n _ _).div_const _
  unfold criterion penalty
  exact (measurable_const.mul (Finset.measurable_sum _ fun e _ =>
    measurable_const.mul ((Bias.phi_cont ha).measurable.comp (hh e)))).sub
    (measurable_const.mul (Finset.measurable_sum _ fun e _ =>
      ((hh e).pow_const α).mul (measurable_const.sub (measurable_sampleMass n _ _))))

theorem criterion_bounded (ha : 0 ≤ α) (hw : 0 < w) (hp : 0 ≤ price) (X : Fin n → ℝ) :
    ∃ M, ∀ B, Valid w B → criterion α price X B ≤ M := by
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by positivity : (0:ℝ) ≤ 1/w)) (Bias.phi_cont ha).continuousOn
  refine ⟨n * Bias.phi α t,fun B hB => ?_⟩
  have hh (e) (he : e ∈ B) : sampleHeight X e.1 e.2 ∈ Icc 0 (1/w) := by
    have hd := hB.2 e he
    have hm := mass_bounds X e.1 e.2
    exact ⟨div_nonneg hm.1 (hw.le.trans hd),
      (div_le_div_of_nonneg_right hm.2 (hw.le.trans hd)).trans (one_div_le_one_div_of_le hw hd)⟩
  have hpen : 0 ≤ penalty α X B := Finset.sum_nonneg fun e he =>
    mul_nonneg (rpow_nonneg (hh e he).1 α) (sub_nonneg.mpr (mass_bounds X _ _).2)
  have hlen : ∑ e ∈ B, (e.2-e.1) = 1 := by
    simpa using sum_integral_eq hB.1 (intervalIntegrable_const (c := (1:ℝ)))
  refine (sub_le_self _ (mul_nonneg hp hpen)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  calc
    _ ≤ ∑ e ∈ B, (e.2-e.1)*Bias.phi α t := Finset.sum_le_sum fun e he =>
      mul_le_mul_of_nonneg_left (ht (hh e he)) (hw.le.trans (hB.2 e he))
    _ = _ := by rw [← Finset.sum_mul,hlen,one_mul]

/-- Left rounding preserves all counts eventually, including ties at cuts.
At power zero the weight is constant even on empty bins. -/
theorem criterion_tendsto (h : Valid w B) (hw : 0 < w) (X : Fin n → ℝ)
    (ha : 0 ≤ α) (price : ℝ) :
    Tendsto (fun G => criterion α price X (WidthApprox.rounded B w G)) atTop
      (𝓝 (criterion α price X B)) := by
  have mass (e : ℝ × ℝ) (he : e ∈ B) :
      Tendsto (fun G => sampleMass X (WidthApprox.cut w G e.1) (WidthApprox.cut w G e.2)) atTop
        (𝓝 (sampleMass X e.1 e.2)) := by
    obtain ⟨hl,hlr,hr⟩ := h.1.proper e he
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0, leftCDF_eventually hw X hl,
      leftCDF_eventually hw X (hl.trans hlr.le)] with G hG h₁ h₂
    have hs := WidthApprox.cut_mono hw hG hl hlr.le hr
    rw [sampleMass_eq X hs, sampleMass_eq X hlr.le, h₁, h₂]
  have width (e : ℝ × ℝ) (he : e ∈ B) :
      Tendsto (fun G => WidthApprox.cut w G e.2 - WidthApprox.cut w G e.1) atTop (𝓝 (e.2 - e.1)) := by
    obtain ⟨hl,hlr,_⟩ := h.1.proper e he
    exact (cut_tendsto hw (hl.trans hlr.le)).sub (cut_tendsto hw hl)
  have height (e : ℝ × ℝ) (he : e ∈ B) :
      Tendsto (fun G => sampleHeight X (WidthApprox.cut w G e.1) (WidthApprox.cut w G e.2)) atTop
        (𝓝 (sampleHeight X e.1 e.2)) :=
    (mass e he).div (width e he) (sub_ne_zero.mpr (h.1.proper e he).2.1.ne')
  have hE : Tendsto (fun G => ∑ e ∈ B, (WidthApprox.cut w G e.2 - WidthApprox.cut w G e.1) *
      Bias.phi α (sampleHeight X (WidthApprox.cut w G e.1) (WidthApprox.cut w G e.2))) atTop
      (𝓝 (∑ e ∈ B, (e.2-e.1)*Bias.phi α (sampleHeight X e.1 e.2))) :=
    tendsto_finsetSum B fun e he =>
      (width e he).mul (((Bias.phi_cont ha).tendsto _).comp (height e he))
  have hW : Tendsto (fun G => ∑ e ∈ B,
      sampleHeight X (WidthApprox.cut w G e.1) (WidthApprox.cut w G e.2)^α *
        (1 - sampleMass X (WidthApprox.cut w G e.1) (WidthApprox.cut w G e.2))) atTop (𝓝 (penalty α X B)) :=
    tendsto_finsetSum B fun e he =>
      (((continuous_rpow_const ha).tendsto _).comp (height e he)).mul
        ((tendsto_const_nhds (x := (1:ℝ))).sub (mass e he))
  apply ((hE.const_mul (n:ℝ)).sub (hW.const_mul price)).congr'
  filter_upwards [eventually_gt_atTop 0] with G hG
  have hi := (WidthApprox.valid h hw hG).2
  rw [criterion,penalty,WidthApprox.rounded,Finset.sum_image hi,Finset.sum_image hi]
  rfl

theorem exists_power_fit (n : ℕ) (ha : 0 ≤ α) (hw : 0 < w) (hw' : w ≤ 1)
    (hp : 0 ≤ price) (hd : 0 < δ) :
    ∃ fit : (Fin n → ℝ) → Bins, Coded fit ∧
      ∀ X, NearMax w δ (criterion α price X) (fit X) := by
  have hu : Valid w {(0,1)} :=
    ⟨(unit_partition (G := 1) (by decide)).free, by simpa using hw'⟩
  refine select_near (criterion α price) (criterion_measurable ha price n)
    ⟨_,hu⟩ (criterion_bounded ha hw hp) ?_ hd
  refine ⟨Set.range (candidates w) ∩ {B | Valid w B}, (Set.countable_range _).mono
    Set.inter_subset_left, fun _ h => h.2, ?_⟩
  intro X B h t ht
  obtain ⟨G,hG,hlt⟩ := ((eventually_gt_atTop 0).and
    ((criterion_tendsto h hw X ha price).eventually_const_lt ht)).exists
  exact ⟨_, ⟨rounded_mem B w G, (WidthApprox.valid h hw hG).1⟩, hlt⟩

/-- Every scalar function of the height in a fixed bin is measurable, since
its dependence on the sample factors through a natural-valued count. -/
theorem measurable_height_apply (n : ℕ) (l r : ℝ) (F : ℝ → ℝ) :
    Measurable fun X : Fin n → ℝ => F (sampleHeight X l r) := by
  let c := fun X : Fin n → ℝ => ⌊sampleMass X l r * n⌋₊
  have hc : Measurable c := ((measurable_sampleMass n l r).mul_const _).nat_floor
  have heq (X : Fin n → ℝ) : (c X:ℝ)/n = sampleMass X l r := by
    by_cases hn : n = 0
    · simp [hn,sampleMass]
    unfold c
    rw [sampleMass_card,div_mul_cancel₀ _ (by positivity),Nat.floor_natCast]
  have hm := (measurable_of_countable (fun k : ℕ => F ((k:ℝ)/n/(r-l)))).comp hc
  simpa only [Function.comp_def,heq,sampleHeight] using hm

theorem coded_power_measurable {fit : (Fin n → ℝ) → Bins} (hc : Coded fit)
    (γ ε : ℝ) (f : ℝ → ℝ) :
    Measurable fun X => powerLoss γ ε f X (fit X) := by
  refine hc.measurable (powerLoss γ ε f) (fun B => ?_)
  unfold powerLoss
  apply Finset.measurable_sum
  intro e _
  exact measurable_height_apply n e.1 e.2
    (fun y => ∫ t in e.1..e.2, powerDev γ (f t) (mixHeight ε y))

theorem coded_realized_measurable {fit : (Fin n → ℝ) → Bins} (hc : Coded fit)
    (γ : ℝ) (f : ℝ → ℝ) :
    Measurable fun X => realized γ f X (fit X) := by
  simpa only [powerLoss_zero] using coded_power_measurable hc γ 0 f

/-- A density-independent choice from a countable comparison family.
This is a measurable selection by existence, without a running-time guarantee. -/
def powerEstimator (α : ℝ) (w price : ℕ → ℝ) : Fit := fun n =>
  if h : 0 ≤ α ∧ 0 < w n ∧ w n ≤ 1 ∧ 0 ≤ price n then
    (exists_power_fit n h.1 h.2.1 h.2.2.1 h.2.2.2 zero_lt_one).choose
  else fun _ => {(0,1)}

section Rows
variable {w b price : ℕ → ℝ} {f g : ℝ → ℝ} {γ M : ℝ}
local notation "μ" => iidLaw (densLaw f)
local notation "scale" => countScale (Fast.gap w)

theorem powerEstimator_spec (ha : 0 ≤ α) (hw : 0 < w n) (hw' : w n ≤ 1) (hp : 0 ≤ price n) :
    Coded (powerEstimator α w price n) ∧
    ∀ X, NearMax (w n) 1 (criterion α (price n) X) (powerEstimator α w price n X) := by
  rw [powerEstimator,dite_eq_left ⟨ha,hw,hw',hp⟩]
  exact (exists_power_fit n ha hw hw' hp zero_lt_one).choose_spec

theorem powerEstimator_rows (ha : 0 ≤ α) (hw : Dense w) (hp : ∀ᶠ n in atTop, 0 ≤ price n) :
    ∀ᶠ n in atTop, Coded (powerEstimator α w price n) ∧
      ∀ X, NearMax (w n) 1 (criterion α (price n) X) (powerEstimator α w price n X) := by
  filter_upwards [hw.scales.identity,hp] with n hn hp'
  exact powerEstimator_spec ha hn.1 hn.2.1 hp'

def marginEstimator (α : ℝ) (w b : ℕ → ℝ) : Fit :=
  powerEstimator α w (fun n => (1+b n)*Fast.gap w n)

theorem marginEstimator_spec (ha : 0 ≤ α) (hw : Dense w) (hb : Margin w b) :
    ∀ᶠ n in atTop, Coded (marginEstimator α w b n) ∧
      ∀ X, NearMax (w n) 1 (criterion α ((1+b n)*Fast.gap w n) X)
        (marginEstimator α w b n X) := by
  apply powerEstimator_rows ha hw
  filter_upwards [hb.pos,hw.gap_top.eventually (eventually_gt_atTop 0)] with n hn hl
  exact mul_nonneg (by positivity) hl.le

theorem marginEstimator_fitted (f : ℝ → ℝ) (ha : 0 ≤ α) (hw : Dense w) (hb : Margin w b) :
    FittedRows f α w b (marginEstimator α w b) := by
  filter_upwards [marginEstimator_spec ha hw hb] with n hn
  exact Eventually.of_forall hn.2

/-- Sharp expected loss at every positive evaluation power, using only
the fitting power and deterministic width and margin sequences to fit. -/
theorem Model.estimator_power (h : Model f g α M) (hg : 0 < γ) (hw : Dense w)
    (hb : Margin w b) :
    Tendsto (fun n => (scale n)^2 *
      ∫ X, realized γ f X (marginEstimator α w b n X) ∂μ n)
      atTop (𝓝 (allocation f g γ/2)) := by
  apply h.expected_power hg hw hb (marginEstimator_fitted f h.power hw hb)
  filter_upwards [marginEstimator_spec h.power hw hb] with n hn
  exact (coded_realized_measurable hn.1 γ f).aestronglyMeasurable

/-- The same sample-only estimator, mixing its heights with uniform density. -/
theorem Model.estimator_uniform_power (h : Model f g α M) (hg : 0 ≤ γ) (hw : Dense w)
    (hb : Margin w b) :
    Tendsto (fun n => (scale n)^2 *
      ∫ X, powerLoss γ (1/n) f X (marginEstimator α w b n X) ∂μ n)
      atTop (𝓝 (allocation f g γ/2)) := by
  apply h.expected_uniform_power hg hw hb (marginEstimator_fitted f h.power hw hb)
  unfold MeasurablePower
  filter_upwards [marginEstimator_spec h.power hw hb] with n hn
  exact (coded_power_measurable hn.1 γ (1/n) f).aestronglyMeasurable

open scoped ENNReal in
theorem Model.estimator_smooth_kl (h : Model f g α M) (hw : Dense w) (hb : Margin w b) :
    (∀ᶠ n in atTop, (∫⁻ X, smoothKL f X (marginEstimator α w b n X) ∂μ n) < ∞) ∧
    Tendsto (fun n => (scale n)^2 *
      (∫⁻ X, smoothKL f X (marginEstimator α w b n X) ∂μ n).toReal)
      atTop (𝓝 (allocation f g 0/4)) := by
  apply h.expected_smooth_kl hw hb (marginEstimator_fitted f h.power hw hb)
  filter_upwards [marginEstimator_spec h.power hw hb,eventually_ge_atTop 2] with n hn hn'
  have hm : Measurable fun X => smoothDev f X (marginEstimator α w b n X) :=
    coded_power_measurable hn.1 0 (1/n) f
  refine (hm.div_const 2).ennreal_ofReal.aemeasurable.congr ?_
  filter_upwards [h.dens.reg n] with X hx
  exact (smooth_kl_eq h.dens h.regular.pos hn' (hn.2 X).valid.1 hx.mem).symm

end Rows
end OracleCount.Penalised.Extreme.Fast
