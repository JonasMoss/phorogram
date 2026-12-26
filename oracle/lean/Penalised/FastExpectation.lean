module
public import Penalised.FastEnvelope
import Mathlib.Tactic

/-! Mean absolute convergence of the scaled integrated squared error at fast widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {γ M : ℝ} {n : ℕ} {X : Fin n → ℝ} {D : Bins}

/-- Even on the exceptional samples the loss grows at most linearly in n. -/
theorem crude_loss (hf : Continuous f) (hn : 0 < n) {w : ℝ} (hw : 1 ≤ n*w)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hD : Valid w D) :
    histLoss f X D ≤ (2*(∫ x in (0:ℝ)..1, f x^2)+2)*n := by
  have hu := (unit_partition (G := 1) (by decide)).free
  have hs := (refines_unit hD.1).sum_sampleMass hu hD.1 (b := (0,1)) (by simp) X
  rw [children_unit hD.1,sampleMass_unit X hn hX] at hs
  have hi : IntervalIntegrable (fun x => f x^2) volume 0 1 := (hf.pow 2).intervalIntegrable (μ := volume) 0 1
  have hnn (e : ℝ × ℝ) : 0 ≤ sampleMass X e.1 e.2 := by rw [sampleMass_card]; positivity
  have hle (e : ℝ × ℝ) (he : e ∈ D) :
      binLossOf f X e.1 e.2 ≤ 2*(∫ x in e.1..e.2, f x^2) + 2*n*sampleMass X e.1 e.2 := by
    have ho := hD.1.proper e he
    have ht := sub_pos.mpr ho.2.1
    have hm : sampleMass X e.1 e.2 ≤ 1 :=
      (Finset.single_le_sum (f := fun e : ℝ × ℝ => sampleMass X e.1 e.2)
        (fun e _ => hnn e) he).trans_eq hs
    have hh : sampleHeight X e.1 e.2 ≤ n :=
      (div_le_iff₀ ht).mpr (hm.trans (hw.trans
        (mul_le_mul_of_nonneg_left (hD.2 e he) (Nat.cast_nonneg _))))
    let y := sampleHeight X e.1 e.2
    have hy : 0 ≤ y := div_nonneg (hnn e) ht.le
    have heq : (e.2-e.1)*y = sampleMass X e.1 e.2 := mul_div_cancel₀ _ ht.ne'
    have hj : IntervalIntegrable (fun x => f x^2) volume e.1 e.2 := (hf.pow 2).intervalIntegrable (μ := volume) e.1 e.2
    refine (intervalIntegral.integral_mono_on ho.2.1.le
      (((hf.sub (continuous_const (y := y))).pow 2).intervalIntegrable _ _)
      ((hj.const_mul 2).add (intervalIntegrable_const (c := 2*y^2)))
      (fun x _ => by dsimp; nlinarith [sq_nonneg (f x+y)])).trans ?_
    rw [intervalIntegral.integral_add (hj.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,← heq]
    change y ≤ n at hh
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg ht.le hy)]
  rw [hD.1.histLoss_cont X hf]
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hs,sum_integral_eq hD.1 hi]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ ∫ x in (0:ℝ)..1, f x^2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _)
  nlinarith

private theorem mean_error {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {Y R : Ω → ℝ} {A : Set Ω} {W H c ε : ℝ}
    (hm : AEStronglyMeasurable Y ν) (hY : ∀ᵐ x ∂ν, 0 ≤ Y x ∧ Y x ≤ H)
    (hW : 0 < W) (hH : 0 ≤ H) (hr : ∀ x, 0 ≤ R x) (hi : Integrable R ν)
    (he : ∀ᵐ x ∂ν, x ∉ A → Y x ≤ W+R x) (hε : 0 < ε) :
    Integrable Y ν ∧ (∫ x, |Y x-c| ∂ν) ≤ ε + ν.real {x | ε ≤ |Y x-c|}*(W+|c|) +
      (∫ x, R x ∂ν) + ν.real A*H := by
  have hI : Integrable Y ν := (integrable_const H).mono' hm (hY.mono fun x hx => by
    rw [Real.norm_of_nonneg hx.1]; exact hx.2)
  let s := toMeasurable ν {x | ε ≤ |Y x-c|}
  let t := toMeasurable ν A
  have hs : MeasurableSet s := measurableSet_toMeasurable _ _
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  have hj : Integrable (s.indicator fun _ => W+|c|) ν := (integrable_const _).indicator hs
  have hk : Integrable (t.indicator fun _ => H) ν := (integrable_const _).indicator ht
  refine ⟨hI,(integral_mono_ae ((hI.sub (integrable_const c)).abs)
    ((((integrable_const ε).add hj).add hi).add hk) ?_).trans_eq ?_⟩
  · filter_upwards [hY,he] with x hx he'
    simp only [Pi.add_apply,Pi.sub_apply]
    have ht' : 0 ≤ t.indicator (fun _ => H) x := indicator_nonneg (fun _ _ => hH) _
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs]
      have hb := abs_sub (Y x) c
      rw [abs_of_nonneg hx.1] at hb
      by_cases hxt : x ∈ t
      · rw [indicator_of_mem hxt]; linarith [hr x,hx.2]
      have ha : x ∉ A := fun hh => hxt (subset_toMeasurable ν A hh)
      linarith [he' ha]
    rw [indicator_of_notMem hxs]
    have hlt : |Y x-c| < ε := lt_of_not_ge fun h =>
      hxs (subset_toMeasurable ν {x | ε ≤ |Y x-c|} h)
    linarith [hr x]
  · simp only [Pi.add_apply]
    have h1 : Integrable (fun x => ε + s.indicator (fun _ => W+|c|) x) ν :=
      (integrable_const _).add hj
    have h2 : Integrable (fun x => ε + s.indicator (fun _ => W+|c|) x + R x) ν := h1.add hi
    rw [integral_add h2 hk,integral_add h1 hi,integral_add (integrable_const _) hj,
      integral_indicator_const _ hs,integral_indicator_const _ ht,integral_const,probReal_univ,
      one_smul,smul_eq_mul,smul_eq_mul]
    simp [s,t,Measure.real]

variable {w b : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap w
local notation "δ" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

def MeasurableLoss (f : ℝ → ℝ) (E : Fit) :=
  ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => histLoss f X (E n X)) (iidLaw (densLaw f) n)

theorem mean_abs_poly (k : ℕ) (hf : Dens f g) (hw : Dense w)
    {Y : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {c J W B C : ℝ}
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (Y n) (μ n))
    (hprob : ConvergesProb μ (fun n X => (δ n)^2*Y n X) c)
    (hJ : 0 < J) (hW : 0 < W) (hB : 0 < B) (_hC : 0 < C)
    (hall : ∀ᶠ n in atTop, ∀ᵐ X ∂μ n, 0 ≤ Y n X ∧ Y n X ≤ J*(n:ℝ)^(k+1))
    (hbnd : ∀ᶠ n in atTop, ∃ (R : (Fin n → ℝ) → ℝ) (A : Set (Fin n → ℝ)),
      (∀ X, 0 ≤ R X) ∧ Integrable R (μ n) ∧ (∫ X, R X ∂μ n) ≤ C/Λ n ∧
      (μ n).real A ≤ B/n^(k+2) ∧ ∀ᵐ X ∂μ n, X ∉ A → (δ n)^2*Y n X ≤ W+R X) :
    (∀ᶠ n in atTop, Integrable (Y n) (μ n)) ∧
    Tendsto (fun n => ∫ X, |(δ n)^2*Y n X - c| ∂μ n) atTop (𝓝 0) := by
  have := hf.prob
  constructor
  · filter_upwards [hall,hm] with n hn hm'
    apply (integrable_const (J*(n:ℝ)^(k+1))).mono' hm'
    filter_upwards [hn] with X hx
    rw [Real.norm_of_nonneg hx.1]; exact hx.2
  apply tendsto_order.mpr
  refine ⟨fun z hz => Eventually.of_forall fun _ =>
    hz.trans_le (integral_nonneg fun _ => abs_nonneg _),?_⟩
  intro z hz
  have he : 0 < z/4 := by positivity
  have hp := (hprob (z/4) he).mul_const (W+|c|)
  rw [zero_mul] at hp
  have hr : Tendsto (fun n => C/Λ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hw.gap_top
  have ht : Tendsto (fun n => B*J/δ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hw.scales.count_top
  filter_upwards [hall,hm,hbnd,hp.eventually_lt_const he,hr.eventually_lt_const he,
    ht.eventually_lt_const he,hw.gap_top.eventually (eventually_ge_atTop 1),
    hw.scales.count_top.eventually (eventually_gt_atTop 0),eventually_ge_atTop 1]
    with n hn hm' hbd hp' hr' ht' hl hd hn'
  obtain ⟨R,A,hR,hi,hmean,hA,hgood⟩ := hbd
  have hY : ∀ᵐ X ∂μ n, 0 ≤ (δ n)^2*Y n X ∧
      (δ n)^2*Y n X ≤ (δ n)^2*(J*(n:ℝ)^(k+1)) := by
    filter_upwards [hn] with X hx
    exact ⟨mul_nonneg (sq_nonneg _) hx.1,
      mul_le_mul_of_nonneg_left hx.2 (sq_nonneg _)⟩
  have hrare : (μ n).real A*((δ n)^2*(J*(n:ℝ)^(k+1))) ≤ B*J/δ n := by
    refine (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ (δ n)^2*(J*(n:ℝ)^(k+1)))).trans ?_
    have hl' := zero_lt_one.trans_le hl
    have ht0 : (0:ℝ) < n := by exact_mod_cast hn'
    rw [show k+2 = k+1+1 by omega,pow_succ]
    field_simp
    rw [scale_identity n hl']
    field_simp
    exact hl
  refine (mean_error (c := c) (hm'.const_mul _) hY hW (by positivity) hR hi hgood he).2.trans_lt ?_
  change (μ n).real {X | z/4 ≤ |(δ n)^2*Y n X-c|}*(W+|c|) < z/4 at hp'
  linarith only [hp',hr',ht',hmean,hrare]

theorem mean_abs_of_envelope (hf : Dens f g) (hw : Dense w)
    {Y : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {c J W B C : ℝ}
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (Y n) (μ n))
    (hprob : ConvergesProb μ (fun n X => (δ n)^2*Y n X) c)
    (hJ : 0 < J) (hW : 0 < W) (hB : 0 < B) (_hC : 0 < C)
    (hall : ∀ᶠ n in atTop, ∀ᵐ X ∂μ n, 0 ≤ Y n X ∧ Y n X ≤ J*n)
    (hbnd : ∀ᶠ n in atTop, ∃ (R : (Fin n → ℝ) → ℝ) (A : Set (Fin n → ℝ)),
      (∀ X, 0 ≤ R X) ∧ Integrable R (μ n) ∧ (∫ X, R X ∂μ n) ≤ C/Λ n ∧
      (μ n).real A ≤ B/n^2 ∧ ∀ᵐ X ∂μ n, X ∉ A → (δ n)^2*Y n X ≤ W+R X) :
    (∀ᶠ n in atTop, Integrable (Y n) (μ n)) ∧
    Tendsto (fun n => ∫ X, |(δ n)^2*Y n X - c| ∂μ n) atTop (𝓝 0) := by
  exact mean_abs_poly 0 hf hw hm hprob hJ hW hB _hC (by simpa using hall) (by simpa using hbnd)

set_option maxHeartbeats 900000 in
theorem Model.l2_mean_abs (h : Model f g γ M) (hw : Dense w) (hb : Margin w b)
    (hE : FittedRows f γ w b E) (hm : MeasurableLoss f E) :
    (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (E n X)) (μ n)) ∧
    Tendsto (fun n => ∫ X, |(δ n)^2*histLoss f X (E n X) - allocation f g 1/2| ∂μ n)
      atTop (𝓝 0) := by
  have := h.dens.prob
  unfold MeasurableLoss at hm
  obtain ⟨W,B,C,hW,hB,hC,hbnd⟩ := h.envelope hw hb hE
  let J := 2*(∫ x in (0:ℝ)..1, f x^2)+2
  have hJ : 0 < J := by
    have h0 : 0 ≤ ∫ x in (0:ℝ)..1, f x^2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _)
    unfold J
    positivity
  have hu : ∀ᶠ n : ℕ in atTop, 1 ≤ (n:ℝ)*w n := by
    filter_upwards [hw.scales.mass_top.eventually (eventually_ge_atTop 1),
      hw.gap_top.eventually (eventually_ge_atTop 1)] with n hn hl
    exact hl.trans ((one_le_div (zero_lt_one.trans_le hl)).mp hn)
  apply mean_abs_of_envelope h.dens hw hm (h.cross_l2 hw hb hE) hJ hW hB hC _ hbnd
  ·
    filter_upwards [hu,hE,eventually_ge_atTop 1] with n hn he hn'
    filter_upwards [he,h.dens.reg n] with X hx hx'
    exact ⟨histLoss_nonneg _ _ _,crude_loss h.dens.cont hn' hn hx'.mem hx.valid⟩

/-- The sharp MISE limit for every fixed fitting power. -/
theorem Model.expected_l2 (h : Model f g γ M) (hw : Dense w) (hb : Margin w b)
    (hE : FittedRows f γ w b E) (hm : MeasurableLoss f E) :
    Tendsto (fun n => (δ n)^2 * ∫ X, histLoss f X (E n X) ∂μ n)
      atTop (𝓝 (allocation f g 1/2)) := by
  have := h.dens.prob
  obtain ⟨hi,ht⟩ := h.l2_mean_abs hw hb hE hm
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [hi] with n hn
  rw [Real.dist_eq,← integral_const_mul]
  refine le_trans (le_of_eq ?_) (abs_integral_le_integral_abs
    (f := fun X => (δ n)^2*histLoss f X (E n X)-allocation f g 1/2))
  rw [integral_sub (hn.const_mul _) (integrable_const _),integral_const,probReal_univ,one_smul]

end OracleCount.Penalised.Extreme.Fast
