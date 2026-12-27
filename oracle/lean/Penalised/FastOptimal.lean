module
public import Penalised.FastOverprice
public import Penalised.FastPowerMean
public import Penalised.FastEvents
public import Penalised.FastAbove
public import Penalised.FastLongTilt
public import Penalised.FastPriceCompact
import Mathlib.Tactic

/-! Sharp lower bounds for prices with lower limit at least one. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology

variable {f g : ℝ → ℝ} {α γ M : ℝ} {w p : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap w
local notation "δ" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

variable {l : Filter (Σ n : ℕ, Fin n → ℝ)}

theorem Model.bias_fixed (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hl : letI := h.dens.prob; l ≤ probFilter μ) {s : ℝ} (hs : 1 ≤ s)
    (hp : Tendsto (fun z => p z.1) l (𝓝 (s^3))) (he : PriceRows f α w p E) :
    Tendsto (fun z => Bias.scaledBias f γ (δ z.1) (E z.1 z.2)) l
      (𝓝 (s^2*(allocation f g γ/2))) := by
  have := h.dens.prob
  have ht := (probFilter_fst μ).mono_left hl
  have hs' := zero_lt_one.trans_le hs
  obtain ⟨S,T,hS,hT,hsc,hco⟩ := h.events hw (show 0 ≤ s^3+1 by positivity)
  have hn := (probFilter_ae μ he).filter_mono hl
  obtain ⟨⟨K,_,hc⟩,hcost⟩ := h.above_fixed hw ht (one_le_pow₀ hs) (lt_add_one _) hp
    hS hT (hsc.filter_mono hl) (hco.filter_mono hl) hn
  rw [target_slope h.positive hs] at hcost
  exact (h.long_transfer_scaled hg (hw.scales.count_top.comp ht)
    (hn.mono fun _ hz => hz.valid.1) (hw.gap_top.comp ht) hc s hs' hcost).1

theorem Model.allocation_nn (h : Model f g α M) (γ : ℝ) : 0 ≤ allocation f g γ := by
  unfold allocation
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg zero_le_one
  intro x hx
  have := h.regular.pos x hx
  unfold Bias.profile
  positivity

theorem Model.escape_support (h : Model f g α M) (hg : 0 ≤ γ)
    (hd : Tendsto (fun z => δ z.1) l atTop)
    (he : ∀ᶠ z in l, FreePartition (E z.1 z.2))
    (hq : Tendsto (fun z => tally α f (δ z.1) (E z.1 z.2)) l (𝓝 0))
    {x c : ℝ} (hx : 0 < x) (hc : 2*c < 3*x^2*allocation f g γ) :
    ∀ᶠ z in l, c < Bias.scaledBias f γ (δ z.1) (E z.1 z.2) := by
  obtain ⟨K,hK,hk⟩ := h.domination γ
  have ht := h.tilt_limit hg (u := 0) (v := 1) (fun x hx => by
    have := h.regular.pos x hx
    simp only [Bias.ratio,zero_add,one_mul]
    positivity) hd he
  simp only [zero_mul,zero_add,one_mul] at ht
  obtain ⟨y,hy,hy'⟩ := exists_between hc
  have hz := hq.const_mul (2*x^3*K)
  rw [mul_zero] at hz
  filter_upwards [ht x hx y hy',he,hd.eventually (eventually_gt_atTop 0),
    hz.eventually (gt_mem_nhds (sub_pos.mpr hy))]
    with z hz hv hd' hq'
  have hle : tally γ f (δ z.1) (E z.1 z.2) ≤ K*tally α f (δ z.1) (E z.1 z.2) := by
    unfold tally total
    rw [← mul_div_assoc,Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ hd'.le
    apply Finset.sum_le_sum
    intro e ha
    have ho := hv.proper e ha
    obtain ⟨x,hx,hx'⟩ := Bias.avg_attained h.dens.cont ho
    have hi := Icc_subset_Icc ho.1 ho.2.2 (Ioo_subset_Icc_self hx)
    have hf := h.regular.pos x hi
    change Bias.avg f e ^ γ ≤ K * Bias.avg f e ^ α
    rw [← hx']
    exact ((div_lt_iff₀ (by positivity : 0 < f x ^ α)).mp (hk x hi)).le
  linarith only [hz,hq',mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2*x^3)]

theorem Model.escape_floor (h : Model f g α M) (hg : 0 ≤ γ)
    (hd : Tendsto (fun z => δ z.1) l atTop)
    (he : ∀ᶠ z in l, FreePartition (E z.1 z.2))
    (hq : Tendsto (fun z => tally α f (δ z.1) (E z.1 z.2)) l (𝓝 0))
    {c : ℝ} (hc : c < allocation f g γ/2) :
    ∀ᶠ z in l, c < Bias.scaledBias f γ (δ z.1) (E z.1 z.2) := by
  exact h.escape_support hg hd he hq (x := 1) one_pos (by linarith [h.allocation_nn γ])

def AtLeastCritical (p : ℕ → ℝ) := ∀ x < (1:ℝ), ∀ᶠ n in atTop, x < p n

theorem Model.bias_floor (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hp : AtLeastCritical p) (he : PriceRows f α w p E)
    {c : ℝ} (hc : c < allocation f g γ/2) :
    letI := h.dens.prob
    ∀ᶠ z in probFilter μ, c < Bias.scaledBias f γ (δ z.1) (E z.1 z.2) := by
  have := h.dens.prob
  apply eventually_of_price_limits (p := fun z => p z.1)
    (fun x hx => (probFilter_fst μ).eventually (hp x hx))
  · intro l hl s hs ht
    exact (h.bias_fixed hw hg hl hs ht he).eventually (lt_mem_nhds (hc.trans_le
      (le_mul_of_one_le_left (div_nonneg (h.allocation_nn γ) (by norm_num)) (one_le_pow₀ hs))))
  intro l hl ht
  have hn := (probFilter_ae μ he).filter_mono hl
  exact h.escape_floor hg (hw.scales.count_top.comp ((probFilter_fst μ).mono_left hl))
    (hn.mono fun _ hz => hz.valid.1) (h.overprice hw hl ht hn) hc

theorem Model.projection_floor (h : Model f g α M) (hg : 0 ≤ γ)
    {ε : ℝ} (hm : ε ∈ Icc (0:ℝ) 1) (hp : 0 < γ ∨ 0 < ε)
    {n : ℕ} {X : Fin n → ℝ} {D : Bins} (hv : FreePartition D) (d : ℝ) :
    0 ≤ powerLoss γ ε f X D ∧ Bias.scaledBias f γ d D ≤ d^2 * powerLoss γ ε f X D := by
  have hn (e) (he : e ∈ D) (x : ℝ) (hx : 0 < x) :
      0 ≤ powerDev γ x (mixHeight ε (sampleHeight X e.1 e.2)) := by
    have hy := mul_nonneg (sub_nonneg.mpr hm.2)
      (div_nonneg (mass_bounds X e.1 e.2).1 (sub_pos.mpr (hv.proper e he).2.1).le)
    rcases hg.eq_or_lt with h0|hg'
    · subst γ
      exact dev_nn hx (add_pos_of_nonneg_of_pos hy (hp.resolve_left (lt_irrefl _)))
    exact power_nonneg hg' hx (add_nonneg hy hm.1)
  constructor
  · apply Finset.sum_nonneg
    intro e he
    have ho := hv.proper e he
    exact intervalIntegral.integral_nonneg ho.2.1.le fun t ht =>
      hn e he _ (h.regular.pos t (Icc_subset_Icc ho.1 ho.2.2 ht))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro e he
  have ho := hv.proper e he
  obtain ⟨x,hx,hx'⟩ := Bias.avg_attained h.dens.cont ho
  have hf := h.regular.pos x (Icc_subset_Icc ho.1 ho.2.2 (Ioo_subset_Icc_self hx))
  unfold powerDev
  rw [Bias.decomposition h.dens.cont ((Bias.phi_cont hg).comp h.dens.cont) ho]
  exact le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr ho.2.1).le
    (hn e he _ (hx' ▸ hf : 0 < Bias.avg f e)))

variable {ε : ℕ → ℝ}

/-- A sharp lower bound for every normalized price with liminf at least one.
For zero evaluation power use strictly positive smoothing. -/
theorem Model.expected_floor (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hp : AtLeastCritical p) (he : PriceRows f α w p E)
    (hm : ∀ᶠ n in atTop, ε n ∈ Icc (0:ℝ) 1 ∧ (0 < γ ∨ 0 < ε n))
    (hi : ∀ᶠ n in atTop, Integrable (fun X => powerLoss γ (ε n) f X (E n X)) (μ n))
    {c : ℝ} (hc : c < allocation f g γ/2) :
    ∀ᶠ n in atTop, c < (δ n)^2 * ∫ X, powerLoss γ (ε n) f X (E n X) ∂μ n := by
  have := h.dens.prob
  obtain ⟨y,hy,hy'⟩ := exists_between hc
  let A := fun n => {X | ¬ y < Bias.scaledBias f γ (δ n) (E n X)}
  have ha : Tendsto (fun n => (μ n).real (A n)) atTop (𝓝 0) := h.bias_floor hw hg hp he hy'
  have hl := (tendsto_const_nhds (x := y)).sub (ha.mul_const y)
  rw [zero_mul,sub_zero] at hl
  filter_upwards [hl.eventually (lt_mem_nhds hy),he,hm,hi] with n hn hv hm' hi'
  let S := toMeasurable (μ n) (A n)
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  rw [← integral_const_mul]
  refine lt_of_lt_of_le (b := ∫ X, y - S.indicator (fun _ => y) X ∂μ n) ?_ ?_
  · rw [integral_sub (integrable_const _) ((integrable_const _).indicator hs),
      integral_indicator_const _ hs,integral_const,probReal_univ,one_smul,smul_eq_mul]
    simpa [S,Measure.real] using hn
  apply integral_mono_ae ((integrable_const _).sub ((integrable_const _).indicator hs))
    (hi'.const_mul _)
  filter_upwards [hv] with X hX
  obtain ⟨hnn,hb⟩ := h.projection_floor hg hm'.1 hm'.2 (X := X) hX.valid.1 (δ n)
  simp only [Pi.sub_apply]
  by_cases hx : X ∈ S
  · rw [indicator_of_mem hx,sub_self]
    exact mul_nonneg (sq_nonneg _) hnn
  rw [indicator_of_notMem hx,sub_zero]
  exact le_trans (le_of_not_gt fun hgt => hx (subset_toMeasurable (μ n) (A n)
    (not_lt.mpr hgt.le))) hb

end OracleCount.Penalised.Extreme.Fast
