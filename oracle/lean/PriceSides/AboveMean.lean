module
public import PriceSides.Above
import Mathlib.Tactic

/-! **Prices above L: the mean loss.** An integrable bound for the loss at all bounded prices of at least L, and
the limit of the mean loss at the price qL with q > 1. A fit at the price qL is nearly best at the price L, up to
a multiple of the number of bins of a fixed good partition. So the bound at the price L is enough. -/
noncomputable section
@[expose] public section
namespace OracleCount.PriceSides
open Real MeasureTheory Set Filter Topology Penalised Penalised.Extreme Penalised.Extreme.Fast
open scoped Classical

/-- Outside a rare event the scaled loss is at most a constant plus an integrable remainder. -/
def Envelope (f : ℝ → ℝ) (u : ℕ → ℝ) (E : Fit) : Prop :=
    ∃ W B C : ℝ, 0 < W ∧ 0 < B ∧ 0 < C ∧ ∀ᶠ n in atTop,
      ∃ (R : (Fin n → ℝ) → ℝ) (A : Set (Fin n → ℝ)),
        (∀ X, 0 ≤ R X) ∧ Integrable R (iidLaw (densLaw f) n) ∧ (∫ X, R X ∂iidLaw (densLaw f) n) ≤ C/Fast.gap u n ∧
        (iidLaw (densLaw f) n).real A ≤ B/n^2 ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, X ∉ A → (countScale (Fast.gap u) n)^2*histLoss f X (E n X) ≤ W+R X

section
variable {f g : ℝ → ℝ} {γ M : ℝ} {u ρ : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap u
local notation "δ" => countScale (Fast.gap u)
local notation "μ" => iidLaw (densLaw f)

set_option maxHeartbeats 1400000 in
theorem envelope (h : Model f g γ M) (hw : Dense u) {R₀ : ℝ} (hb : ∀ᶠ n in atTop, ρ n ∈ Icc 1 R₀)
    (hE : PriceRows f γ u ρ E) : Envelope f u E := by
  have := h.dens.prob
  set θ : ℝ := 1/8 with hθ
  have ht₀ : 0 < θ := by norm_num [θ]
  have ht₁ : θ ≤ 1/8 := le_rfl
  have hprice := hb
  have hR : 1 ≤ R₀ := by obtain ⟨n,h1,h2⟩ := hb.exists; linarith
  have hR0 : 0 < R₀ := by linarith
  obtain ⟨K,H,Z,hgeom⟩ := h.geometry
  obtain ⟨F,C,B,hfc,hB,hsc⟩ := hw.score_bound h.dens h.means h.a_pos h.A_pos
  obtain ⟨c,B',hc,hB',hrel⟩ := hw.relative h.dens h.means h.a_pos h.A_pos
  obtain ⟨P,hP,hp⟩ := hw.budgets h.dens h.means h.a_pos h.A_pos
  obtain ⟨Q,hQ,hq⟩ := h.noise_budget_gap hw ht₀ ht₁
  obtain ⟨U,hU,hu⟩ := h.domination 1
  have hW := ceiling_pos h.positive
  have hcr : Tendsto (fun n => crossRate (Λ n)) atTop (𝓝 0) := by
    simpa [crossRate] using (log_ratio hw.gap_top).sqrt
  have small (x y : ℝ) (hy : 0 < y) :
      ∀ᶠ n in atTop, x*relativeRate u n ≤ y ∧ crossRate (Λ n)*x ≤ y := by
    have h1 := hw.relative_zero.const_mul x
    have h2 := hcr.mul_const x
    rw [mul_zero] at h1
    rw [zero_mul] at h2
    exact (h1.eventually (ge_mem_nhds hy)).and (h2.eventually (ge_mem_nhds hy))
  refine ⟨U*(R₀*(3*ceilingCost M+20)/θ),B+B',(2*(R₀/θ))*U*(P+Q),by positivity,by positivity,by positivity,?_⟩
  filter_upwards [hp,hq,hsc,hrel,hE,h.upper hw,eventually_ge_atTop 2,
    hw.gap_top.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp hw.gap_top).eventually (eventually_ge_atTop 1),
    hw.scales.count_top.eventually (eventually_ge_atTop 1),
    hw.scales.count_top.eventually (eventually_ge_atTop (h.A^γ)),
    hprice,
    hw.draft_zero.eventually (ge_mem_nhds zero_lt_one),
    small (F γ) (θ/4) (by positivity),small (C γ) (θ/4) (by positivity),
    small c (1/2) (by norm_num),
    small (centeredCost h.a h.A K H Z 1 (1/h.v)) (θ/4) (by positivity),
    small (4*globalFactor h.a h.A*(K+1)*Z.card+2*h.A) 1 one_pos]
    with n hp hq hsc hrel hfit hupper hn hl hg hd ha hpr he hf hc' hr hs hs'
  obtain ⟨S,hS,hi,hm,hsx⟩ := hp
  obtain ⟨T,hT,hj,ht,htx⟩ := hq
  let A := {X : Fin n → ℝ | ¬ ScoreOK f X (u n) h.A (relativeRate u n) F C} ∪
    {X | ¬ Relative f X (u n) (c*relativeRate u n)}
  have hst : Integrable (fun X => S X+T X) (μ n) := hi.add hj
  refine ⟨fun X => (2*(R₀/θ))*U*(S X+T X),A,fun X => mul_nonneg (by positivity)
    (add_nonneg (hS X) (hT X)),hst.const_mul _,?_,?_,?_⟩
  · rw [integral_const_mul,integral_add hi hj,mul_div_assoc _ (P+Q),add_div]
    exact mul_le_mul_of_nonneg_left (add_le_add hm ht) (by positivity)
  · rw [add_div]
    exact (measureReal_union_le _ _).trans (add_le_add hsc hrel)
  filter_upwards [hsx,htx,hfit,h.dens.reg n] with X hsx htx hD hx hgood
  simp only [A,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at hgood
  have hl' : 0 < Λ n := by linarith
  have hd' : 0 < δ n := by linarith
  have hid := scale_identity n hl'
  have bound := fun p (hpr : p ∈ Icc (1/2+4*θ) 2) D (hD : Valid (u n) D) =>
    h.sandwich_gap (p := p) hgeom hn hd hl hg hid ht₀ ht₁ hpr
    (fun i => Ioo_subset_Ico_self (hx.mem i)) (hS X) (hT X) hsx hgood.1 hf.1
    ⟨mul_nonneg (hfc γ).2 (sqrt_nonneg _),hc'.1⟩ ((div_le_one hd').mpr ha)
    hs.2 hs'.2 hD (htx D hD)
  obtain ⟨a,D,hv,hshort,hopt,h1,h2⟩ := hupper 1 ⟨le_rfl,by norm_num⟩
  have eq : tally γ f (δ n) D = Bias.priceCount f γ (Λ n) (δ n) D := by
    rw [tally_eq f γ (Λ n),shortCount,hshort]; simp [total]
  rw [← eq] at h1
  have cost : Bias.scaledBias f γ (δ n) D + tally γ f (δ n) D ≤ ceilingCost M + 3 := by
    linarith only [hopt,benchmark_le h.positive (le_refl 1) (by norm_num),
      (abs_le.mp h2).2,(abs_le.mp h1).2,he]
  refine (h.loss_dom hu hn hd' hl' hid hr.1 hgood.2 hD.valid).trans ?_
  rw [show U*(R₀*(3*ceilingCost M+20)/θ)+(2*(R₀/θ))*U*(S X+T X) =
    U*((R₀*(3*ceilingCost M+20)+2*R₀*(S X+T X))/θ) by ring]
  apply mul_le_mul_of_nonneg_left _ hU.le
  have hV : 0 < δ n*Λ n := mul_pos hd' hl'
  -- the scaled distance to the baseline is linear in the price
  let x : ℝ → Bins → ℝ := fun p D => (baseline γ f X - criterion γ (p*Λ n) X D)/(δ n*Λ n)
  have lin (p : ℝ) (D : Bins) : x p D = x 1 D+(p-1)*(x 2 D-x 1 D) := by
    simp only [x,criterion]; field_simp; ring
  have pen : 0 ≤ x 2 (E n X)-x 1 (E n X) := by
    have : x 2 (E n X)-x 1 (E n X) = penalty γ X (E n X)/δ n := by
      simp only [x,criterion]; field_simp; ring
    rw [this]
    refine div_nonneg (Finset.sum_nonneg fun e he => ?_) hd'.le
    have hb := mass_bounds X e.1 e.2
    exact mul_nonneg (rpow_nonneg (div_nonneg hb.1
      (sub_pos.mpr (hD.valid.1.proper e he).2.1).le) _) (sub_nonneg.mpr hb.2)
  have one : (1:ℝ) ∈ Icc (1/2+4*θ) 2 := by norm_num [θ]
  have two : (2:ℝ) ∈ Icc (1/2+4*θ) 2 := by norm_num [θ]
  have b1 : θ*(Bias.scaledBias f γ (δ n) (E n X)+fluctuation γ f X (δ n) (Λ n) (E n X))-6-2*T X-S X ≤ x 1 (E n X) :=
    (bound 1 one _ hD.valid).1
  have b2 : θ*(Bias.scaledBias f γ (δ n) D+fluctuation γ f X (δ n) (Λ n) D)-6-2*T X-S X ≤ x 1 D := (bound 1 one D hv).1
  have b3 : x 1 D ≤ 3*(Bias.scaledBias f γ (δ n) D+tally γ f (δ n) D)+4+S X := (bound 1 one D hv).2
  have b4 : x 2 D ≤ 3*(Bias.scaledBias f γ (δ n) D+tally γ f (δ n) D)+4+S X := (bound 2 two D hv).2
  have b5 : 0 ≤ θ*(Bias.scaledBias f γ (δ n) D+fluctuation γ f X (δ n) (Λ n) D) :=
    mul_nonneg ht₀.le (add_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun e he =>
      nonneg_gap hgeom h.dens.cont h.power e (hv.1.proper _ he)))
      (measures h.dens.cont h.v_pos h.weights hd' hv.1 X hl').2.2.2)
  have hcmp : x (ρ n) (E n X) ≤ x (ρ n) D+1 := by
    have h₃ := div_le_div_of_nonneg_right (hD.bound D hv) hV.le
    have h₄ := one_div_le_one_div_of_le one_pos (one_le_mul_of_one_le_of_one_le hd hl)
    simp only [x,div_eq_mul_inv] at h₃ h₄ ⊢
    linarith only [h₃,h₄]
  rw [lin (ρ n) D,lin (ρ n) (E n X)] at hcmp
  have b6 : 0 ≤ (ρ n-1)*(x 2 (E n X)-x 1 (E n X)) := mul_nonneg (sub_nonneg.mpr hpr.1) pen
  have hST : 0 ≤ S X+T X := add_nonneg (hS X) (hT X)
  have b7 : (ρ n-1)*(x 2 D-x 1 D) ≤ (R₀-1)*(3*ceilingCost M+19+2*(S X+T X)) := by
    refine (mul_le_mul_of_nonneg_left (show x 2 D-x 1 D ≤ 3*ceilingCost M+19+2*(S X+T X) by linarith)
      (sub_nonneg.mpr hpr.1)).trans (mul_le_mul_of_nonneg_right (by linarith [hpr.2]) (by linarith))
  rw [le_div_iff₀ ht₀]
  nlinarith only [b1,b3,hcmp,b6,b7,cost,hR,hST]

end

variable {f g : ℝ → ℝ} {α γ M : ℝ} {w ε : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap w
local notation "δ" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

/-- Pay for the original exceptional set in the integrable remainder, leaving
the new exceptional set free to have an arbitrarily high polynomial exponent. -/
theorem integrable_envelope {p : ℕ → ℝ} (h : Model f g α M) (hw : Dense w) (hb : Envelope f w E)
    (he : PriceRows f α w p E) :
    ∃ W C : ℝ, 0 < W ∧ 0 < C ∧ ∀ᶠ n in atTop,
      ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (μ n) ∧
        (∫ X, R X ∂μ n) ≤ C/Λ n ∧
        ∀ᵐ X ∂μ n, (δ n)^2*histLoss f X (E n X) ≤ W+R X := by
  have := h.dens.prob
  obtain ⟨W,B,C,hW,hB,hC,hbnd⟩ := hb
  let J := 2*(∫ x in (0:ℝ)..1, f x^2)+2
  have hJ : 0 < J := by
    have h0 : 0 ≤ ∫ x in (0:ℝ)..1, f x^2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _)
    unfold J
    positivity
  refine ⟨W,C+B*J,hW,by positivity,?_⟩
  filter_upwards [hbnd,he,eventually_ge_atTop 1,hw.gap_top.eventually (eventually_ge_atTop 1),
    hw.scales.mass_top.eventually (eventually_ge_atTop 1),
    hw.scales.count_top.eventually (eventually_ge_atTop 1)] with n hn hfit hn' hl hu hd
  obtain ⟨R,A,hR,hi,hmean,hA,hgood⟩ := hn
  let S := toMeasurable (μ n) A
  let H := (δ n)^2*(J*n)
  have hH : 0 ≤ H := by unfold H; positivity
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  have hj : Integrable (S.indicator fun _ => H) (μ n) := (integrable_const _).indicator hs
  refine ⟨fun X => R X + S.indicator (fun _ => H) X,
    fun X => add_nonneg (hR X) (indicator_nonneg (fun _ _ => hH) _),hi.add hj,?_,?_⟩
  · rw [integral_add hi hj,integral_indicator_const _ hs,smul_eq_mul,add_div]
    apply add_le_add hmean
    have hS : (μ n).real S = (μ n).real A := by simp [S,Measure.real]
    rw [hS]
    refine (mul_le_mul_of_nonneg_right hA hH).trans ?_
    have hd' := zero_lt_one.trans_le hd
    have hl' := zero_lt_one.trans_le hl
    unfold H
    rw [scale_identity n hl']
    field_simp
    exact hd
  filter_upwards [hfit,hgood,h.dens.reg n] with X hx hy hz
  by_cases hX : X ∈ S
  · rw [indicator_of_mem hX]
    have hle := crude_loss h.dens.cont hn' (hl.trans ((one_le_div
      (zero_lt_one.trans_le hl)).mp hu)) hz.mem hx.valid
    refine (mul_le_mul_of_nonneg_left hle (sq_nonneg (δ n))).trans ?_
    change H ≤ W + (R X + H)
    linarith [hR X]
  rw [indicator_of_notMem hX,add_zero]
  exact hy fun h' => hX (subset_toMeasurable (μ n) A h')

theorem power_mean_abs {p : ℕ → ℝ} {t : ℝ} (h : Model f g α M) (hg : 0 < γ) (hw : Dense w)
    (hb : Envelope f w E) (he : PriceRows f α w p E) (hmix : LightMix w ε)
    (hprob : ConvergesProb μ (fun n X => (δ n)^2*powerLoss γ (ε n) f X (E n X)) t)
    (hmeas : MeasurablePower f γ ε E) :
    (∀ᶠ n in atTop, Integrable (fun X => powerLoss γ (ε n) f X (E n X)) (μ n)) ∧
    Tendsto (fun n => ∫ X, |(δ n)^2*powerLoss γ (ε n) f X (E n X)-t| ∂μ n)
      atTop (𝓝 0) := by
  have := h.dens.prob
  obtain ⟨k,hk'⟩ := exists_nat_gt γ
  obtain ⟨W,C,hW,hC,hbnd⟩ := integrable_envelope h hw hb he
  obtain ⟨c,B,_,hB,hrel⟩ := hw.relative_poly k h.dens h.means h.a_pos h.A_pos
  obtain ⟨m,U,hm,h1,hm',hu,hf⟩ := power_range h.dens.cont h.regular.pos h.a_pos h.A
  obtain ⟨K,hK,hk⟩ := curvature_cap hm (h1.1.trans h1.2) γ
  apply mean_abs_poly k h.dens hw hmeas hprob
    (show 0 < 2/(γ*(1+γ))*(1+γ) by positivity) (show 0 < K*W+1 by positivity) hB
    (show 0 < K*C by positivity)
  · filter_upwards [hw.scales.mass_top.eventually (eventually_ge_atTop 1),
      hw.gap_top.eventually (eventually_ge_atTop 1),he,hmix.valid,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop U)]
      with n hn hl hfit hε hn'
    have hw' := hl.trans ((one_le_div (zero_lt_one.trans_le hl)).mp hn)
    filter_upwards [hfit] with X hx
    exact power_loss_crude h.dens.cont hg h.regular.pos (fun t ht => (hf t ht).2.trans hn')
      (h1.2.trans hn') hw' hε hx.valid hk'.le
  have hr : Tendsto (fun n => c*relativeRate w n) atTop (𝓝 0) := by
    simpa using hw.relative_zero.const_mul c
  have hs := hmix.small.const_mul (2*K*U*U)
  rw [mul_zero] at hs
  filter_upwards [hbnd,hrel,he,hmix.valid,hr.eventually (ge_mem_nhds
    (by norm_num : (0:ℝ)<1/2)),hs.eventually (ge_mem_nhds zero_lt_one)]
    with n hbd hrel hfit hε hr' hs'
  obtain ⟨R,hR,hi,hmean,hgood⟩ := hbd
  refine ⟨fun X => K*R X,{X | ¬ Relative f X (w n) (c*relativeRate w n)},
    fun X => mul_nonneg hK.le (hR X),hi.const_mul _,?_,hrel,?_⟩
  · rw [integral_const_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hmean hK.le
  filter_upwards [hgood,hfit] with X hx hD hz
  obtain ⟨hdev,hraw⟩ := power_loss_good h.dens.cont h.means h.a_pos hg.le hm h1 hm' hu hf
    hK hk hr' (not_not.mp hz) hD.valid hε
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hdev).2 (sq_nonneg (δ n)),
    mul_le_mul_of_nonneg_left hraw (sq_nonneg (δ n)),hs',mul_le_mul_of_nonneg_left hx hK.le]

private theorem smooth_rate (hw : Dense w) :
    Tendsto (fun n => (δ n)^2*(6/n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => 6/(δ n*Λ n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hw.scales.count_top.atTop_mul_atTop₀ hw.gap_top)
  apply ht.congr'
  filter_upwards [hw.gap_top.eventually (eventually_gt_atTop 0),
    hw.scales.count_top.eventually (eventually_gt_atTop 0)] with n hl hd
  rw [scale_identity n hl]
  field_simp

theorem smooth_mean_abs {p : ℕ → ℝ} {t : ℝ} (h : Model f g γ M) (hw : Dense w) (hb : Envelope f w E)
    (he : PriceRows f γ w p E)
    (hprob : ConvergesProb μ (fun n X => (δ n)^2*smoothDev f X (E n X)) t)
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => smoothDev f X (E n X)) (μ n)) :
    (∀ᶠ n in atTop, Integrable (fun X => smoothDev f X (E n X)) (μ n)) ∧
    Tendsto (fun n => ∫ X, |(δ n)^2*smoothDev f X (E n X) - t| ∂μ n)
      atTop (𝓝 0) := by
  have := h.dens.prob
  obtain ⟨W,B,C,hW,hB,hC,hbnd⟩ := hb
  obtain ⟨c,F,_,hF,hrel⟩ := hw.relative h.dens h.means h.a_pos h.A_pos
  let J := 2*(∫ x in (0:ℝ)..1, f x^2)+2
  have hJ : 0 < J := by
    have h0 : 0 ≤ ∫ x in (0:ℝ)..1, f x^2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _)
    unfold J
    positivity
  have ha := h.a_pos
  apply mean_abs_of_envelope h.dens hw hm hprob hJ
    (show 0 < 4/h.a*W+1 by positivity) (show 0 < B+F by positivity)
    (show 0 < 4/h.a*C by positivity)
  · filter_upwards [hw.scales.mass_top.eventually (eventually_ge_atTop 1),
      hw.gap_top.eventually (eventually_ge_atTop 1),he,eventually_ge_atTop 2] with n hn hl hfit hn'
    have hu := hl.trans ((one_le_div (zero_lt_one.trans_le hl)).mp hn)
    filter_upwards [hfit] with X hx
    exact smooth_crude h.dens h.regular.pos hn' hu hx.valid
  have hr : Tendsto (fun n => c*relativeRate w n) atTop (𝓝 0) := by
    simpa using hw.relative_zero.const_mul c
  filter_upwards [hbnd,hrel,he,eventually_ge_atTop 2,
    hr.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    (smooth_rate hw).eventually (ge_mem_nhds zero_lt_one)] with n hbd hrel hfit hn hr' hs
  obtain ⟨R,A,hR,hi,hmean,hA,hgood⟩ := hbd
  let S := {X : Fin n → ℝ | ¬ Relative f X (w n) (c*relativeRate w n)}
  refine ⟨fun X => 4/h.a*R X,A ∪ S,fun X => mul_nonneg (by positivity) (hR X),
    hi.const_mul _,?_,?_,?_⟩
  · rw [integral_const_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hmean (by positivity)
  · rw [add_div]
    exact (measureReal_union_le _ _).trans (add_le_add hA hrel)
  filter_upwards [hgood,hfit] with X hx hD hz
  simp only [S,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at hz
  obtain ⟨h1,h2⟩ := smooth_good h.dens h.means ha h.regular.pos hn hr' hz.2 hD.valid
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 le_rfl)) (sq_nonneg (δ n))
  linarith only [h3,hs,mul_le_mul_of_nonneg_left (hx hz.1) (show 0 ≤ 4/h.a by positivity)]


end OracleCount.PriceSides
