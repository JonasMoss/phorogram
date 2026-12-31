module
public import Penalised.FastExample
import Mathlib.Tactic

/-! **Prices above L.** At a price qL with q > 1 a short bin costs more than it can gain, so the short bins and
all noise are of smaller order, and the loss is the bias. This file has the limits in probability. -/
noncomputable section
@[expose] public section
namespace OracleCount.PriceSides
open Real MeasureTheory Set Filter Topology Penalised Penalised.Extreme Penalised.Extreme.Fast

variable {f g : ℝ → ℝ} {α γ M q s : ℝ} {w p ε : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap w
local notation "δ" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

theorem rows (he : PriceRows f α w p E) : FittedRows f α w (fun n => p n-1) E := by
  unfold FittedRows PriceRows at *
  simpa using he

/-- The weighted noise at the fitting power vanishes. -/
theorem noise_zero (h : Model f g α M) (hw : Dense w) (hq : 1 < q) (hp : Tendsto p atTop (𝓝 q))
    (he : PriceRows f α w p E) :
    letI := h.dens.prob
    Tendsto (fun z => fluctuation α f z.2 (δ z.1) (Λ z.1) (E z.1 z.2)) (probFilter μ) (𝓝 0) := by
  have := h.dens.prob
  have ht := probFilter_fst μ
  obtain ⟨S,T,hS,hT,hsc,hco⟩ := h.events hw (show 0 ≤ q+1 by linarith)
  have hn := probFilter_ae μ he
  obtain ⟨⟨C,hC,hcard⟩,hcost⟩ := h.above_fixed hw ht hq.le (lt_add_one q) (hp.comp ht) hS hT hsc hco hn
  set A := Price.benchmark (M^3/12) q
  let e : ℕ → ℝ := fun n => S*Bias.draftRate w n+|p n-q|
  let r : ℕ → ℝ := fun n => T*Fast.rate w n
  let u : ℕ → ℝ := fun n => 1/(δ n*Λ n)
  have he0 : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (hw.draft_zero.const_mul S).add (hp.sub_const q).abs
  have hr0 : Tendsto r atTop (𝓝 0) := by simpa [r] using hw.rate_zero.const_mul T
  have hu0 : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hw.scales.count_top.atTop_mul_atTop₀ hw.gap_top)
  let K := C*h.V
  have hK : 0 ≤ K := mul_nonneg hC.le h.V_nn
  -- the bound on the noise
  let B : (Σ n : ℕ, Fin n → ℝ) → ℝ := fun z => Bias.scaledBias f α (δ z.1) (E z.1 z.2) +
    q*Bias.priceCount f α (Λ z.1) (δ z.1) (E z.1 z.2)
  let G : (Σ n : ℕ, Fin n → ℝ) → ℝ := fun z =>
    (A-B z+(1+q)*Bias.draftRate w z.1+e z.1*(2*|A|+K+q+5)+u z.1+r z.1*(1+K))/(q-1)+r z.1*(1+K)
  have hG : Tendsto G (probFilter μ) (𝓝 0) := by
    have := ((((((hcost.const_sub A).add ((hw.draft_zero.comp ht).const_mul (1+q))).add
      ((he0.comp ht).mul_const (2*|A|+K+q+5))).add (hu0.comp ht)).add
      ((hr0.comp ht).mul_const (1+K))).div_const (q-1)).add ((hr0.comp ht).mul_const (1+K))
    simpa [G,B] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG ?_ ?_
  · filter_upwards [hn,ht.eventually (hw.gap_top.eventually (eventually_gt_atTop 0)),
      ht.eventually (hw.scales.count_top.eventually (eventually_gt_atTop 0))] with z hD hL hd
    exact (measures h.dens.cont h.v_pos h.weights hd hD.valid.1 z.2 hL).2.2.2
  filter_upwards [hsc,hco,hn,hcard,ht.eventually (h.fixed_competitor hw hq.le),
    ht.eventually (hw.gap_top.eventually (eventually_gt_atTop 0)),
    ht.eventually (hw.scales.count_top.eventually (eventually_gt_atTop 0)),
    (hp.comp ht).eventually (Icc_mem_nhds (show 0 < q by linarith) (lt_add_one q)),
    ht.eventually (hw.draft_zero.eventually (ge_mem_nhds zero_lt_one)),
    hcost.eventually (ge_mem_nhds (lt_add_one A)),
    ht.eventually (hw.gap_top.eventually (eventually_ge_atTop 1))]
    with z hs hc hD hm hP hL hd hprice herr hBz hrate
  obtain ⟨P,hP,hPc⟩ := hP
  obtain ⟨hQ,_,hY,hN⟩ := measures h.dens.cont h.v_pos h.weights hd hD.valid.1 z.2 hL
  obtain ⟨hQ',_,_,hN'⟩ := measures h.dens.cont h.v_pos h.weights hd hP.1 z.2 hL
  obtain ⟨_,_,_,geom⟩ := h.geometry
  have nn (D : Bins) (hD : FreePartition D) : 0 ≤ Bias.scaledBias f α (δ z.1) D :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun e he => nonneg_gap geom h.dens.cont h.power e (hD.proper _ he))
  have hb := nn _ hD.valid.1
  have hb' := nn _ hP.1
  obtain ⟨hz,had⟩ := power_weights h.dens.cont hD.valid.1 h.J_nn
    (fun x hx => ⟨h.v_pos.le.trans (h.weights _ hx).1,(h.weights _ hx).2⟩) h.lip
  have h1 := move_price (q := q) (e := e z.1) hd hL hprice le_rfl hs hD hP hb hQ hb' hQ'
  have h2 : fluctuation α f z.2 (δ z.1) (Λ z.1) (E z.1 z.2) ≤
      shortCount f α (Λ z.1) (δ z.1) (E z.1 z.2)+r z.1*(1+tally α f (δ z.1) (E z.1 z.2)) := by
    refine (hc _ hD.valid _ hz had 1).trans (add_le_add ?_ le_rfl)
    simp only [Price.noiseCap,lt_self_iff_false,↓reduceIte]
    exact min_le_left _ _
  have hQK : tally α f (δ z.1) (E z.1 z.2) ≤ K := by
    have hsum : total (E z.1 z.2) (powerWeight f α) ≤ (E z.1 z.2).card*h.V := by
      simpa [total] using Finset.sum_le_sum (fun e he => (hz e he).2)
    refine (div_le_div_of_nonneg_right hsum hd.le).trans ?_
    rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hm h.V_nn
  have he' : 0 ≤ e z.1 := add_nonneg (mul_nonneg hS (draft_nn w z.1)) (abs_nonneg _)
  have hr' : 0 ≤ r z.1 := mul_nonneg hT
    (add_nonneg (div_nonneg (Real.log_nonneg hrate) (zero_le_one.trans hrate)) (sqrt_nonneg _))
  have he1 : e z.1 = S*Bias.draftRate w z.1+|p z.1-q| := rfl
  have hd1 := draft_nn w z.1
  have eT := tally_eq f α (Λ z.1) (δ z.1) (E z.1 z.2)
  have hBP : Bias.scaledBias f α (δ z.1) P+tally α f (δ z.1) P ≤ |A|+1+q := by
    have a1 : tally α f (δ z.1) P ≤ q*tally α f (δ z.1) P := le_mul_of_one_le_left hQ' hq.le
    have a2 : (1+q)*Bias.draftRate w z.1 ≤ (1+q)*1 := by gcongr
    linarith [le_abs_self A]
  have hU : 0 ≤ Bias.priceCount f α (Λ z.1) (δ z.1) (E z.1 z.2) := by
    refine div_nonneg (Finset.sum_nonneg fun e he => (hz e (Finset.mem_filter.mp he).1).1) hd.le
  have hBE : Bias.scaledBias f α (δ z.1) (E z.1 z.2) ≤ |A|+1 := by
    have : 0 ≤ q*Bias.priceCount f α (Λ z.1) (δ z.1) (E z.1 z.2) := by positivity
    have : B z ≤ A+1 := hBz
    simp only [B] at this
    linarith [le_abs_self A]
  have h3 : e z.1*(sizeTerm α f (δ z.1) (E z.1 z.2)+sizeTerm α f (δ z.1) P) ≤ e z.1*(2*|A|+K+q+5) := by
    refine mul_le_mul_of_nonneg_left ?_ he'
    unfold sizeTerm; linarith
  have h4 : r z.1*(1+tally α f (δ z.1) (E z.1 z.2)) ≤ r z.1*(1+K) := by gcongr
  unfold proxy at h1
  set Y := shortCount f α (Λ z.1) (δ z.1) (E z.1 z.2)
  have h5 : (q-1)*Y ≤ A-B z+(1+q)*Bias.draftRate w z.1+e z.1*(2*|A|+K+q+5)+u z.1+r z.1*(1+K) := by
    simp only [B,u]
    rw [eT] at h1 h2 h4
    linarith
  have h6 : Y ≤ (A-B z+(1+q)*Bias.draftRate w z.1+e z.1*(2*|A|+K+q+5)+u z.1+r z.1*(1+K))/(q-1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  simp only [G]; linarith

/-- The same at every evaluation power. -/
theorem noise_zero' (h : Model f g α M) (hw : Dense w) (γ : ℝ) (hq : 1 < q) (hp : Tendsto p atTop (𝓝 q))
    (he : PriceRows f α w p E) : letI := h.dens.prob
    ConvergesProb μ (fun n X => fluctuation γ f X (δ n) (Λ n) (E n X)) 0 := by
  have := h.dens.prob
  rw [convergesProb_iff]
  have ht := probFilter_fst μ
  obtain ⟨K,hK,hk⟩ := h.domination γ
  have hup := (noise_zero h hw hq hp he).const_mul K
  rw [mul_zero] at hup
  have hs : ∀ᶠ z in probFilter μ, 0 ≤ fluctuation γ f z.2 (δ z.1) (Λ z.1) (E z.1 z.2) ∧
      fluctuation γ f z.2 (δ z.1) (Λ z.1) (E z.1 z.2) ≤ K*fluctuation α f z.2 (δ z.1) (Λ z.1) (E z.1 z.2) := by
    filter_upwards [probFilter_ae μ he,ht.eventually (hw.gap_top.eventually (eventually_gt_atTop 0)),
      ht.eventually (hw.scales.count_top.eventually (eventually_gt_atTop 0))] with z hz hL hd
    have pt : ∀ e ∈ E z.1 z.2, 0 ≤ powerWeight f γ e ∧ powerWeight f γ e ≤ K*powerWeight f α e := fun e he' => by
      have ho := hz.valid.1.proper e he'
      obtain ⟨x,hx,hx'⟩ := Bias.avg_attained h.dens.cont ho
      have hm := Icc_subset_Icc ho.1 ho.2.2 (Ioo_subset_Icc_self hx)
      have hf := h.regular.pos x hm
      change 0 ≤ Bias.avg f e^γ ∧ Bias.avg f e^γ ≤ K*Bias.avg f e^α
      rw [← hx']
      exact ⟨by positivity,((div_lt_iff₀ (rpow_pos_of_pos hf α)).mp (hk x hm)).le⟩
    unfold fluctuation noise
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun e he' => mul_nonneg (pt e he').1 (sq_nonneg _)) (mul_pos hd hL).le
    rw [← mul_div_assoc,Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun e he' => ?_) (mul_pos hd hL).le
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pt e he').2 (sq_nonneg _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)

/-- A little mixing does not change a limit in probability of the loss. -/
theorem mix_prob (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ) (he : PriceRows f α w p E)
    (hmix : LightMix w ε) {T : ℝ} (hraw : ConvergesProb μ (fun n X => (δ n)^2*realized γ f X (E n X)) T) :
    ConvergesProb μ (fun n X => (δ n)^2*powerLoss γ (ε n) f X (E n X)) T := by
  have := h.dens.prob
  obtain ⟨m,U,hm,h1,hm',hu,hf⟩ := power_range h.dens.cont h.regular.pos h.a_pos h.A
  obtain ⟨K,hK,hk⟩ := curvature_cap hm (h1.1.trans h1.2) γ
  obtain ⟨C,B,_,_,hrel⟩ := hw.relative h.dens h.means h.a_pos h.A_pos
  have hprob : ∀ᶠ z in probFilter μ, Relative f z.2 (w z.1) (C*relativeRate w z.1) := by
    change Tendsto (fun n => (μ n).real {X | ¬ Relative f X (w n) (C*relativeRate w n)})
      atTop (𝓝 0)
    exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hrel
      (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hr : Tendsto (fun n => C*relativeRate w n) atTop (𝓝 0) := by
    simpa using hw.relative_zero.const_mul C
  have ht := probFilter_fst μ
  rw [convergesProb_iff] at hraw ⊢
  have hsmall := (hmix.small.const_mul (2*K*U*U)).comp ht
  rw [mul_zero] at hsmall
  have hlo := hraw.sub hsmall
  have hhi := hraw.add hsmall
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
    filter_upwards [probFilter_ae μ he,hprob,ht.eventually hmix.valid,
      ht.eventually (hr.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)))] with z hz hx hmz hrz
  all_goals
    obtain ⟨hl,hu'⟩ := abs_le.mp (power_loss_good h.dens.cont h.means h.a_pos hg hm
      h1 hm' hu hf hK hk hrz hx hz.valid hmz).1
    simp only [Function.comp_apply]
    linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (δ z.1)),
      mul_le_mul_of_nonneg_left hu' (sq_nonneg (δ z.1))]

/-- **The total loss at a price s³L with s > 1**, in probability. -/
theorem loss_prob (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ) (hs : 1 < s)
    (hp : Tendsto p atTop (𝓝 (s^3))) (he : PriceRows f α w p E) (hmix : LightMix w ε) :
    ConvergesProb μ (fun n X => (δ n)^2*powerLoss γ (ε n) f X (E n X)) (s^2*(allocation f g γ/2)) := by
  have := h.dens.prob
  have hb := h.bias_fixed hw hg le_rfl hs.le (hp.comp (probFilter_fst μ)) he
  refine mix_prob h hw hg he hmix (h.realized_of_bias hg hw (rows he) ((convergesProb_iff μ _ _).mpr hb)
    (noise_zero' h hw γ (one_lt_pow₀ hs (by decide)) hp he)).2

end OracleCount.PriceSides
