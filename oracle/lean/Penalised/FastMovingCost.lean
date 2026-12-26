module
public import Penalised.FastMovingBase
import Mathlib.Tactic

/-! Recover saturation at a fixed interior price by interpolating the
endpoint noise constraints. Only the comparison errors need to be o(b). -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology

private theorem interpolate_charge {B Q U N t b r A δ : ℝ}
    (hb : 0 < b) (hb' : b < 1/4) (hd : 0 < δ)
    (hu : U < t+δ/2) (hl : A ≤ B+U+r)
    (hx : N ≤ Q-U+r) (hy : N ≤ Q/2+r)
    (hp : B-N+(1-b)*Q ≤ A-2*b*t+δ*b+r)
    (hr : 0 ≤ r) (hs : 4*r ≤ δ*b) :
    |3/4*Q-N-(2*(3/4)-1)*U| < δ := by
  rw [abs_lt]
  constructor
  · linarith only [hx,hy,hs,mul_lt_mul_of_pos_left hb' hd,hd]
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*b by positivity)
    linarith only [hp,hl,hs,mul_lt_mul_of_pos_left hu hb,
      mul_nonneg (show 0 ≤ 1-4*b by linarith) (sub_nonneg.mpr hx),mul_nonneg hb.le hr,
      mul_pos hd hb,hr]

variable {f g : ℝ → ℝ} {α γ M : ℝ} {w b : ℕ → ℝ} {E : Fit}
  {l : Filter (Σ n : ℕ, Fin n → ℝ)}
local notation "Λ" => Fast.gap w
local notation "scale" => countScale (Fast.gap w)
local notation "err" => Bias.draftRate w
local notation "μ" => iidLaw (densLaw f)

theorem Model.moving_components (h : Model f g α M) (hw : Dense w) (hg : 0 ≤ γ)
    (hl : letI := h.dens.prob; l ≤ probFilter μ)
    (hb : Margin w b) (he : PriceRows f α w (fun n => 1-b n) E)
    (hm : MovingMatch f α w b M l) :
    Tendsto (fun z => Bias.scaledBias f γ (scale z.1) (E z.1 z.2)) l (𝓝 (allocation f g γ/2)) ∧
    Tendsto (fun z => fluctuation γ f z.2 (scale z.1) (Λ z.1) (E z.1 z.2)) l
      (𝓝 (allocation f g γ)) := by
  have := h.dens.prob
  have ht := (probFilter_fst μ).mono_left hl
  have hn := (probFilter_ae μ he).filter_mono hl
  have hp : Tendsto (fun z => 1-b z.1) l (𝓝 1) := by
    simpa using (hb.zero.comp ht).const_sub 1
  obtain ⟨S,T,hS,hT,hsc,hco⟩ := h.events hw (show (0:ℝ) ≤ 2 by norm_num)
  obtain ⟨⟨K,hK,hcap⟩,hcost⟩ := h.above (p := fun n => 1-b n) (E := E) hw ht hp hS hT
    (hsc.filter_mono hl) (hco.filter_mono hl) hn
  have hlong {a : ℝ} (ha : 0 ≤ a) :=
    h.long_transfer_scaled ha (hw.scales.count_top.comp ht) (hn.mono fun _ hz => hz.valid.1)
      (hw.gap_top.comp ht) hcap 1 one_pos (by simpa using hcost)
  obtain ⟨hB,hU⟩ := hlong h.power
  have heq : allocation f g α = target M := by unfold allocation; rw [← h.mass,target_eq h.positive]
  simp only [heq,one_pow,one_mul,div_one,Function.comp_def] at hB hU
  obtain ⟨W,hW,hmatch⟩ := hm
  let F := |target M| + 2 + K*h.V + K*h.v
  have hv := h.v_pos
  have hV := h.V_nn
  have hF : 0 < F := by unfold F; positivity
  let C := 1+T*(1+K*h.V)+S*(F+W)
  have hC : 1 ≤ C := by
    unfold C
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hcharge : Tendsto (fun z => charge (densLaw f) z.2 (E z.1 z.2) (scale z.1) (Λ z.1)
      (3/4) (powerWeight f α)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hn,hcap,hsc.filter_mono hl,hco.filter_mono hl,hmatch δ hδ,
      ht.eventually hb.pos,ht.eventually (hb.zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))),
      ht.eventually (hb.small (4*C) hδ),ht.eventually (h.lower hw hF),ht.eventually hw.rate_bounds,
      ht.eventually (hw.gap_top.eventually (eventually_gt_atTop 0)),
      ht.eventually (hw.scales.count_top.eventually (eventually_gt_atTop 0)),
      hB.eventually (gt_mem_nhds (show target M/2 < |target M|+1 by
        linarith [le_abs_self (target M),abs_nonneg (target M)])),
      hU.eventually (gt_mem_nhds (show target M < target M+δ/2 by linarith))]
      with z hD hk hs hc hm hpos hsmall herr hlo hr hL hd hB' hU'
    obtain ⟨P,hP,hsize,hcmp⟩ := hm
    have he' := draft_nn w z.1
    obtain ⟨hQ,_,_,_⟩ := measures h.dens.cont hv h.weights hd hD.valid.1 z.2 hL
    obtain ⟨hz,hj⟩ := power_weights h.dens.cont hD.valid.1 h.J_nn
      (fun x hx => ⟨hv.le.trans (h.weights _ hx).1,(h.weights _ hx).2⟩) h.lip
    have hq : tally α f (scale z.1) (E z.1 z.2) ≤ K*h.V := by
      have hsum : total (E z.1 z.2) (powerWeight f α) ≤ (E z.1 z.2).card * h.V := by
        simpa [total] using Finset.sum_le_sum (fun e he => (hz e he).2)
      exact (div_le_div_of_nonneg_right hsum hd.le).trans (by
        rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hk hV)
    have hf : sizeTerm α f (scale z.1) (E z.1 z.2) ≤ F := by
      unfold sizeTerm F
      linarith only [hB',hq,mul_pos hK hv]
    obtain ⟨hposU,hlo'⟩ := hlo _ hD.valid.1
      (by unfold cap F; linarith only [mul_le_mul_of_nonneg_right hk hv.le,
        abs_nonneg (target M),mul_nonneg hK.le hV,mul_pos hK hv])
      (by unfold cap F; linarith only [hB',abs_nonneg (target M),mul_nonneg hK.le hV,mul_pos hK hv])
    have hm' := h.positive
    have hgap := Price.long_gap (by positivity : 0 < M^3/12) one_pos hposU
    have haux := (show 0 ≤ 1*(Bias.priceCount f α (Λ z.1) (scale z.1) (E z.1 z.2) -
      target M)^2/Bias.priceCount f α (Λ z.1) (scale z.1) (E z.1 z.2) by positivity).trans hgap
    rw [div_mul_eq_div_div] at hlo'
    have hnoise : fluctuation α f z.2 (scale z.1) (Λ z.1) (E z.1 z.2) ≤
        Price.noiseCap 1 (Bias.priceCount f α (Λ z.1) (scale z.1) (E z.1 z.2))
          (shortCount f α (Λ z.1) (scale z.1) (E z.1 z.2)) +
          T*rate w z.1*(1+tally α f (scale z.1) (E z.1 z.2)) := hc _ hD.valid _ hz hj 1
    simp only [Price.noiseCap,lt_self_iff_false,↓reduceIte] at hnoise
    have hx := hnoise.trans (add_le_add (min_le_left _ _) le_rfl)
    have hy := hnoise.trans (add_le_add (min_le_right _ _) le_rfl)
    rw [← tally_eq] at hy
    have hsum := tally_eq f α (Λ z.1) (scale z.1) (E z.1 z.2)
    have hbound : T*rate w z.1*(1+tally α f (scale z.1) (E z.1 z.2)) ≤ C*err z.1 := by
      calc
        _ ≤ T*err z.1*(1+K*h.V) := by gcongr; exact hr.1
        _ ≤ _ := by unfold C; linarith only [he',mul_nonneg (show 0 ≤ S*(F+W) by positivity) he']
    have hcomp := hs.compare hd hL (ρ := 1-b z.1) ⟨by linarith,by linarith⟩ hD hP
    rw [Real.dist_eq,sub_zero]
    change |3/4*tally α f (scale z.1) (E z.1 z.2) - fluctuation α f z.2 (scale z.1)
      (Λ z.1) (E z.1 z.2) - (2*(3/4)-1)*Bias.priceCount f α (Λ z.1) (scale z.1)
      (E z.1 z.2)| < δ
    refine interpolate_charge (A := 3*target M/2) (r := C*err z.1)
      (B := Bias.scaledBias f α (scale z.1) (E z.1 z.2)) hpos hsmall hδ hU' ?_ ?_ ?_ ?_
      (mul_nonneg (zero_le_one.trans hC) he') (by linarith only [herr])
    · unfold target
      linarith only [hlo',haux,mul_le_mul_of_nonneg_right hC he']
    · linarith only [hx,hsum,hbound]
    · linarith only [hy,hbound]
    · unfold proxy at hcomp hcmp
      unfold C
      linarith only [hcomp,hcmp,hr.2,mul_le_mul_of_nonneg_left (add_le_add hf hsize)
        (show 0 ≤ S*err z.1 by positivity),mul_nonneg (show 0 ≤ T*(1+K*h.V) by positivity) he']
  have hdiff := h.noise_transfer hw γ hl (by norm_num : (1:ℝ)/2 < 3/4) (by norm_num)
    (hn.mono fun _ hz => hz.valid) hcap hcharge
  obtain ⟨h1,h2⟩ := hlong hg
  exact ⟨by simpa using h1,by simpa [Function.comp_def] using hdiff.add h2⟩

end OracleCount.Penalised.Extreme.Fast
