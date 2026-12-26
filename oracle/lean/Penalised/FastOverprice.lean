module
public import Penalised.FastEvents
import Mathlib.Tactic

/-! Vanishing weighted count when the relative price diverges. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology

variable {f g : ℝ → ℝ} {α M : ℝ} {w p : ℕ → ℝ} {E : Fit}
local notation "Λ" => Fast.gap w
local notation "δ" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)
variable {l : Filter (Σ n : ℕ, Fin n → ℝ)}

private theorem reprice {n : ℕ} {X : Fin n → ℝ} {D P : Bins}
    {a d L t : ℝ} (hd : 0 < d) (hl : 0 < L)
    (hD : NearMax a 1 (criterion α (t*L) X) D) (hP : Valid a P) :
    (t-2)*(penalty α X D/d - penalty α X P/d) ≤
      (baseline α f X - criterion α (2*L) X P)/(d*L) -
      (baseline α f X - criterion α (2*L) X D)/(d*L) + 1/(d*L) := by
  have hh := hD.bound P hP
  rw [← sub_div, ← sub_div, ← add_div, le_div_iff₀ (mul_pos hd hl)]
  unfold criterion at hh ⊢
  field_simp
  linarith only [hh]

set_option maxHeartbeats 800000 in
private theorem Model.price_bound (h : Model f g α M) {n : ℕ} {X : Fin n → ℝ}
    {D P : Bins} {a d L t r s : ℝ} (hd : 0 < d) (hl : 0 < L)
    (ht : 1/(d*L) ≤ 1) (hr : r ≤ 1/2) (hs : s ≤ 1/2)
    (hsc : Expansion f X α a d L 2 r) (hco : Controls (densLaw f) X a L d h.V h.J s)
    (hD : NearMax a 1 (criterion α (t*L) X) D) (hP : Valid a P) :
    (t-2)*(penalty α X D/d - penalty α X P/d) ≤ 3*sizeTerm α f d P + 2 := by
  obtain ⟨_,_,_,hgeom⟩ := h.geometry
  have hnn (F) (hv : Valid a F) : 0 ≤ Bias.scaledBias f α d F :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun e he =>
      nonneg_gap hgeom h.dens.cont h.power e (hv.1.proper _ he))
  obtain ⟨hQ,_,_,_⟩ := measures h.dens.cont h.v_pos h.weights hd hD.valid.1 X hl
  obtain ⟨hQ',_,_,hn'⟩ := measures h.dens.cont h.v_pos h.weights hd hP.1 X hl
  have hB := hnn D hD.valid
  have hB' := hnn P hP
  obtain ⟨hz',had⟩ := power_weights h.dens.cont hD.valid.1 h.J_nn
    (fun x hx => ⟨h.v_pos.le.trans (h.weights _ hx).1,(h.weights _ hx).2⟩) h.lip
  have hn : fluctuation α f X d L D ≤
      Price.noiseCap 1 (Bias.priceCount f α L d D) (shortCount f α L d D) + 1/2*(1+tally α f d D) :=
    (hco D hD.valid _ hz' had 1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 1+tally α f d D)))
  simp only [Price.noiseCap,lt_self_iff_false,↓reduceIte] at hn
  have hn₁ := hn.trans (add_le_add (min_le_right _ _) le_rfl)
  rw [← tally_eq] at hn₁
  have hex (F) (hv : Valid a F) := abs_le.mp ((hsc F hv 2 ⟨by norm_num,le_rfl⟩).trans
    (mul_le_mul_of_nonneg_right hr (show 0 ≤ sizeTerm α f d F from
      add_nonneg (add_nonneg zero_le_one (hnn F hv))
        (measures h.dens.cont h.v_pos h.weights hd hv.1 X hl).1)))
  apply (reprice (f := f) hd hl hD hP).trans
  have h₁ := (hex D hD.valid).1
  have h₂ := (hex P hP).2
  unfold proxy at h₁ h₂
  unfold sizeTerm at h₁ h₂ ⊢
  linarith only [h₁,h₂,hn₁,hn',ht,hB,hQ,hB',hQ']

set_option maxHeartbeats 1400000 in
/-- For diverging prices, even a fixed sparse competitor forces the fitted count
to vanish on the original count scale. -/
theorem Model.overprice (h : Model f g α M) (hw : Dense w)
    (hl : letI := h.dens.prob; l ≤ probFilter μ)
    (hp : Tendsto (fun z => p z.1) l atTop)
    (he : ∀ᶠ z in l, NearMax (w z.1) 1 (criterion α (p z.1*Λ z.1) z.2) (E z.1 z.2)) :
    Tendsto (fun z => tally α f (δ z.1) (E z.1 z.2)) l (𝓝 0) := by
  have := h.dens.prob
  have ht := (probFilter_fst μ).mono_left hl
  have hd := ht.eventually (hw.scales.count_top.eventually (eventually_gt_atTop 0))
  have hL := ht.eventually (hw.gap_top.eventually (eventually_gt_atTop 0))
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro x hx
    filter_upwards [hd,hL,he] with z hd hL hD
    exact hx.trans_le (measures h.dens.cont h.v_pos h.weights hd hD.valid.1 z.2 hL).1
  intro ε hε
  have hm := h.positive
  let c := ε/32/M
  have hc : 0 < c := by unfold c; positivity
  have heq : c*M = ε/32 := div_mul_cancel₀ _ hm.ne'
  obtain ⟨b,B,P,k,hP⟩ := h.layout
  obtain ⟨η,hη,hu⟩ := Bias.matching hw h.regular h.power h.V_nn hP hc le_rfl h.mass hm.le
  obtain ⟨S,T,_,_,hsc,hco⟩ := h.events hw (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨C,F,_,_,hrel⟩ := hw.penalty_bound h.dens h.means h.a_pos h.A_pos
  have hok : ∀ᶠ z in probFilter μ, PenaltyOK f z.2 (w z.1) h.A (relativeRate w z.1) C :=
    squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hrel
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))))
  have small {u : ℕ → ℝ} (h : Tendsto u atTop (𝓝 0)) (v : ℝ) :
      ∀ᶠ n in atTop, v*u n ≤ 1/2 :=
    (h.const_mul v).eventually (ge_mem_nhds (by simp : v*0 < 1/2))
  let G := 3*(1+(M/(12*c^2)+1)+ε/16)+2
  have hG : 0 < G := by unfold G; positivity
  filter_upwards [hd,hL,he,hsc.filter_mono hl,hco.filter_mono hl,hok.filter_mono hl,
    ht.eventually hu,ht.eventually ((hη.trans_tendsto hw.draft_zero).eventually
      (ge_mem_nhds (show 0 < min 1 (ε/32) by positivity))),
    ht.eventually (small hw.draft_zero S),ht.eventually (small hw.rate_zero T),
    ht.eventually (small hw.relative_zero (C α)),ht.eventually hw.rate_bounds,
    ht.eventually (hw.draft_zero.eventually (ge_mem_nhds one_pos)),
    ht.eventually (((tendsto_const_nhds (x := h.A^α)).div_atTop hw.scales.count_top).eventually
      (ge_mem_nhds (show 0 < ε/32 by positivity))),
    hp.eventually (eventually_gt_atTop (2+G/(ε/4)))]
      with z hd hL hD hsc hco hok hu hη hr hs hC hb he hA hp
  obtain ⟨R,hR,hshort,hq,hrb⟩ := hu c ⟨le_rfl,le_rfl⟩
  have hsum : tally α f (δ z.1) R = Bias.priceCount f α (Λ z.1) (δ z.1) R := by
    rw [tally_eq f α (Λ z.1),shortCount,hshort]
    simp [total]
  rw [← hsum,heq] at hq
  have hq' : tally α f (δ z.1) R ≤ ε/16 := by
    linarith only [(abs_le.mp hq).2,(le_min_iff.mp hη).2]
  have hbound := h.price_bound hd hL (hb.2.trans he) hr hs hsc hco hD hR
  have hcap : 3*sizeTerm α f (δ z.1) R + 2 ≤ G := by
    unfold G sizeTerm
    linarith only [hq',(abs_le.mp hrb).2,(le_min_iff.mp hη).1]
  have herr (D) (hv : Valid (w z.1) D) :
      |penalty α z.2 D / δ z.1 - tally α f (δ z.1) D| ≤
        1/2*tally α f (δ z.1) D + ε/32 := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hC
      (measures h.dens.cont h.v_pos h.weights hd hv.1 z.2 hL).1) hA)
    unfold tally
    rw [← sub_div,abs_div,abs_of_pos hd,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (hok α h.power D hv) hd.le
  by_contra! hbad
  have hdiff : ε/4 ≤ penalty α z.2 (E z.1 z.2)/δ z.1 - penalty α z.2 R/δ z.1 := by
    linarith only [hε,hbad,hq',(abs_le.mp (herr _ hD.valid)).1,(abs_le.mp (herr _ hR)).2]
  have hgt : G/(ε/4) < p z.1 - 2 := by linarith only [hp]
  exact (not_le.mpr ((div_lt_iff₀ (by positivity : 0 < ε/4)).mp hgt))
    ((mul_le_mul_of_nonneg_left hdiff (le_trans (by positivity) hgt.le)).trans
      (hbound.trans hcap))

end OracleCount.Penalised.Extreme.Fast
