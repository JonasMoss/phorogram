module
public import Penalised.FastTransition
import Mathlib.Tactic

/-! Limits at the price transition without a one-sided margin. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology

variable {f g : ℝ → ℝ} {γ M S T : ℝ} {w p : ℕ → ℝ} {E : Fit}
  {l : Filter (Σ n : ℕ, Fin n → ℝ)}
local notation "Λ" => Fast.gap w
local notation "scale" => countScale (Fast.gap w)
local notation "err" => Bias.draftRate w

private theorem move_price {n : ℕ} {X : Fin n → ℝ} {D P : Bins}
    {d L a r e t q R : ℝ} (hd : 0 < d) (hl : 0 < L)
    (ht : t ∈ Icc (0:ℝ) R) (hr : r + |t-q| ≤ e)
    (hsc : Expansion f X γ a d L R r)
    (hD : NearMax a 1 (criterion γ (t*L) X) D) (hP : Valid a P)
    (hB : 0 ≤ Bias.scaledBias f γ d D) (hQ : 0 ≤ tally γ f d D)
    (hB' : 0 ≤ Bias.scaledBias f γ d P) (hQ' : 0 ≤ tally γ f d P) :
    proxy γ q f X d L D ≤ proxy γ q f X d L P +
      e*(sizeTerm γ f d D + sizeTerm γ f d P) + 1/(d*L) := by
  have hcmp := hsc.compare hd hl ht hD hP
  have h1 := mul_le_mul_of_nonneg_right (neg_le_abs (t-q)) hQ
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self (t-q)) hQ'
  unfold sizeTerm proxy at *
  have h3 := mul_le_mul_of_nonneg_right hr (show 0 ≤ 1+Bias.scaledBias f γ d D+
    tally γ f d D+(1+Bias.scaledBias f γ d P+tally γ f d P) by positivity)
  linarith only [hcmp,h1,h2,h3,mul_nonneg (abs_nonneg (t-q))
    (show 0 ≤ 2+Bias.scaledBias f γ d D+Bias.scaledBias f γ d P by positivity)]

section
variable {n : ℕ} {X : Fin n → ℝ} {D P : Bins}
  {v V J L d a c r s e t q R W : ℝ}
set_option maxHeartbeats 900000 in
private theorem fixed_cost (hf : Continuous f) (hv : 0 < v)
    (hz : ∀ x ∈ Icc (0:ℝ) 1, v ≤ f x^γ ∧ f x^γ ≤ V)
    (hJ : 0 ≤ J) (hj : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → |f l ^ γ - f u ^ γ| ≤ J*(u-l))
    (hd : 0 < d) (hl : 0 < L) (ht : t ∈ Icc (0:ℝ) R) (hq : 1 ≤ q)
    (he : 0 ≤ e) (he' : e ≤ 1/32) (hr : r + |t-q| ≤ e) (hs : s ≤ e) (ht' : 1/(d*L) ≤ e)
    (hm : 0 < M) (hw : 0 ≤ W) (hbench : Price.benchmark (M^3/12) q ≤ W)
    (hsc : Expansion f X γ a d L R r) (hco : Controls (densLaw f) X a L d V J s)
    (hD : NearMax a 1 (criterion γ (t*L) X) D) (hP : Valid a P)
    (hcost : Bias.scaledBias f γ d P+q*tally γ f d P ≤ Price.benchmark (M^3/12) q+3*e)
    (hnn : ∀ F, FreePartition F → 0 ≤ Bias.scaledBias f γ d F)
    (hlower : ∀ F, FreePartition F → (F.card:ℝ)/d*v ≤ cap W →
      Bias.scaledBias f γ d F ≤ cap W →
      0 < Bias.priceCount f γ L d F ∧
      M^3/(12*(Bias.priceCount f γ L d F)^2)-e ≤ Bias.scaledBias f γ d F) :
    D.card/d ≤ cap W/v ∧
    Price.benchmark (M^3/12) q - e ≤ Bias.scaledBias f γ d D + q*Bias.priceCount f γ L d D ∧
    Bias.scaledBias f γ d D + q*Bias.priceCount f γ L d D ≤
      Price.benchmark (M^3/12) q + (multiplier W + 1 + cap W)*e := by
  obtain ⟨hQ,hcard,hy,_⟩ := measures hf hv hz hd hD.valid.1 X hl
  obtain ⟨hQ',_,_,hn'⟩ := measures hf hv hz hd hP.1 X hl
  have hB := hnn D hD.valid.1
  have hB' := hnn P hP.1
  have hcap : Bias.scaledBias f γ d P + tally γ f d P ≤ W+3 := by
    linarith [mul_le_mul_of_nonneg_right hq hQ']
  have hcmp := move_price hd hl ht hr hsc hD hP hB hQ hB' hQ'
  unfold proxy sizeTerm at hcmp
  obtain ⟨hz',had⟩ := power_weights hf hD.valid.1 hJ
    (fun x hx => ⟨hv.le.trans (hz _ hx).1,(hz _ hx).2⟩) hj
  have hn : fluctuation γ f X d L D ≤
      Price.noiseCap 1 (Bias.priceCount f γ L d D) (shortCount f γ L d D) + e*(1+tally γ f d D) :=
    (hco D hD.valid _ hz' had 1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 1+tally γ f d D)))
  simp only [Price.noiseCap,lt_self_iff_false,↓reduceIte] at hn
  have hn₁ := hn.trans (add_le_add (min_le_right _ _) le_rfl)
  have hn₂ := hn.trans (add_le_add (min_le_left _ _) le_rfl)
  rw [← tally_eq] at hn₁
  obtain ⟨hsize,hobj⟩ := absorb hq he he' hw hB hQ hn₁ hbench
    (by linarith only [hcmp,hcost,hn',ht',mul_le_mul_of_nonneg_left hcap he])
  obtain ⟨hpos,hlo⟩ := hlower D hD.valid.1 (by linarith) (by linarith)
  refine ⟨(le_div_iff₀ hv).mpr (by linarith),?_,?_⟩
  · have hq' := zero_lt_one.trans_le hq
    have hgap := Price.long_gap (by positivity : 0 < M^3/12) hq' hpos
    have haux := (show 0 ≤ q*(Bias.priceCount f γ L d D - Price.root (M^3/12) q)^2/Bias.priceCount f γ L d D
      by positivity).trans hgap
    rw [div_mul_eq_div_div] at hlo
    unfold Price.benchmark Price.effective
    rw [ite_eq_right (not_lt.mpr hq)]
    linarith only [hlo,haux]
  · have hsmall := mul_le_mul_of_nonneg_left (show tally γ f d D ≤ cap W by linarith) he
    linarith only [hobj,hn₂,hsmall,congrArg (fun x => q*x) (tally_eq f γ L d D),
      mul_le_mul_of_nonneg_right hq hy]
end

theorem Model.fixed_competitor (h : Model f g γ M) (hw : Dense w) {q : ℝ} (hq : 1 ≤ q) :
    ∀ᶠ n in atTop, ∃ P, Valid (w n) P ∧
      Bias.scaledBias f γ (scale n) P + q * tally γ f (scale n) P ≤
        Price.benchmark (M^3/12) q + (1+q)*err n := by
  have hm := h.positive
  have hq' := zero_lt_one.trans_le hq
  obtain ⟨b,B,P,k,hP⟩ := h.layout
  let c := Price.root (M^3/12) q / M
  have hc : 0 < c := div_pos (Price.root_pos (by positivity) hq') hm
  obtain ⟨η,hη,hu⟩ := Bias.matching hw h.regular h.power h.V_nn hP hc le_rfl h.mass hm.le
  filter_upwards [hu,hη.bound one_pos] with n hu he
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (draft_nn w n)] at he
  obtain ⟨D,hD,hs,h1,h2⟩ := hu c ⟨le_rfl,le_rfl⟩
  refine ⟨D,hD,?_⟩
  have htally : tally γ f (scale n) D = Bias.priceCount f γ (Λ n) (scale n) D := by
    rw [tally_eq f γ (Λ n),shortCount,hs]
    simp [total]
  rw [htally]
  have hopt : M/(12*c^2)+q*(c*M) = Price.benchmark (M^3/12) q := optimal_cost hm hq
  have hle := (le_abs_self _).trans he
  linarith only [hopt,(abs_le.mp (h2.trans hle)).2,
    mul_le_mul_of_nonneg_left (abs_le.mp (h1.trans hle)).2 hq'.le]

theorem target_slope (hm : 0 < M) {s : ℝ} (hs : 1 ≤ s) :
    Price.benchmark (M^3/12) (s^3) = s^2*(3*target M/2) := by
  have hs' := zero_lt_one.trans_le hs
  have hq : 1 ≤ s^3 := one_le_pow₀ hs
  have hq' := zero_lt_one.trans_le hq
  have hA : 0 < M^3/12 := by positivity
  have he : s*Price.root (M^3/12) (s^3) = target M := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    dsimp only
    rw [mul_pow,Price.root_cube hA hq',target,Price.root_cube hA one_pos]
    field_simp
  unfold Price.benchmark Price.effective
  rw [ite_eq_right (not_lt.mpr hq),← he]
  ring

set_option maxHeartbeats 1000000 in
theorem Model.above_fixed {q R : ℝ} (h : Model f g γ M) (hw : Dense w)
    (ht : Tendsto Sigma.fst l atTop) (hq : 1 ≤ q) (hR : q < R)
    (hp : Tendsto (fun z => p z.1) l (𝓝 q)) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hsc : ∀ᶠ z in l, Expansion f z.2 γ (w z.1) (scale z.1) (Λ z.1) R (S*err z.1))
    (hco : ∀ᶠ z in l, Controls (densLaw f) z.2 (w z.1) (Λ z.1) (scale z.1) h.V h.J (T*rate w z.1))
    (hE : ∀ᶠ z in l, NearMax (w z.1) 1 (criterion γ (p z.1*Λ z.1) z.2) (E z.1 z.2)) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ z in l, ((E z.1 z.2).card:ℝ)/scale z.1 ≤ C) ∧
    Tendsto (fun z => Bias.scaledBias f γ (scale z.1) (E z.1 z.2) +
      q*Bias.priceCount f γ (Λ z.1) (scale z.1) (E z.1 z.2)) l
        (𝓝 (Price.benchmark (M^3/12) q)) := by
  let A := Price.benchmark (M^3/12) q
  let W := |A|+1
  have hW : 0 < W := by unfold W; positivity
  let C := S+T+1+q
  let e := fun z : Σ n : ℕ, Fin n → ℝ => C*err z.1 + |p z.1-q|
  have he : Tendsto e l (𝓝 0) := by
    simpa [Function.comp_def,e] using
      (((hw.draft_zero.const_mul C).comp ht).add (hp.sub_const q).abs)
  let B := fun z : Σ n : ℕ, Fin n → ℝ => Bias.scaledBias f γ (scale z.1) (E z.1 z.2) +
    q*Bias.priceCount f γ (Λ z.1) (scale z.1) (E z.1 z.2)
  let K := multiplier W + 1 + cap W
  have hq' := zero_lt_one.trans_le hq
  have hall : ∀ᶠ z in l, ((E z.1 z.2).card:ℝ)/scale z.1 ≤ cap W/h.v ∧
      A - e z ≤ B z ∧ B z ≤ A + K * e z := by
    filter_upwards [hsc,hco,hE,ht.eventually (h.fixed_competitor hw hq),
      ht.eventually (h.lower hw hW),ht.eventually hw.rate_bounds,
      ht.eventually (hw.gap_top.eventually (eventually_gt_atTop 0)),
      ht.eventually (hw.scales.count_top.eventually (eventually_gt_atTop 0)),
      hp.eventually (Icc_mem_nhds hq' hR),he.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/32))]
      with z hs hc hD hu hl hr hL hd hprice hsmall
    obtain ⟨P,hP,hcost⟩ := hu
    have hn := draft_nn w z.1
    have hle (t : ℝ) (ht : t ≤ C) : t*err z.1 ≤ e z :=
      (mul_le_mul_of_nonneg_right ht hn).trans (le_add_of_nonneg_right (abs_nonneg _))
    have he' : err z.1 ≤ e z := by simpa using hle 1 (by unfold C; linarith)
    have he₀ := hn.trans he'
    have hA : A ≤ W := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    refine fixed_cost h.dens.cont h.v_pos h.weights h.J_nn h.lip hd hL hprice hq
      he₀ hsmall (add_le_add (mul_le_mul_of_nonneg_right
        (show S ≤ C by unfold C; linarith) hn) le_rfl)
      ((mul_le_mul_of_nonneg_left hr.1 hT).trans (hle T (by unfold C; linarith)))
      (hr.2.trans he') h.positive hW.le hA hs hc hD hP
      (hcost.trans (add_le_add le_rfl ?_)) ?_ ?_
    · linarith only [he₀,hle (1+q) (by unfold C; linarith)]
    · intro F hF
      obtain ⟨_,_,_,hgeom⟩ := h.geometry
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun e he =>
        nonneg_gap hgeom h.dens.cont h.power e (hF.proper _ he))
    · intro F hF hm hb
      obtain ⟨hpos,hlo⟩ := hl F hF hm hb
      exact ⟨hpos,(sub_le_sub_left he' _).trans hlo⟩
  have hv := h.v_pos
  refine ⟨⟨cap W/h.v,by unfold cap; positivity,hall.mono fun _ hz => hz.1⟩,?_⟩
  have hlo := he.const_sub A
  have hhi := (he.const_mul K).const_add A
  rw [sub_zero] at hlo
  rw [mul_zero,add_zero] at hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hall.mono fun _ hz => hz.2.1) (hall.mono fun _ hz => hz.2.2)

theorem Model.above (h : Model f g γ M) (hw : Dense w) (ht : Tendsto Sigma.fst l atTop)
    (hp : Tendsto (fun z => p z.1) l (𝓝 1)) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hsc : ∀ᶠ z in l, Expansion f z.2 γ (w z.1) (scale z.1) (Λ z.1) 2 (S*err z.1))
    (hco : ∀ᶠ z in l, Controls (densLaw f) z.2 (w z.1) (Λ z.1) (scale z.1) h.V h.J (T*rate w z.1))
    (hE : ∀ᶠ z in l, NearMax (w z.1) 1 (criterion γ (p z.1*Λ z.1) z.2) (E z.1 z.2)) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ z in l, ((E z.1 z.2).card:ℝ)/scale z.1 ≤ C) ∧
    Tendsto (fun z => Bias.scaledBias f γ (scale z.1) (E z.1 z.2) +
      Bias.priceCount f γ (Λ z.1) (scale z.1) (E z.1 z.2)) l (𝓝 (3*target M/2)) := by
  simpa [Price.benchmark,Price.effective,target] using
    h.above_fixed hw ht le_rfl (by norm_num : (1:ℝ)<2) hp hS hT hsc hco hE

end OracleCount.Penalised.Extreme.Fast
