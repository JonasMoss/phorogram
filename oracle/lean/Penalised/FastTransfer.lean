module
public import Penalised.FastTilt
public import Penalised.FastRealized
import Mathlib.Tactic

/-! A histogram attaining the fitting tangent must attain every positive tilt. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {α γ M u v : ℝ} {ι : Type*} {l : Filter ι}
  {d : ι → ℝ} {E : ι → Bins}

def allocation (f g : ℝ → ℝ) (γ : ℝ) :=
  (6:ℝ)^(-(1/3:ℝ)) * ∫ x in (0:ℝ)..1, Bias.profile f g γ x

def SupportsLimit (l : Filter ι) (B Q : ι → ℝ) (T : ℝ) :=
  ∀ x : ℝ, 0 < x → ∀ y : ℝ, y < 3*x^2*T → ∀ᶠ i in l, y < 2*B i + 2*x^3*Q i

open Bias in
theorem Model.tilt_limit (h : Model f g α M) (hg : 0 ≤ γ)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < ratio f α γ u v x)
    (hd : Tendsto d l atTop) (he : ∀ᶠ i in l, FreePartition (E i)) :
    SupportsLimit l
      (fun i => u*scaledBias f α (d i) (E i) + v*scaledBias f γ (d i) (E i))
      (fun i => u*tally α f (d i) (E i) + v*tally γ f (d i) (E i))
      (u*target M + v*allocation f g γ) := by
  intro x hx y hy
  let k := (6:ℝ)^(-(1/3:ℝ))
  have hk : 0 < k := by unfold k; positivity
  have hk3 : k^3 = 1/6 := by
    unfold k
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6)]
    norm_num
  let t := x/k
  have ht : 0 < t := by unfold t; positivity
  have ht3 : t^3 = 6*x^3 := by unfold t; rw [div_pow,hk3]; ring
  let R := ratio f α γ u v
  let m := fun z => R z * Bias.profile f g α z
  have hm (z) (hz : z ∈ Icc (0:ℝ) 1) : m z =
      u*Bias.profile f g α z + v*Bias.profile f g γ z := by
    have := rpow_pos_of_pos (h.regular.pos z hz) α
    unfold m R ratio Bias.profile
    field_simp
  have hi : IntervalIntegrable (Bias.profile f g γ) volume 0 1 := by
    have hc := h.regular.ratio_cont γ 0 1
    rw [← uIcc_of_le zero_le_one] at hc
    refine (h.regular.integ.continuousOn_mul hc).congr ?_
    intro z hz
    have hz' := uIoc_subset_uIcc hz
    rw [uIcc_of_le zero_le_one] at hz'
    have := rpow_pos_of_pos (h.regular.pos z hz') α
    simp [ratio,Bias.profile]
    field_simp
  let A := ∫ z in (0:ℝ)..1, m z
  have hA : 3*x^2*(u*target M + v*allocation f g γ) = 3*t^2*A/6 := by
    have eq : A = u*M + v*(∫ z in (0:ℝ)..1, Bias.profile f g γ z) := by
      unfold A
      rw [intervalIntegral.integral_congr (show EqOn m
        (fun z => u*Bias.profile f g α z + v*Bias.profile f g γ z) (uIcc 0 1) by
          rw [uIcc_of_le zero_le_one]; exact fun _ hz => hm _ hz),
        intervalIntegral.integral_add (h.regular.integ.const_mul _) (hi.const_mul _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,h.mass]
    rw [target_eq h.positive,eq]
    change 3*x^2*(u*(k*M)+v*(k*_)) = 3*(x/k)^2*_ / 6
    field_simp
    ring_nf
    rw [hk3]
    ring
  rw [hA] at hy
  have hl : Tendsto (fun L : ℝ => 3*t^2*((1-1/L)^3*A)/6) atTop (𝓝 (3*t^2*A/6)) := by
    have h0 := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_id (α := ℝ) (x := atTop))
    simpa using ((((tendsto_const_nhds (x := (1:ℝ))).sub h0).pow 3).mul_const A
      |>.const_mul (3*t^2) |>.div_const 6)
  obtain ⟨Z,p,hmod⟩ := h.modulus
  obtain ⟨L,hL,hL',hpiece⟩ := ((hl.eventually (lt_mem_nhds hy)).and
    ((eventually_gt_atTop 1).and hmod)).exists
  have hLp : 0 < L := by linarith
  have hr := one_div_le_one_div_of_le one_pos hL'.le
  have hpieces : Pieces f g α (1-1/L) (Z ∪ grid (L^p)) :=
    ⟨fun e he hz => hpiece e he (fun z hz' => hz z (Finset.mem_union_left _ hz'))
      (small (by positivity : 0 < L^p) he (fun z hz' => hz z (Finset.mem_union_right _ hz')))⟩
  obtain ⟨Y,W,hW,cert⟩ := h.regular.tilt h.power hg hp (by linarith : 0 ≤ 1-1/L)
    (by simp [hLp] : 1-1/L < 1) hpieces
  have herr : Tendsto (fun i => 4*t^3*W*Y.card/d i) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  filter_upwards [he,hd.eventually (eventually_gt_atTop 0),
    herr.eventually (gt_mem_nhds (show 0 < 3*t^2*((1-1/L)^3*A)-6*y by linarith))]
    with i hi' hd' hsmall
  have hlong : longs (E i) 0 = E i := Finset.filter_true_of_mem fun e he' =>
    not_le.mpr (sub_pos.mpr (hi'.proper e he').2.1)
  have ha := tangent cert hi' hd' ht.le le_rfl hW hW
  rw [hlong,mul_zero,zero_mul,sub_zero,intervalIntegral.integral_const_mul] at ha
  change 3*t^2*((1-1/L)^3*A) ≤ _ at ha
  simp only [total,gap_mix h.dens.cont h.power hg,Finset.sum_add_distrib,
    ← Finset.mul_sum] at ha
  unfold scaledBias tally total
  simp only [div_eq_mul_inv] at ha hsmall ⊢
  rw [ht3] at ha hsmall
  linarith only [ha,hsmall]

theorem SupportsLimit.pin {B Q : ι → ℝ} {T : ℝ} (hs : SupportsLimit l B Q T)
    (hc : Tendsto (fun i => 2*B i + 2*Q i) l (𝓝 (3*T))) :
    Tendsto B l (𝓝 (T/2)) ∧ Tendsto Q l (𝓝 T) := by
  have sec (a x : ℝ) (hx : 0 < x)
      (h : 0 < (x-1)*(3*(x+1)*T-2*(x^2+x+1)*a)) :
      ∀ᶠ i in l, (x^3-1)*a < (x^3-1)*Q i := by
    obtain ⟨y,hy,hy'⟩ := exists_between
      (show 3*T+2*(x^3-1)*a < 3*x^2*T by linarith)
    filter_upwards [hs x hx y hy',hc.eventually
      (gt_mem_nhds (show 3*T < y-2*(x^3-1)*a by linarith))] with i hi hj
    linarith
  have hq : Tendsto Q l (𝓝 T) := by
    apply tendsto_order.2
    have cont (a : ℝ) : Continuous (fun x : ℝ => 3*(x+1)*T-2*(x^2+x+1)*a) := by fun_prop
    constructor
    · intro a ha
      have h1 : ∀ᶠ x : ℝ in 𝓝[>] (1:ℝ), 0 < 3*(x+1)*T-2*(x^2+x+1)*a :=
        (cont a).continuousAt.continuousWithinAt.eventually (lt_mem_nhds (by dsimp; linarith))
      have h2 : ∀ᶠ x : ℝ in 𝓝[>] (1:ℝ), 1 < x := self_mem_nhdsWithin
      obtain ⟨x,hx,hx'⟩ := (h2.and h1).exists
      change 1 < x at hx
      have hp : 0 < x^3-1 := sub_pos.mpr (one_lt_pow₀ hx (by decide))
      exact (sec a x (by linarith) (mul_pos (sub_pos.mpr hx) hx')).mono fun _ hi =>
        lt_of_mul_lt_mul_left hi hp.le
    intro a ha
    have h1 : ∀ᶠ x : ℝ in 𝓝[<] (1:ℝ), 3*(x+1)*T-2*(x^2+x+1)*a < 0 :=
      (cont a).continuousAt.continuousWithinAt.eventually (gt_mem_nhds (by dsimp; linarith))
    have h2 : ∀ᶠ x : ℝ in 𝓝[<] (1:ℝ), x < 1 := self_mem_nhdsWithin
    have h3 : ∀ᶠ x : ℝ in 𝓝[<] (1:ℝ), 0 < x := eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)
    obtain ⟨x,hx,hx',hx''⟩ := (h1.and (h2.and h3)).exists
    change x < 1 at hx'
    have hp : x^3-1 < 0 := sub_neg.mpr (pow_lt_one₀ hx''.le hx' (by decide))
    exact (sec a x hx'' (mul_pos_of_neg_of_neg (sub_neg.mpr hx') hx)).mono fun i hi =>
      Classical.byContradiction fun h => (not_le.mpr hi) (mul_le_mul_of_nonpos_left (le_of_not_gt h) hp.le)
  refine ⟨?_,hq⟩
  convert (hc.sub (hq.const_mul 2)).div_const 2 using 1
  · ext; ring
  · congr 1; ring

theorem Model.domination (h : Model f g α M) (γ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc (0:ℝ) 1, f x ^ γ / f x ^ α < K := by
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (h.regular.ratio_cont γ 0 1)
  have hf := h.regular.pos z hz
  refine ⟨f z ^ γ / f z ^ α + 1,by positivity,fun x hx => ?_⟩
  have := hmax hx
  simp only [Bias.ratio,zero_add,one_mul] at this
  exact lt_of_le_of_lt this (lt_add_one _)

/-- Only the sum of bias and weighted count has to be optimal. -/
theorem Model.transfer (h : Model f g α M) (hg : 0 ≤ γ)
    (hd : Tendsto d l atTop) (he : ∀ᶠ i in l, FreePartition (E i))
    (hfit : Tendsto (fun i => Bias.scaledBias f α (d i) (E i) + tally α f (d i) (E i))
      l (𝓝 (3*target M/2))) :
    Tendsto (fun i => Bias.scaledBias f γ (d i) (E i)) l (𝓝 (allocation f g γ/2)) ∧
    Tendsto (fun i => tally γ f (d i) (E i)) l (𝓝 (allocation f g γ)) := by
  obtain ⟨K,_,hk⟩ := h.domination γ
  have hs := h.tilt_limit hg (u := 0) (v := 1) (fun x hx => by
    have := h.regular.pos x hx
    simp only [Bias.ratio,zero_add,one_mul]
    positivity) hd he
  simp only [zero_mul,zero_add,one_mul] at hs
  have ht := h.tilt_limit hg (u := K) (v := -1) (fun x hx => by
    simp only [Bias.ratio,neg_one_mul,neg_div]
    linarith [hk x hx]) hd he
  apply hs.pin
  apply tendsto_order.2
  constructor
  · intro a ha
    simpa using hs 1 one_pos a (by simpa using ha)
  intro a ha
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  have hm := ht 1 one_pos (3*K*target M-b) (by linarith)
  have hc := (hfit.const_mul (2*K)).eventually (gt_mem_nhds
    (show 2*K*(3*target M/2) < 3*K*target M+(a-b) by linarith))
  filter_upwards [hm,hc] with i hi hj
  linarith

variable {w b : ℕ → ℝ} {D : Fit}
local notation "Λ" => Fast.gap w
local notation "scale" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

theorem Model.transfer_prob (h : Model f g α M) (hg : 0 ≤ γ)
    (hw : Dense w) (hb : Margin w b) (hD : FittedRows f α w b D) :
    ConvergesProb μ (fun n X => Bias.scaledBias f γ (scale n) (D n X)) (allocation f g γ/2) ∧
    ConvergesProb μ (fun n X => tally γ f (scale n) (D n X)) (allocation f g γ) ∧
    ConvergesProb μ (fun n X => fluctuation γ f X (scale n) (Λ n) (D n X)) 0 := by
  have := h.dens.prob
  obtain ⟨_,_,hbl,hnl,hql⟩ := h.transition hw hb hD
  rw [convergesProb_iff] at hbl hnl hql
  simp only [convergesProb_iff]
  have ht := probFilter_fst μ
  have hd := hw.scales.count_top.comp ht
  have he := (probFilter_ae μ hD).mono fun _ hz => hz.valid.1
  have hc := hbl.add hql
  rw [show target M/2 + target M = 3*target M/2 by ring] at hc
  obtain ⟨hB,hQ⟩ := h.transfer hg hd he hc
  refine ⟨hB,hQ,?_⟩
  obtain ⟨K,hK,hk⟩ := h.domination γ
  have hup := hnl.const_mul K
  rw [mul_zero] at hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [he,hd.eventually (eventually_gt_atTop 0),
      ht.eventually (hw.gap_top.eventually (eventually_gt_atTop 0))] with z hz hd' hl
    apply div_nonneg _ (mul_pos hd' hl).le
    apply Finset.sum_nonneg
    intro e he'
    have ho := hz.proper e he'
    obtain ⟨x,hx,hx'⟩ := Bias.avg_attained h.dens.cont ho
    have hf := h.regular.pos x (Icc_subset_Icc ho.1 ho.2.2 (Ioo_subset_Icc_self hx))
    apply mul_nonneg _ (sq_nonneg _)
    change 0 ≤ Bias.avg f e ^ γ
    rw [← hx']
    positivity
  filter_upwards [he,hd.eventually (eventually_gt_atTop 0),
    ht.eventually (hw.gap_top.eventually (eventually_gt_atTop 0))] with z hz hd' hl
  unfold fluctuation noise
  rw [← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (mul_pos hd' hl).le
  apply Finset.sum_le_sum
  intro e he'
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have ho := hz.proper e he'
  obtain ⟨x,hx,hx'⟩ := Bias.avg_attained h.dens.cont ho
  have hm := Icc_subset_Icc ho.1 ho.2.2 (Ioo_subset_Icc_self hx)
  change Bias.avg f e^γ ≤ K * Bias.avg f e^α
  rw [← hx']
  exact ((div_lt_iff₀ (rpow_pos_of_pos (h.regular.pos x hm) α)).mp (hk x hm)).le

theorem Model.bin_count (h : Model f g α M) (hw : Dense w) (hb : Margin w b)
    (hD : FittedRows f α w b D) :
    ConvergesProb μ (fun n X => ((D n X).card:ℝ)/scale n) (allocation f g 0) := by
  simpa [tally,total,powerWeight] using (h.transfer_prob le_rfl hw hb hD).2.1

/-- Fit at α, evaluate at γ, including twice KL on the positive-height event. -/
theorem Model.cross_power (h : Model f g α M) (hg : 0 ≤ γ)
    (hw : Dense w) (hb : Margin w b) (hD : FittedRows f α w b D) :
    ConvergesProb μ (fun n X => (scale n)^2 * realized γ f X (D n X))
      (allocation f g γ/2) := by
  obtain ⟨hB,_,hN⟩ := h.transfer_prob hg hw hb hD
  exact (h.realized_of_bias hg hw hD hB hN).2

theorem Model.cross_l2 (h : Model f g α M) (hw : Dense w) (hb : Margin w b)
    (hD : FittedRows f α w b D) :
    ConvergesProb μ (fun n X => (scale n)^2 * histLoss f X (D n X)) (allocation f g 1/2) := by
  have := h.dens.prob
  rw [convergesProb_iff]
  apply ((convergesProb_iff μ _ _).mp (h.cross_power zero_le_one hw hb hD)).congr'
  filter_upwards [probFilter_ae μ hD] with z hz
  rw [realized_one h.dens.cont hz.valid.1]

end OracleCount.Penalised.Extreme.Fast
