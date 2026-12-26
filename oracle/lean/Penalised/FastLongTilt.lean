module
public import Penalised.FastTransfer
import Mathlib.Tactic

/-! Tangent and transfer with the count restricted to long bins. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {α γ M u v : ℝ} {ι : Type*} {l : Filter ι}
  {d : ι → ℝ} {E : ι → Bins}

open Bias in
theorem Model.long_tilt_limit {L : ι → ℝ} {K : ℝ} (h : Model f g α M) (hg : 0 ≤ γ)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < ratio f α γ u v x)
    (hd : Tendsto d l atTop) (he : ∀ᶠ i in l, FreePartition (E i))
    (hL : Tendsto L l atTop) (hc : ∀ᶠ i in l, ((E i).card:ℝ)/d i ≤ K) :
    SupportsLimit l
      (fun i => u*scaledBias f α (d i) (E i) + v*scaledBias f γ (d i) (E i))
      (fun i => u*priceCount f α (L i) (d i) (E i) + v*priceCount f γ (L i) (d i) (E i))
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
  have hl : Tendsto (fun J : ℝ => 3*t^2*((1-1/J)^3*A)/6) atTop (𝓝 (3*t^2*A/6)) := by
    have h0 := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_id (α := ℝ) (x := atTop))
    simpa using ((((tendsto_const_nhds (x := (1:ℝ))).sub h0).pow 3).mul_const A
      |>.const_mul (3*t^2) |>.div_const 6)
  obtain ⟨Z,p,hmod⟩ := h.modulus
  obtain ⟨J,hJ,hJ',hpiece⟩ := ((hl.eventually (lt_mem_nhds hy)).and
    ((eventually_gt_atTop 1).and hmod)).exists
  have hJp : 0 < J := by linarith
  have hr := one_div_le_one_div_of_le one_pos hJ'.le
  have hpieces : Pieces f g α (1-1/J) (Z ∪ grid (J^p)) :=
    ⟨fun e he hz => hpiece e he (fun z hz' => hz z (Finset.mem_union_left _ hz'))
      (small (by positivity : 0 < J^p) he (fun z hz' => hz z (Finset.mem_union_right _ hz')))⟩
  obtain ⟨Y,W,hW,cert⟩ := h.regular.tilt h.power hg hp (by linarith : 0 ≤ 1-1/J)
    (by simp [hJp] : 1-1/J < 1) hpieces
  -- The finite set of cuts and the mass skipped on short cells give
  -- separate vanishing errors. No bound on the short count alone is needed.
  have herr : Tendsto (fun i => 4*t^3*W*Y.card/d i) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have hmass : Tendsto (fun i => 3*t^2*W*(K+Y.card)/(L i)^6) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp hL)
  have hsum := herr.add hmass
  rw [zero_add] at hsum
  filter_upwards [he,hd.eventually (eventually_ge_atTop 1),
    hL.eventually (eventually_gt_atTop 0),hc,
    hsum.eventually (gt_mem_nhds (show 0 < 3*t^2*((1-1/J)^3*A)-6*y by linarith))]
    with i hi' hd1 hLi hci hsmall
  have hd' := zero_lt_one.trans_le hd1
  have hsplit : 0 ≤ splitAt (d i) (L i) := by unfold splitAt; positivity
  have ha := tangent cert hi' hd' ht.le hsplit hW hW
  rw [intervalIntegral.integral_const_mul] at ha
  change 3*t^2*((1-1/J)^3*A-W*splitAt (d i) (L i)*((E i).card+(Y.card:ℝ))) ≤ _ at ha
  have hc' : (E i).card+(Y.card:ℝ) ≤ (K+Y.card)*d i := by
    rw [add_mul]
    exact add_le_add ((div_le_iff₀ hd').mp hci)
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hd1)
  have hh : 3*t^2*(W*splitAt (d i) (L i)*((E i).card+(Y.card:ℝ))) ≤
      3*t^2*W*(K+Y.card)/(L i)^6 := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc' (mul_nonneg hW hsplit)) (by positivity : 0 ≤ 3*t^2)).trans_eq ?_
    unfold splitAt
    field_simp
  simp only [total,gap_mix h.dens.cont h.power hg,Finset.sum_add_distrib,
    ← Finset.mul_sum] at ha
  unfold scaledBias priceCount total
  simp only [div_eq_mul_inv] at ha hh hsmall ⊢
  rw [ht3] at ha hsmall
  linarith only [ha,hh,hsmall]

theorem SupportsLimit.scale_price {B Q : ι → ℝ} {T s : ℝ}
    (h : SupportsLimit l B Q T) (hs : 0 < s) :
    SupportsLimit l B (fun i => s^3 * Q i) (s^2*T) := by
  intro x hx y hy
  filter_upwards [h (s*x) (mul_pos hs hx) y (by linarith)] with i hi
  linarith

/-- Saturation of the fitting cost with long counts determines the bias
at every evaluation power, even when short-bin counts do not vanish. -/
theorem Model.long_transfer_scaled {L : ι → ℝ} {K : ℝ} (h : Model f g α M) (hg : 0 ≤ γ)
    (hd : Tendsto d l atTop) (he : ∀ᶠ i in l, FreePartition (E i))
    (hL : Tendsto L l atTop) (hc : ∀ᶠ i in l, ((E i).card:ℝ)/d i ≤ K)
    (s : ℝ) (hs : 0 < s)
    (hfit : Tendsto (fun i => Bias.scaledBias f α (d i) (E i) + s^3*Bias.priceCount f α (L i) (d i) (E i))
      l (𝓝 (s^2*(3*target M/2)))) :
    Tendsto (fun i => Bias.scaledBias f γ (d i) (E i)) l (𝓝 (s^2*(allocation f g γ/2))) ∧
    Tendsto (fun i => Bias.priceCount f γ (L i) (d i) (E i)) l (𝓝 (allocation f g γ/s)) := by
  obtain ⟨P,_,hk⟩ := h.domination γ
  have hgTilt := h.long_tilt_limit hg (u := 0) (v := 1) (fun x hx => by
    have := h.regular.pos x hx
    simp only [Bias.ratio,zero_add,one_mul]
    positivity) hd he hL hc
  simp only [zero_mul,zero_add,one_mul] at hgTilt
  have ht := h.long_tilt_limit hg (u := P) (v := -1) (fun x hx => by
    simp only [Bias.ratio,neg_one_mul,neg_div]
    linarith [hk x hx]) hd he hL hc
  have hpin : Tendsto (fun i => Bias.scaledBias f γ (d i) (E i)) l
      (𝓝 (s^2*allocation f g γ/2)) ∧
      Tendsto (fun i => s^3 * Bias.priceCount f γ (L i) (d i) (E i)) l
      (𝓝 (s^2*allocation f g γ)) := by
    apply (hgTilt.scale_price hs).pin
    apply tendsto_order.2
    constructor
    · intro a ha
      simpa using (hgTilt.scale_price hs) 1 one_pos a (by simpa using ha)
    intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between ha
    have hm := ht s hs (3*P*s^2*target M-b) (by linarith)
    have hcst := (hfit.const_mul (2*P)).eventually (gt_mem_nhds
      (show 2*P*(s^2*(3*target M/2)) < 3*P*s^2*target M+(a-b) by linarith))
    filter_upwards [hm,hcst] with i hi hj
    linarith
  rw [← mul_div_assoc]
  refine ⟨hpin.1,?_⟩
  have hq := hpin.2.div_const (s^3)
  rw [show s^2*allocation f g γ / s^3 = allocation f g γ / s by field_simp] at hq
  exact hq.congr fun i => by field_simp

theorem Model.long_transfer {L : ι → ℝ} {K : ℝ} (h : Model f g α M) (hg : 0 ≤ γ)
    (hd : Tendsto d l atTop) (he : ∀ᶠ i in l, FreePartition (E i))
    (hL : Tendsto L l atTop) (hc : ∀ᶠ i in l, ((E i).card:ℝ)/d i ≤ K)
    (hfit : Tendsto (fun i => Bias.scaledBias f α (d i) (E i) + Bias.priceCount f α (L i) (d i) (E i))
      l (𝓝 (3*target M/2))) :
    Tendsto (fun i => Bias.scaledBias f γ (d i) (E i)) l (𝓝 (allocation f g γ/2)) ∧
    Tendsto (fun i => Bias.priceCount f γ (L i) (d i) (E i)) l (𝓝 (allocation f g γ)) := by
  simpa using h.long_transfer_scaled hg hd he hL hc 1 one_pos (by simpa using hfit)

end OracleCount.Penalised.Extreme.Fast
