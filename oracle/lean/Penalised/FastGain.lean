module
public import Penalised.FastFree
public import Penalised.FastEstimator
import Mathlib.Tactic

/-! Uniform control of the unpenalised score and comparison across prices. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {α γ M : ℝ} {w p : ℕ → ℝ} {E : Fit}
  {l : Filter (Σ n : ℕ, Fin n → ℝ)}
local notation "Λ" => Fast.gap w
local notation "d" => countScale (Fast.gap w)
local notation "μ" => iidLaw (densLaw f)

def gain (f : ℝ → ℝ) (α : ℝ) {n : ℕ} (X : Fin n → ℝ) (D : Bins) (u L : ℝ) :=
  (criterion α 0 X D - baseline α f X)/(u*L)

theorem Model.gain_bounds (h : Model f g α M) (hw : Dense w) :
    letI := h.dens.prob
    ∀ᶠ z in probFilter μ, ∀ D, Valid (w z.1) D →
      fluctuation α f z.2 (d z.1) (Λ z.1) D / 2 - 2*Bias.scaledBias f α (d z.1) D - 1 ≤
        gain f α z.2 D (d z.1) (Λ z.1) ∧
      gain f α z.2 D (d z.1) (Λ z.1) ≤ 2*fluctuation α f z.2 (d z.1) (Λ z.1) D + 1 := by
  have := h.dens.prob
  have ht := probFilter_fst μ
  have hid : ∀ᶠ n : ℕ in atTop, (n:ℝ) = (d n)^3*Λ n := by
    filter_upwards [hw.gap_top.eventually (eventually_gt_atTop 0)] with n hn
    exact scale_identity n hn
  obtain ⟨K,H,Z,geom⟩ := h.geometry
  obtain ⟨B₁,_,hp⟩ := hw.scales.prefix_bound h.dens h.means h.a_pos h.A_pos
  obtain ⟨B₂,_,hq⟩ := hw.scales.global_bound h.dens h.means h.a_pos h.A_pos hid
  obtain ⟨F,C,B,_,_,hsc⟩ := hw.score_bound h.dens h.means h.a_pos h.A_pos
  have h1 : ∀ᶠ z in probFilter μ, PrefixOK f z.2 h.a h.A (w z.1) (Λ z.1) (d z.1) :=
    squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hp
      (tendsto_const_nhds.div_atTop hw.gap_top)
  have h2 : ∀ᶠ z in probFilter μ, GlobalPrefix f z.2 h.a h.A (Λ z.1) (d z.1) :=
    squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hq
      (tendsto_const_nhds.div_atTop hw.gap_top)
  have h3 : ∀ᶠ z in probFilter μ, ScoreOK f z.2 (w z.1) h.A (relativeRate w z.1) F C :=
    squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hsc
      (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hr : Tendsto (fun n => crossRate (Λ n)) atTop (𝓝 0) := by
    simpa only [crossRate,sqrt_zero] using (log_ratio hw.gap_top).sqrt
  have small (x : ℝ) : ∀ᶠ n in atTop, crossRate (Λ n)*x ≤ 1 := by
    have hh := hr.mul_const x
    rw [zero_mul] at hh
    exact hh.eventually (ge_mem_nhds zero_lt_one)
  have hF := hw.relative_zero.const_mul (F α)
  rw [mul_zero] at hF
  have hx : ∀ᶠ z in probFilter μ, ∀ i, z.2 i ∈ Ico (0:ℝ) 1 := by
    apply probFilter_ae μ (P := fun _ X => ∀ i, X i ∈ Ico (0:ℝ) 1)
    filter_upwards with n
    filter_upwards [h.dens.reg n] with X hX i
    exact Ioo_subset_Ico_self (hX.mem i)
  filter_upwards [h1,h2,h3,hx,ht.eventually hid,ht.eventually (eventually_ge_atTop 2),
    ht.eventually (hw.gap_top.eventually (eventually_ge_atTop 1)),
    ht.eventually ((tendsto_log_atTop.comp hw.gap_top).eventually (eventually_ge_atTop 1)),
    ht.eventually (hw.scales.count_top.eventually (eventually_ge_atTop 1)),
    ht.eventually (small (freeCost h.a h.A K H Z 0)),
    ht.eventually (small ((1+2*globalFactor h.a h.A)*H)),
    ht.eventually (hF.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)))]
    with z hp hq hsc hx hn hn' hl hlog hd hc hk hF D hD
  have hd' := zero_lt_one.trans_le hd
  have hl' := zero_lt_one.trans_le hl
  have hb : 0 ≤ Bias.scaledBias f α (d z.1) D :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun e he =>
      nonneg_gap geom h.dens.cont h.power e (hD.1.proper _ he))
  have hN := (measures h.dens.cont h.v_pos h.weights hd' hD.1 z.2 hl').2.2.2
  have hcross := free_estimate hp hq h.dens hn' h.means h.a_pos h.A_pos hd hl hlog hn hx hD h.power geom
  have hcr := hcross.trans (show _ ≤ 1 + Bias.scaledBias f α (d z.1) D by
    unfold freeCost at hc ⊢
    linarith only [hc,mul_le_mul_of_nonneg_right hk hb])
  have hscore := score_error h.dens.cont h.power hD hd' hl' hn hsc.1 hsc.2 0
  simp only [proxy,allowance,zero_mul,abs_zero,add_zero] at hscore
  rw [← neg_sub (criterion α 0 z.2 D) (baseline α f z.2),neg_div] at hscore
  change |-gain f α z.2 D (d z.1) (Λ z.1) - _| ≤ _ at hscore
  constructor <;> linarith only [(abs_le.mp hcr).1,(abs_le.mp hcr).2,
    (abs_le.mp hscore).1,(abs_le.mp hscore).2,mul_le_mul_of_nonneg_right hF hN,hN,hb]

/-- Decreasing the price can only increase the unpenalised score,
up to the two optimization tolerances. -/
theorem gain_compare {n : ℕ} {X : Fin n → ℝ} {D P : Bins} {p q r v u L : ℝ}
    (hD : NearMax v 1 (criterion α (p*L) X) D)
    (hP : NearMax v 1 (criterion α (q*L) X) P)
    (hp : 0 ≤ p) (hr : p ≤ r) (hq : r < q) (hq' : q < 1)
    (hu : 0 < u) (hL : 0 < L) (hs : 2/(q-r) ≤ u*L) :
    gain f α X P u L - 1 ≤ gain f α X D u L := by
  have h₁ := hD.bound P hP.valid
  have h₂ := hP.bound D hD.valid
  unfold criterion at h₁ h₂
  have H := (div_le_iff₀ (sub_pos.mpr hq)).mp hs
  have H' : 2 ≤ u*L*(q-p) := H.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hr q) (by positivity))
  unfold gain
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',← sub_div,div_le_iff₀ (mul_pos hu hL)]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (hr.trans_lt hq))
  unfold criterion
  linarith only [mul_le_mul_of_nonneg_left h₁ (hp.trans (hr.trans hq.le)),
    mul_le_mul_of_nonneg_left h₂ hp,H',hq',hr,hq]

/-- At or below half price the fitted noise escapes every fixed bound.
The hypothesis permits approach to half from above. -/
theorem Model.noise_escape (h : Model f g α M) (hw : Dense w)
    (hl : letI := h.dens.prob; l ≤ probFilter μ)
    (hp : ∀ᶠ z in l, 0 ≤ p z.1) (hlo : ∀ r : ℝ, 1/2 < r → ∀ᶠ z in l, p z.1 ≤ r)
    (he : PriceRows f α w p E) :
    Tendsto (fun z => fluctuation α f z.2 (d z.1) (Λ z.1) (E z.1 z.2)) l atTop := by
  have := h.dens.prob
  have ht := (probFilter_fst μ).mono_left hl
  refine tendsto_atTop.mpr fun R => ?_
  let A := allocation f g α
  have hA : 0 < A := by
    unfold A allocation
    rw [← h.mass]
    have := h.positive
    positivity
  let T := 4*|R|+4*A+10
  have hT : 0 < T := by unfold T; positivity
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min one_pos (div_pos hA hT))
  obtain ⟨hs1,hsT⟩ := lt_min_iff.mp hs'
  have hlarge : T < A/s := (lt_div_iff₀ hs).mpr (by
    rw [mul_comm]; exact (lt_div_iff₀ hT).mp hsT)
  let q := (1+s^3)/2
  have hq : 1/2 < q := by unfold q; linarith [show 0 < s^3 by positivity]
  have hq' : q < 1 := by unfold q; linarith [pow_lt_one₀ hs.le hs1 (by decide : 3 ≠ 0)]
  have heff : 2*q-1 = s^3 := by unfold q; ring
  obtain ⟨r,hr,hr'⟩ := exists_between hq
  let price := fun n => q*Λ n
  let P := powerEstimator α w price
  have hprice : ∀ᶠ n in atTop, 0 ≤ price n := by
    filter_upwards [hw.gap_top.eventually (eventually_gt_atTop 0)] with n hn
    exact mul_nonneg (by linarith) hn.le
  have hP : PriceRows f α w (fun _ => q) P := by
    filter_upwards [powerEstimator_rows h.power hw hprice] with n hn
    exact ae_of_all _ hn.2
  have hm := h.matching_shorts hw hl hq hq'
  have hconst : Tendsto (fun _ => q) l (𝓝 q) := tendsto_const_nhds
  have hnoise := h.subcritical_noise hw h.power hl hq hq' hs heff
    (p := fun _ => q) hconst hP hm
  have hbias := (h.subcritical hw h.power hl hq hq' hs heff
    (p := fun _ => q) hconst hP hm).2.1
  have hsmall : s^2*(A/2) < A := by
    nlinarith [mul_lt_mul_of_pos_right (pow_lt_one₀ hs.le hs1 (by decide : 2 ≠ 0)) hA]
  have htop := (hw.scales.count_top.comp ht).atTop_mul_atTop₀ (hw.gap_top.comp ht)
  filter_upwards [(h.gain_bounds hw).filter_mono hl,(probFilter_ae μ he).filter_mono hl,
    (probFilter_ae μ hP).filter_mono hl,hp,hlo r hr,
    hnoise.eventually (lt_mem_nhds hlarge),hbias.eventually (gt_mem_nhds hsmall),
    ht.eventually (hw.scales.count_top.eventually (eventually_gt_atTop 0)),
    ht.eventually (hw.gap_top.eventually (eventually_gt_atTop 0)),
    htop.eventually (eventually_ge_atTop (2/(q-r)))] with z hg hD hP' hp' hpr hn hb hd hL htop'
  have hc := gain_compare (f := f) hD hP' hp' hpr hr' hq' hd hL htop'
  unfold T at hn
  linarith only [(hg _ hD.valid).2,(hg _ hP'.valid).1,hc,hn,hb,le_abs_self R]

end OracleCount.Penalised.Extreme.Fast
