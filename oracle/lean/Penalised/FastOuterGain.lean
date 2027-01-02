module
public import Penalised.FastOuterVariation
public import Penalised.FastOuterUniform
import Mathlib.Tactic

/-! Parameters in the two exterior shifts. A cubic power of log L already
suffices for the quadratic winning slack. We allow every displacement
between this choice and the fourth power used in the exterior notes.
All bounds are uniform in the local slope above a positive lower bound. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterGain
open Real Filter Topology Set ScanCellScale

def delta (L : ℝ) := (log L)^3 / √L
def core (L : ℝ) := duration L - 2*ScanMargin.margin L

variable {K : ℝ} {ι : Type*} {l : Filter ι} {L Y : ι → ℝ} {a₀ d : ℝ}

/-- The fluctuation part of the gain per unit displacement is negligible
relative to the smallest deterministic trend. -/
theorem noise_small (hL : Tendsto L l atTop) (ha : 0 < a₀) (hd : 0 < d) (G : ℝ) :
    ∀ᶠ i in l, 4*(G*√(log (L i)))/d ≤ a₀*√(L i)*d := by
  have ht : Tendsto (fun i => log (L i) / L i) l (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have hs := ht.sqrt.const_mul (4*G/d)
  rw [sqrt_zero,mul_zero] at hs
  filter_upwards [hs.eventually (gt_mem_nhds (mul_pos ha hd)),
    hL.eventually (eventually_gt_atTop 0)] with i hi h
  rw [sqrt_div' _ h.le,← mul_div_assoc,div_lt_iff₀ (sqrt_pos.mpr h)] at hi
  convert hi.le using 1 <;> ring

/-- Upper exposure gain, simultaneously for all larger displacements and
all admissible local slopes. The lower exposure needs no larger gain. -/
theorem gain (hL : Tendsto L l atTop) (ha : 0 < a₀) (hd : 0 < d) (G : ℝ) :
    ∀ᶠ i in l, ∀ a ≥ a₀, ∀ δ ≥ delta (L i),
      2*(log (L i))^2 < δ*(a*√(L i)*(2*d) - 4*(G*√(log (L i)))/d) := by
  filter_upwards [noise_small hL ha hd G,hL.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp hL).eventually (eventually_gt_atTop (2/(a₀*d)))]
    with i hi hL' hbig a ha' δ hδ
  have hp := sqrt_pos.mpr (zero_lt_one.trans hL')
  have hl := log_pos hL'
  have hbig' := (div_lt_iff₀ (mul_pos ha hd)).mp hbig
  have hlo : a₀*√(L i)*d ≤ a*√(L i)*(2*d) - 4*(G*√(log (L i)))/d := by
    linarith only [hi,mul_le_mul_of_nonneg_right ha' (mul_pos hp hd).le]
  calc
    _ < log (L i) * (a₀*d) * (log (L i))^2 :=
      mul_lt_mul_of_pos_right hbig' (by positivity)
    _ = delta (L i) * (a₀*√(L i)*d) := by unfold delta; field_simp
    _ ≤ _ := mul_le_mul hδ hlo (by positivity) ((by unfold delta; positivity : 0 ≤ delta (L i)).trans hδ)

theorem absorb (hL : Tendsto L l atTop) (hY : Tendsto Y l (𝓝 0)) (Z : ℝ) :
    ∀ᶠ i in l, Z*log (L i)+Y i ≤ (log (L i))^2 := by
  filter_upwards [(tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop (Z+1)),
    hY.eventually (gt_mem_nhds zero_lt_one)] with i hl hz hy
  simp only [Function.comp_apply] at hl hz
  linarith only [mul_le_mul_of_nonneg_right hz (zero_le_one.trans hl),hl,hy]

theorem delta_range (hL : Tendsto L l atTop) :
    ∀ᶠ i in l, 0 < delta (L i) ∧ delta (L i) ≤ ScanMargin.delta (L i) := by
  filter_upwards [hL.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop 1)] with i hi h
  have hl := log_pos hi
  have hp := zero_lt_one.trans hi
  unfold delta ScanMargin.delta
  exact ⟨by positivity,div_le_div_of_nonneg_right (pow_le_pow_right₀ h (by decide)) (sqrt_nonneg _)⟩

/-- Width of the closed core, with room for the inner ramps and for
shorts starting at the right endpoint. -/
theorem widths (hL : Tendsto L l atTop) :
    ∀ᶠ i in l, 0 < ScanMargin.margin (L i) ∧
      ScanBlocks.width (L i) ≤ 1/(L i)^6 ∧ 1/(L i)^6 ≤ ScanMargin.margin (L i) ∧
      4*ScanMargin.margin (L i) < core (L i) ∧ core (L i) ≤ duration (L i) ∧
      L i * ScanMargin.margin (L i) = trim (L i) := by
  have ht : Tendsto (fun i => log (L i) / L i) l (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  filter_upwards [hL.eventually (eventually_gt_atTop 1),ScanMargin.margin_positive hL,
    (trim_top hL).eventually (eventually_ge_atTop 1),
    (trim_ratio hL).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6)),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/12))]
      with i hi hm htrim hr hw
  have hp := zero_lt_one.trans hi
  have hlen : L i * ScanMargin.margin (L i) = trim (L i) :=
    mul_div_cancel₀ _ hp.ne'
  refine ⟨hm,?_,?_,?_,sub_le_self _ (by positivity),hlen⟩
  · have h := (div_lt_iff₀ hp).mp hw
    rw [ScanBlocks.width,← le_log_iff_exp_le (by positivity),log_div (by norm_num) (by positivity),
      log_one,log_pow]
    norm_num
    linarith only [h,log_pos hi]
  · exact (one_div_le_one_div_of_le hp
      (le_self_pow₀ hi.le (by decide : (6:ℕ) ≠ 0))).trans
        (div_le_div_of_nonneg_right htrim hp.le)
  · have hr' := (div_lt_iff₀ (mul_pos hp (duration_pos hp))).mp hr
    apply lt_of_mul_lt_mul_left _ hp.le
    unfold core
    linarith only [hr',hlen]

/-- The same vanishing variation error works on the original and the
shifted paths. -/
theorem variation_zero (hL : Tendsto L l atTop) (hi K d : ℝ) :
    Tendsto (fun i => ScanProxyLimit.bound (L i) hi K d) l (𝓝 0) :=
  ScanProxyLimit.bound_limit hL hi K d

theorem variation_pos {x K : ℝ} (hx : 1 < x) (hK : 0 < K) (hd : 0 < d) (hi : ℝ) :
    0 < ScanProxyLimit.bound x hi K d := by
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  have ht := duration_pos hp
  have hq : 0 < ScanProxyLimit.quarter x := by unfold ScanProxyLimit.quarter; positivity
  unfold ScanProxyLimit.bound
  positivity

/-- Common deterministic requirements for both shifts, with physical
comparison error Z log L and trend envelope G sqrt(log L). -/
structure Ready (L a₀ d Z G Y δ : ℝ) : Prop where
  level : 1 < L
  log_one : 1 ≤ log L
  margin : 0 < ScanMargin.margin L
  width : ScanBlocks.width L ≤ 1/L^6
  fits : 1/L^6 ≤ ScanMargin.margin L
  room : 4*ScanMargin.margin L < core L
  duration_le : core L ≤ duration L
  trim_eq : L*ScanMargin.margin L = trim L
  pos : 0 < δ
  small : δ ≤ √(duration L*log L)
  slack : 0 < (log L)^2
  absorb : Z*log L + Y ≤ (log L)^2
  upper : ∀ a ≥ a₀, 2*(log L)^2 < δ*(a*√L*(2*d) - 4*(G*√(log L))/d)
  lower : ∀ a ≥ a₀, Z*log L + Y + (log L)^2 < δ*(a*√L*(2*d) - 4*(G*√(log L))/d)

theorem size (x : ℝ) : ScanMargin.margin x + core x + ScanMargin.margin x = duration x := by
  unfold core
  ring

namespace Ready
variable {x Z G e δ o τ R : ℝ} (h : Ready x a₀ d Z G e δ)
include h

theorem core_pos : 0 < core x := (mul_pos (by norm_num) h.margin).trans h.room

theorem clear (hend : o+duration x ≤ τ) :
    o+ScanMargin.margin x+core x+1/x^6 ≤ τ := by
  linarith only [h.fits,size x,hend]

theorem loss (hR : R ≤ Z*log x) : R + e ≤ (log x)^2 :=
  (add_le_add_left hR _).trans h.absorb

theorem win (he : 0 ≤ e) (hR : R ≤ Z*log x) : R ≤ (log x)^2 :=
  (le_add_of_nonneg_right he).trans (h.loss hR)

end Ready

theorem ready (hL : Tendsto L l atTop) (hY : Tendsto Y l (𝓝 0))
    (ha : 0 < a₀) (hd : 0 < d) (Z G : ℝ) :
    ∀ᶠ i in l, ∀ δ ∈ Icc (delta (L i)) (ScanMargin.delta (L i)),
      Ready (L i) a₀ d Z G (Y i) δ := by
  filter_upwards [hL.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop 1),
    widths hL,delta_range hL,OuterVariation.delta_small hL,absorb hL hY Z,gain hL ha hd G]
    with i hi hl hw hδ hs hε hg δ h
  obtain ⟨hm,hq,hf,hr,ht,he⟩ := hw
  refine ⟨hi,hl,hm,hq,hf,hr,ht,he,hδ.1.trans_le h.1,h.2.trans hs,
    pow_pos (log_pos hi) _,hε,fun a ha' => hg a ha' δ h.1,fun a ha' => ?_⟩
  linarith only [hε,hg a ha' δ h.1]

theorem eventually_ready (hL : Tendsto L l atTop) (ha : 0 < a₀) (hd : 0 < d)
    (hi K Z G : ℝ) :
    ∀ᶠ i in l,
      let Y := ScanProxyLimit.bound (L i) hi K d
      Ready (L i) a₀ d Z G Y (delta (L i)) ∧
        Ready (L i) a₀ d Z G Y (ScanMargin.delta (L i)) := by
  filter_upwards [ready hL (variation_zero hL hi K d) ha hd Z G,delta_range hL]
    with i hr hd' using ⟨hr _ ⟨le_rfl,hd'.2⟩,hr _ ⟨hd'.2,le_rfl⟩⟩

/-- Take the loss constant from the simultaneous physical comparison,
and use twice the one-path noise constant as the trend constant. -/
theorem prepare {err : ι → ℝ} {α b U : ℝ}
    (hL : Tendsto L l atTop) (he : Tendsto err l (𝓝 0))
    (ha : 0 < a₀) (hd : 0 < d) (hK : 0 < K)
    (hα : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (C H hi : ℝ) :
    ∀ᶠ i in l,
      let Z := OuterUniform.factor α b U C
      let Y := ScanProxyLimit.bound (L i) hi K d
      (∀ v ≥ b, OuterTile.loss α v U C (L i) |err i| ≤ Z*log (L i)) ∧
      0 < Y ∧ H*√(log (L i))+H*√(log (L i)) ≤ 2*H*√(log (L i)) ∧
      Ready (L i) a₀ d Z (2*H) Y (delta (L i)) ∧
      Ready (L i) a₀ d Z (2*H) Y (ScanMargin.delta (L i)) := by
  have he' := he.abs
  rw [abs_zero] at he'
  filter_upwards [eventually_ready hL ha hd hi K (OuterUniform.factor α b U C) (2*H),
    he'.eventually (gt_mem_nhds zero_lt_one)] with i h he''
  exact ⟨fun _ hv => OuterUniform.loss_le hα hb hu hv h.1.log_one he''.le,
    variation_pos h.1.level hK hd hi,by linarith only,h⟩

/-- The shaven core has the same first-order duration as the whole
cell, and the rescaled margin is negligible by comparison. -/
theorem core_top (hL : Tendsto L l atTop) :
    Tendsto (fun i => L i * core (L i)) l atTop := by
  refine tendsto_atTop_mono' _ ?_ ((scale_top hL).atTop_mul_const (by norm_num : (0:ℝ)<1/2))
  filter_upwards [widths hL,hL.eventually (eventually_gt_atTop 0)] with i hi hp
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have h := hi.2.2.2.1
  unfold core at *
  linarith only [hi.1,h]

theorem core_trim_ratio (hL : Tendsto L l atTop) :
    Tendsto (fun i => trim (L i)/(L i * core (L i))) l (𝓝 0) := by
  have h := (trim_ratio hL).const_mul 2
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [(core_top hL).eventually (eventually_gt_atTop 0),
      (trim_top hL).eventually (eventually_gt_atTop 0)] with i hi ht
    exact div_nonneg ht.le hi.le
  filter_upwards [widths hL,hL.eventually (eventually_gt_atTop 0),
    (trim_top hL).eventually (eventually_gt_atTop 0)] with i hi hp ht
  have hc : duration (L i) ≤ 2*core (L i) := by
    have h' := hi.2.2.2.1
    unfold core at *
    linarith only [hi.1,h']
  rw [← mul_div_assoc,mul_comm (2:ℝ),← div_div_eq_mul_div]
  exact div_le_div_of_nonneg_left ht.le
    (div_pos (mul_pos hp (duration_pos hp)) (by norm_num))
    (by linarith only [mul_le_mul_of_nonneg_left hc hp.le])

theorem core_endpoint {q : ι → ℝ} {s : ℝ} (hL : Tendsto L l atTop) (hq : Tendsto q l (𝓝 s)) :
    Tendsto (fun i => √(L i * core (L i)) * √(8*(2*log (L i) + q i))/trim (L i))
      l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (endpoint_ratio hL hq) ?_ ?_
  · filter_upwards [(trim_top hL).eventually (eventually_gt_atTop 0)] with i ht
    positivity
  filter_upwards [widths hL,hL.eventually (eventually_gt_atTop 0),
    (trim_top hL).eventually (eventually_gt_atTop 0)] with i hi hp ht
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hi.2.2.2.2.1 hp.le)) (sqrt_nonneg _)) ht.le

/-- The endpoint height used after the inner translation remains
negligible on the scale of the trim. -/
theorem endpoint_shift {δ : ι → ℝ} (hL : Tendsto L l atTop)
    (hδ : ∀ᶠ i in l, δ i ∈ Icc 0 (ScanMargin.delta (L i))) (A : ℝ) :
    Tendsto (fun i => √(L i)*(A*√(duration (L i)*log (L i)) + δ i)/trim (L i)) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ScanMargin.height_ratio hL A)
    (ScanMargin.height_ratio hL (A+1)) ?_ ?_
  · filter_upwards [hδ,(trim_top hL).eventually (eventually_gt_atTop 0)] with i hd ht
    unfold ScanMargin.height
    exact div_le_div_of_nonneg_right (by linarith only [mul_nonneg (sqrt_nonneg (L i)) hd.1]) ht.le
  filter_upwards [hδ,OuterVariation.delta_small hL,(trim_top hL).eventually
    (eventually_gt_atTop 0)] with i hd hs ht
  unfold ScanMargin.height
  apply div_le_div_of_nonneg_right _ ht.le
  linarith only [mul_le_mul_of_nonneg_left (hd.2.trans hs) (sqrt_nonneg (L i))]

private theorem penalty_le {A b u v : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : u ≤ v) :
    ScanTile.penalty b (-v) A ≤ ScanTile.penalty b (-u) A := by
  unfold ScanTile.penalty
  rw [abs_neg,abs_neg,abs_of_nonneg hu,abs_of_nonneg (hu.trans hv),neg_sq,neg_sq]
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg
    (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) hA)
      (pow_le_pow_left₀ hu hv 2))) hb)

/-- Comparison on the two ramp increments. Both the translation in the
notes and any smaller nonnegative displacement have asymptotic cost one. -/
theorem translation {δ : ι → ℝ} {A : ℝ} (hL : Tendsto L l atTop) (hA : 0 ≤ A)
    (hδ : ∀ᶠ i in l, δ i ∈ Icc 0 (ScanMargin.delta (L i))) :
    Tendsto (fun i => ScanTile.penalty (ScanMargin.margin (L i)) (-(δ i))
      (A*√(ScanMargin.margin (L i)*log (L i)))) l (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ScanMargin.translation hL A)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [hδ,ScanMargin.margin_positive hL] with i hd hb
    have h := penalty_le (mul_nonneg hA (sqrt_nonneg (ScanMargin.margin (L i)*log (L i))))
      hb.le hd.1 hd.2
    simpa only [ScanTile.penalty,abs_neg,neg_sq] using h
  filter_upwards [hδ,ScanMargin.margin_positive hL] with i hd hb
  have h := penalty_le (mul_nonneg hA (sqrt_nonneg (ScanMargin.margin (L i)*log (L i))))
    hb.le le_rfl hd.1
  simpa [ScanTile.penalty] using h

theorem translation_cubic {A : ℝ} (hL : Tendsto L l atTop) (hA : 0 ≤ A) :
    Tendsto (fun i => ScanTile.penalty (ScanMargin.margin (L i)) (-delta (L i))
      (A*√(ScanMargin.margin (L i)*log (L i)))) l (𝓝 1) :=
  translation hL hA ((delta_range hL).mono fun _ hi => ⟨hi.1.le,hi.2⟩)

end OracleCount.Penalised.Extreme.Fast.OuterGain
