module

public import RegularSecond.Continuous.NearPoint
public import RegularSecond.Continuous.NearSample

/-! # Near noise on the n⁻² mesh

The comparison holds for every adjacent pair at once. It uses
sample separation, an exponential bound on the mesh counts,
and the small total volume of the strips swept by the edges. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open Upper LineFormula LineGap

variable {Ω : Set ℝ} {B : Set (ℝ × ℝ)} {f v : ℝ → ℝ} {κ u : ℝ} {n : ℕ}

namespace Rounding

theorem width_of_allowed (hu : 100 ≤ u) (hn : (n:ℝ)^(1/3:ℝ) = u^40)
    (hl : 0 < log n) (hl' : log n ≤ u) {h : ℝ} (hh : 0 < h) (ha : allowed n h) :
    Width u h := by
  have hu0 : 0 < u := by linarith
  obtain ⟨h1,h2⟩ := ha
  rw [hn,div_le_div_iff₀ hl hh] at h1
  rw [hn] at h2
  refine ⟨hh,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ hu0
    linarith
  · rw [pow_succ]
    exact h2.trans (mul_le_mul_of_nonneg_left hl' (by positivity))

theorem width_of_window (hu : 100 ≤ u) (hn : (n:ℝ)^(1/3:ℝ) = u^40)
    (hk : 0 < κ) (hk' : 1/κ ≤ u) {h : ℝ}
    (hl : κ / (n:ℝ)^(1/3:ℝ) ≤ h) (hr : h ≤ 1/κ / (n:ℝ)^(1/3:ℝ)) :
    Width u h := by
  have hu0 : 0 < u := by linarith
  rw [hn] at hl hr
  have h0 : 0 < h := lt_of_lt_of_le (by positivity) hl
  refine ⟨h0,hr.trans ?_,?_⟩
  · exact (div_le_div_of_nonneg_right hk' (by positivity)).trans_eq (by field_simp)
  · calc 1/h ≤ 1 / (κ/u^40) := by gcongr
      _ = 1/κ * u^40 := by field_simp
      _ ≤ u * u^40 := by gcongr
      _ = _ := by ring

theorem phase {H : ℝ × ℝ} (hH : H ∈ mesh B n) : |H.2/H.1| ≤ 1 := by
  obtain ⟨_,_,k,_,hk,_,he⟩ := hH.1
  rw [he,abs_of_nonneg (by positivity)]
  exact (div_le_one (lt_of_le_of_lt (Nat.cast_nonneg _) hk)).mpr hk.le

theorem radius (hu : 100 ≤ u) (he : u = (n:ℝ)^(1/120:ℝ)) (hn1 : 1 ≤ (n:ℝ)) :
    (⌈(n:ℝ)^(1/300:ℝ)⌉₊ : ℝ) ≤ u := by
  have h1 : (n:ℝ)^(1/300:ℝ) ≤ √u := by
    rw [he,sqrt_eq_rpow,← rpow_mul n.cast_nonneg]
    exact rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)^(1/300:ℝ) by positivity)
  have h3 : √u ≤ u - 1 := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  linarith

end Rounding
open Rounding

/-- With probability tending to one, rounding changes the integrated
near deficit by at most n^(-7/8), simultaneously over all adjacent grids. -/
theorem near_probability (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
    (hB : Mesh.continuousFamily Ω B) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ G H : ℝ × ℝ,
      H ∈ mesh B n ∧ adjacent n G H ∧ κ / (n:ℝ)^(1/3:ℝ) ≤ G.1 ∧
      G.1 ≤ 1/κ / (n:ℝ)^(1/3:ℝ) ∧ (n:ℝ)^(-(7/8):ℝ) <
      |(∑ i ∈ mid ⌈(n:ℝ)^(1/300:ℝ)⌉₊, ∫ x in piece i, dens f G.1 G.2 X x) -
       (∑ i ∈ mid ⌈(n:ℝ)^(1/300:ℝ)⌉₊, ∫ x in piece i, dens f H.1 H.2 X x)|})
      atTop (𝓝 0) := by
  let F := 1 + √(∫ t, v t ^ 2)
  have hF : ∀ x, f x ≤ F := LineH1.le_bound hΩ hf
  have hF0 : 0 ≤ F := by unfold F;positivity
  have hw := LineH1.weak hΩ hf
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/120:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => 2 * F / ((n:ℝ)^(1/120:ℝ))^20) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp ht)
  have h2 : Tendsto (fun n : ℕ => 2 / (n:ℝ)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  have hz := (ENNReal.tendsto_ofReal h1).add (ENNReal.tendsto_ofReal h2)
  simp only [ENNReal.ofReal_zero,zero_add] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [ht.eventually_ge_atTop 100,ht.eventually_ge_atTop F,
    ht.eventually_ge_atTop (1/κ),eventually_gt_atTop 1,
    Noise.log_pow_le 1 10 (show (0:ℝ) < 1/120 by norm_num),mesh_list hB]
    with n hu hF' hk hn hl ⟨S,hS,hc⟩
  set u := (n:ℝ)^(1/120:ℝ) with hud
  have hu0 : 0 < u := by linarith
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hlog := log_pos hn'
  rw [pow_one] at hl
  have hnu : (n:ℝ) = u^120 := by
    rw [hud,← rpow_natCast,← rpow_mul n.cast_nonneg];norm_num
  have hpow : (n:ℝ)^(1/3:ℝ) = u^40 := by
    rw [hud,← rpow_natCast,← rpow_mul n.cast_nonneg];norm_num
  have hrate : (n:ℝ)^(-(7/8):ℝ) = 1/u^105 := by
    rw [hud,rpow_neg n.cast_nonneg,← rpow_natCast,← rpow_mul n.cast_nonneg];norm_num
  have hH (H : ℝ × ℝ) (h : H ∈ S) : Width u H.1 := by
    have ha : H ∈ mesh B n := hS ▸ (show H ∈ (↑S : Set (ℝ × ℝ)) from h)
    exact width_of_allowed hu hpow hlog (by linarith) (fits_of_mem hB.mem (sub B n ha)).1 ha.2
  have hb := list_rare hw hu hnu hl (fun y => (hF y).trans hF') hc hH
  have ha := not_apart_le (n := n) (law1_prob hw) hF hF0 (1/u^260)
  rw [show (n:ℝ)^2 * (2*F*(1/u^260)) = 2*F/u^20 by rw [hnu];field_simp] at ha
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add ha hb))
  rintro X ⟨G,H,hmesh,hadj,hw1,hw2,hbad⟩
  by_cases hx : Apart (1/u^260) X
  · right
    by_contra h
    simp only [mem_ofPred_eq,not_exists,not_and,not_lt] at h
    have hH' : H ∈ S := by
      change H ∈ (↑S : Set (ℝ × ℝ));rwa [hS]
    have hG := width_of_window hu hpow hκ hk hw1 hw2
    have good := mid_close hw hu hnu (by omega) (radius hu hud hn'.le)
      (fun y => (hF y).trans hF') hG (hH H hH') (Rounding.phase hmesh) hadj hx (h H hH')
    exact hbad.not_ge (good.trans_eq hrate.symm)
  · exact .inl hx

end OracleCount.RegularSecond.Continuous
