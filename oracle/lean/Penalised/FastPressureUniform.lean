module
public import Penalised.FastPressureTilt
import Mathlib.Tactic

/-! Uniform lower expansion for the cost of a fixed bounded tilt. The quadratic term has coefficient minus one sixth, even for varying spatial weights. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureUniform
open Real MeasureTheory Set Filter Topology MarkedBase PressureSlope PressureClock PressureBase PressureTilt
open scoped Classical

variable {F j : ℝ → ℝ} {L p r q x : ℕ → ℝ} {u K : ℝ}

theorem remainder (H : Shape F j) (hp : Near L p) (hx : Tendsto x atTop (𝓝 u)) :
    Tendsto (fun i => residual F j (L i) (p i) (x i) + (x i)^2/6) atTop (𝓝 0) := by
  have ht := (hx.div_atTop hp.top).const_add 1
  rw [add_zero] at ht
  have hb := tend_root ht
  have hs := ht.sqrt
  rw [sqrt_one] at hs
  have hc : ContinuousAt cubic 1 := by unfold cubic den; fun_prop (disch := norm_num)
  have hn : ContinuousAt (fun y : ℝ × ℝ => PressureTilt.noise y.1 y.2) (1,1) := by
    unfold PressureTilt.noise den
    fun_prop (disch := norm_num)
  have h₁ := hc.tendsto.comp hb
  have h₂ := hn.tendsto.comp (hb.prodMk_nhds hs)
  have hF := (H.cont.tendsto 0).comp (small hp)
  have hq := hp.shift hx
  obtain ⟨M,_,hm⟩ := H.bounded
  have hj := zero_bounded (small hp) (v := fun i => j (moved (L i) (p i) (x i)))
    (hq.one.mono fun _ h => hm _ h)
  have a := ((tend_pref hp).mul (hx.pow 2)).mul ((hF.neg.mul h₁).sub (hj.mul h₂))
  have ha := a.add ((hx.pow 2).div_const 6)
  rw [H.origin,zero_mul,sub_zero,show (1:ℝ)*u^2*(-(3/2)*cubic 1)+u^2/6=0 by
    unfold cubic den; ring] at ha
  refine ha.congr fun i => ?_
  simp only [PressureTilt.residual,Function.comp_apply,mul_comm (pos (p i))]

def line (F j : ℝ → ℝ) (L p r : ℝ) := center F j L r + (p-r)/3

theorem along (H : Shape F j) (hp : Near L p) (hr : Near L r)
    (hx : Tendsto x atTop (𝓝 u)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, x i * line F j (L i) (p i) (r i) - (x i)^2/6 -
      ε*span (p i) (r i) ≤ L i * inc F (L i) (p i) (x i) := by
  let q := fun i => moved (L i) (p i) (x i)
  have hq : Near L q := hp.shift hx
  have hb : ∀ᶠ i in atTop, |q i - p i| ≤ |u|+1 := by
    have h := (hp.ratio.mul hx).abs
    rw [one_mul] at h
    filter_upwards [h.eventually (ge_mem_nhds (lt_add_one _))] with i hi
    rwa [show q i - p i = p i/L i*x i by unfold q moved; ring]
  have hd := (drift H hp hr hq hb).mul hx
  rw [zero_mul] at hd
  have ht := (hx.div_atTop hp.top).const_add 1
  rw [add_zero] at ht
  have he' := neg_lt_zero.mpr (half_pos he)
  filter_upwards [hp.top.eventually (eventually_gt_atTop 0),hp.one,hq.one,
    ht.eventually (lt_mem_nhds zero_lt_one),hd.eventually (lt_mem_nhds he'),
    (remainder H hp hx).eventually (lt_mem_nhds he')] with i hl hp' hq' hx' hs hm
  have hi := estimate H hl hp' hx' hq'
  rw [div_mul_eq_mul_div,lt_div_iff₀ (span_pos _ _)] at hs
  have hspan : 1 ≤ span (p i) (r i) := le_add_of_nonneg_right (abs_nonneg _)
  unfold line
  unfold q at hs
  linarith only [hi,hs,hm,le_mul_of_one_le_right he.le hspan]

theorem uniform (H : Shape F j) (hp : Near L p) (hr : Near L r)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ Icc (-K) K, y * line F j (L i) (p i) (r i) - y^2/6 -
      ε*span (p i) (r i) ≤ L i * inc F (L i) (p i) y := by
  by_contra bad
  obtain ⟨k,hk,hb⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  push Not at hb
  choose y hy hy' using hb
  obtain ⟨a,_,m,hm,ha⟩ := isCompact_Icc.tendsto_subseq hy
  have ht := hk.tendsto_atTop.comp hm.tendsto_atTop
  have hp' : Near (L ∘ k ∘ m) (p ∘ k ∘ m) := ⟨hp.top.comp ht,hp.ratio.comp ht⟩
  have hr' : Near (L ∘ k ∘ m) (r ∘ k ∘ m) := ⟨hr.top.comp ht,hr.ratio.comp ht⟩
  obtain ⟨i,hi⟩ := (along H hp' hr' ha he).exists
  exact (hy' (m i)).not_ge hi

end OracleCount.Penalised.Extreme.Fast.PressureUniform
