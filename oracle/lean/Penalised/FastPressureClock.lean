module
public import Penalised.FastPressureSlope
import Mathlib.Tactic

/-! Changes in the Brownian amplitude and in its supporting linear correction, relative to the price displacement. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureClock
open Real MeasureTheory Set Filter Topology MarkedBase PressureSlope
open scoped Classical

variable {F j : ℝ → ℝ} {L p r q x : ℕ → ℝ} {u K : ℝ}

theorem small (hp : Near L p) : Tendsto (fun i => pos (p i)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp hp.large)

theorem scale (hp : Near L p) :
    Tendsto (fun i => √(L i)/√(p i)) atTop (𝓝 1) := by
  have h := hp.ratio.inv₀ one_ne_zero
  simp only [inv_div,inv_one] at h
  have h' := h.sqrt
  rw [sqrt_one] at h'
  refine h'.congr' ?_
  filter_upwards [hp.top.eventually (eventually_ge_atTop 0)] with i hi
  rw [sqrt_div hi]

theorem fraction (p r : ℝ) : |(p-r)/span p r| ≤ 1 := by
  rw [abs_div,abs_of_pos (span_pos p r),div_le_iff₀ (span_pos p r),one_mul]
  unfold span
  linarith

theorem moving_pos (hp : Near L p) (hr : Near L r) :
    Tendsto (fun i => L i*(pos (p i)-pos (r i))/span (p i) (r i)) atTop (𝓝 0) := by
  have h : Tendsto (fun i => √(L i)/√(p i) * (√(L i)/√(r i)) /
      (√(p i)+√(r i))) atTop (𝓝 0) := by
    refine ((scale hp).mul (scale hr)).div_atTop
      (tendsto_atTop_mono (fun i => le_add_of_nonneg_right (sqrt_nonneg (r i))) ?_)
    exact tendsto_sqrt_atTop.comp hp.large
  have hn := h.neg
  rw [neg_zero] at hn
  have ht := zero_bounded hn (v := fun i => (p i-r i)/span (p i) (r i))
    (Eventually.of_forall fun i => fraction _ _)
  refine ht.congr' ?_
  filter_upwards [hp.top.eventually (eventually_gt_atTop 0),hp.one,hr.one] with i hL h₁ h₂
  have hp' := zero_lt_one.trans_le h₁
  have hr' := zero_lt_one.trans_le h₂
  have := span_pos (p i) (r i)
  unfold pos
  field_simp
  rw [sq_sqrt hL.le]
  linear_combination (L i)*(sq_sqrt hp'.le) - (L i)*(sq_sqrt hr'.le)

theorem moving_cost (H : Shape F j) (hp : Near L p) (hr : Near L r) :
    Tendsto (fun i => L i*(F (pos (p i))-F (pos (r i)))/span (p i) (r i))
      atTop (𝓝 0) := by
  obtain ⟨M,_,hm⟩ := H.bounded
  have hz := moving_pos hp hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (zero_bounded hz (v := fun i => j (p i)) (hp.one.mono fun i hi => hm _ hi))
    (zero_bounded hz (v := fun i => j (r i)) (hr.one.mono fun i hi => hm _ hi)) ?_ ?_
  · filter_upwards [hp.one,hr.one,hp.top.eventually (eventually_ge_atTop 0)] with i ha hb hl
    rw [div_mul_eq_mul_div,mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [H.supports _ ha _ hb]) hl) (span_pos _ _).le
  filter_upwards [hp.one,hr.one,hp.top.eventually (eventually_ge_atTop 0)] with i ha hb hl
  rw [div_mul_eq_mul_div,mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith only [H.supports _ hb _ ha]) hl) (span_pos _ _).le

theorem moving_linear (H : Shape F j) (hp : Near L p) (hr : Near L r) (hq : Near L q)
    (hb : ∀ᶠ i in atTop, |q i-p i| ≤ K) :
    Tendsto (fun i => L i*(j (q i)*pos (p i)-j (r i)*pos (r i))/span (p i) (r i))
      atTop (𝓝 0) := by
  obtain ⟨M,_,hm⟩ := H.bounded
  have ht := ((moving H hq hr hb).mul (scale hp)).add (zero_bounded (moving_pos hp hr)
    (v := fun i => j (r i)) (hr.one.mono fun i hi => hm _ hi))
  rw [zero_mul,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hp.top.eventually (eventually_ge_atTop 0)] with i hl
  unfold pos
  simp only [div_eq_mul_inv,one_mul]
  linear_combination (j (q i) - j (r i)) * (span (p i) (r i))⁻¹ * (√(p i))⁻¹ * sq_sqrt hl

end OracleCount.Penalised.Extreme.Fast.PressureClock
