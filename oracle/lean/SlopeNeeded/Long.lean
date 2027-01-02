module

public import SlopeNeeded.Fit
public import H1Counts.Scale
import Mathlib.Tactic

/-! # Long bins

A bin that covers a quiet stretch of the path can be cut in two with a gain that is at least
proportional to the length of the bin. The argument is that of `Near.force` in `H1Counts`. -/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.SlopeNeeded
open NoUniform FrequencyRule
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {l t r x y T c H L q lo hi a A B : ℝ}

private theorem chord_error (s : Spot f lo hi A B) (hf : Continuous f) (hT : 0 < T)
    (hA : A ≤ l) (hlt : l < t) (htr : t < r) (hB : r ≤ B)
    (hz : ∀ x ∈ Icc A B, |discr f X T x - c| ≤ H + |T*prim f x - T*prim f t|) :
    T^2*|fittedCDF X l r t - leftCDF X t - chordDev f l t r| ≤
      2*H + 2*hi*(T*((t-l)*(r-t)))/(r-l) := by
  have ha := sub_pos.mpr hlt
  have hb := sub_pos.mpr htr
  have hw := sub_pos.mpr (hlt.trans htr)
  have h1 := hz l ⟨hA, by linarith⟩
  have h2 := hz r ⟨by linarith, hB⟩
  have h3 := hz t ⟨by linarith, by linarith⟩
  rw [sub_self, abs_zero, add_zero] at h3
  have t1 := s.time hf hT.le hA hlt.le (by linarith)
  have t2 := s.time hf hT.le (by linarith) htr.le hB
  have p1 : 0 ≤ lo*(T*(t-l)) := by have := s.pos; positivity
  have p2 : 0 ≤ lo*(T*(r-t)) := by have := s.pos; positivity
  rw [abs_sub_comm (T*prim f l), abs_of_nonneg (p1.trans t1.1)] at h1
  rw [abs_of_nonneg (p2.trans t2.1)] at h2
  have he : T^2*(fittedCDF X l r t - leftCDF X t - chordDev f l t r) =
      ((r-t)*(discr f X T l - c) + (t-l)*(discr f X T r - c))/(r-l) - (discr f X T t - c) := by
    unfold fittedCDF chordDev sampleHeight discr
    rw [sampleMass_eq X (hlt.trans htr).le]
    field_simp
    ring
  rw [← abs_of_nonneg (sq_nonneg T), ← abs_mul, he]
  refine (abs_sub _ _).trans ?_
  have h4 : |((r-t)*(discr f X T l - c) + (t-l)*(discr f X T r - c))/(r-l)| ≤
      H + 2*hi*(T*((t-l)*(r-t)))/(r-l) := by
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    have h5 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right t1.2 H)) hb.le
    have h6 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right t2.2 H)) ha.le
    have h7 : (H + 2*hi*(T*((t-l)*(r-t)))/(r-l))*(r-l) = H*(r-l) + 2*hi*(T*((t-l)*(r-t))) := by
      field_simp
    rw [h7]
    linarith
  linarith

/-- **A long bin.** The gain of a cut is at least proportional to the length of the bin. -/
theorem long_gain (hD : Dens f g) (s : Spot f lo hi A B) (w : Wide a hi H L) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hAl : A ≤ l) (hlr : l < r) (hrB : r ≤ B) (hleft : T*prim f l ≤ q)
    (hright : q+2*L ≤ T*prim f r) (hsl : NearSlope g a l r)
    (hz : ∀ x ∈ Icc A B, |discr f X T x - c| ≤ H + |T*prim f x - (q+L)|) :
    ∃ x, l < x ∧ x < r ∧ 8*hi^2*(T*(r-l)) ≤
      n*(binLossOf f X l r - binLossOf f X l x - binLossOf f X x r) := by
  have hL := w.one
  obtain ⟨x, hx, hxt⟩ := time_onto (T := T) (t := q+L) hD.cont hlr.le ⟨by linarith, by linarith⟩
  have hlx' : l < x := hx.1.lt_of_ne fun e => by rw [e] at hleft; linarith
  have hxr : x < r := hx.2.lt_of_ne fun e => by rw [← e] at hright; linarith
  have ha := sub_pos.mpr hlx'
  have hb := sub_pos.mpr hxr
  have hw := sub_pos.mpr hlr
  have hhi := s.hi_pos
  have t1 := (s.time hD.cont hT.le hAl hx.1 (by linarith)).2
  have t2 := (s.time hD.cont hT.le (by linarith) hxr.le hrB).2
  have a1 : L ≤ hi*(T*(x-l)) := by linarith
  have a2 : L ≤ hi*(T*(r-x)) := by linarith
  have hw2 : 2*L ≤ hi*(T*(r-l)) := by linarith
  have hP : L^2 ≤ hi^2*(T^2*((x-l)*(r-x))) := by
    have := mul_le_mul a1 a2 (by linarith) (by positivity)
    nlinarith
  have hap := abs_pos.mpr w.slope
  have hch := chord_error (H := H) (c := c) s hD.cont hT hAl hlx' hxr hrB
    (fun y hy => by rw [hxt]; exact hz y hy)
  have hsmall : |fittedCDF X l r x - leftCDF X x - chordDev f l x r| ≤
      |a| * ((x-l)*(r-x))/8 := by
    refine le_of_mul_le_mul_left (hch.trans ?_) (by positivity : 0 < T^2)
    set Q := (x-l)*(r-x)
    have hQ : 0 < Q := mul_pos ha hb
    have b1 : 2*H ≤ T^2*(|a| * Q)/16 := by
      have h1 := mul_le_mul_of_nonneg_left hP hap.le
      have h2 := w.second
      have : 32*H*hi^2 ≤ (|a| * (T^2*Q))*hi^2 := by linarith
      have := le_of_mul_le_mul_right this (by positivity)
      linarith
    have b2 : 2*hi*(T*Q)/(r-l) ≤ T^2*(|a| * Q)/16 := by
      rw [div_le_iff₀ hw]
      have h1 := w.first
      have h2 := mul_le_mul_of_nonneg_left hw2 hap.le
      have h3 : 32*hi*hi ≤ (|a| * (T*(r-l)))*hi := by nlinarith
      have h4 := le_of_mul_le_mul_right h3 hhi
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_pos hT hQ).le
      nlinarith
    linarith
  refine ⟨x, hlx', hxr, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hD.gain_large hsl hlx' hxr hsmall) (Nat.cast_nonneg n))
  have c2 := pow_le_pow_left₀ (by positivity) w.first 2
  rw [mul_pow, mul_pow, sq_abs] at c2
  have c3 : 256*(hi^2)^2 ≤ a^2*(hi^2*(T^2*((x-l)*(r-x)))) := by
    linarith [mul_le_mul_of_nonneg_left hP (sq_nonneg a)]
  have c4 : 256*hi^2 ≤ a^2*(T^2*((x-l)*(r-x))) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < hi^2 by positivity)
    linarith
  have c5 := mul_le_mul_of_nonneg_right c4 (show 0 ≤ T*(r-l) by positivity)
  rw [hn]
  linarith

end OracleCount.SlopeNeeded
