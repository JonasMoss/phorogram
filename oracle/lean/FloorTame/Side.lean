import PrunedTree.PlaceCut
import TameRisk.Shape.Main

/-! # A side of a pole with finite J

Let y be the distance from p. If y f⁴ is monotone near a pole p and J(f) is finite, then y f⁴ log³(1/y) is bounded
near p. The reason is that f|f'| is about f²/y there, so J contains ∫ (y f⁴)^(1/3) dy/y. -/

open MeasureTheory Set Filter FirstOrder TameBins
open scoped Topology
noncomputable section
namespace OracleCount.PrunedTree.FloorTame
open TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk Fixed

variable {f : ℝ → ℝ} {s : Bool} {p r k K C y : ℝ}

/-- The quantity y f⁴. -/
def quart (f : ℝ → ℝ) (s : Bool) (p y : ℝ) : ℝ := y * f (pt s p y)^4

/-- A mild side. -/
theorem mild_log (h : Mild f s p r K) (h0 : ∀ x, 0 ≤ f x) (hy : y ∈ Ioo 0 r) (hy1 : y < 1) :
    quart f s p y * Real.log (1/y)^3 ≤ K^4*15^3 := by
  have hy0 := hy.1
  have h1 := (h y hy).2.1
  have h2 : 0 ≤ Real.log (1/y) := Real.log_nonneg (by rw [le_div_iff₀ hy0]; linarith)
  have h3 := Real.log_le_rpow_div (x := 1/y) (by positivity) (show (0:ℝ) < 1/15 by norm_num)
  have e1 : (K*y^(-(1/5):ℝ))^4 = K^4*y^(-(4/5):ℝ) := by rw [mul_pow, ← Real.rpow_mul_natCast hy0.le]; norm_num
  have e2 : ((1/y)^(1/15:ℝ)/(1/15))^3 = 15^3*y^(-(1/5):ℝ) := by
    rw [div_pow, ← Real.rpow_mul_natCast (by positivity), one_div, Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le]
    norm_num; ring
  have e3 : y*y^(-(4/5):ℝ)*y^(-(1/5):ℝ) = 1 := by
    nth_rewrite 1 [← Real.rpow_one y]
    rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]; norm_num
  have hF := h0 (pt s p y)
  calc quart f s p y * Real.log (1/y)^3 ≤ (y*(K*y^(-(1/5):ℝ))^4)*((1/y)^(1/15:ℝ)/(1/15))^3 := by
        rw [quart]; gcongr
    _ = K^4*15^3*(y*y^(-(4/5):ℝ)*y^(-(1/5):ℝ)) := by rw [e1, e2]; ring
    _ = _ := by rw [e3, mul_one]

/-- The rate at a pole. -/
theorem rate_ge (h : PoleAt f s p r k) (hy : y ∈ Ioo 0 r) :
    k*(quart f s p y^(1/3:ℝ)*y⁻¹) ≤ TameRisk.rate f (pt s p y) := by
  have hk := h.kpos
  have hy0 := hy.1
  have hF := h.fpos y hy
  set F := f (pt s p y) with hFd
  have h1 : k*(F^2/y) ≤ F*|deriv f (pt s p y)| := by
    rw [mul_div_assoc', div_le_iff₀ hy0]
    nlinarith [mul_le_mul_of_nonneg_left (h.slope y hy).1 hF.le]
  have hq : 0 ≤ quart f s p y := by rw [quart]; positivity
  have e : (quart f s p y^(1/3:ℝ))^3 = y*F^4 := by rw [← Real.rpow_mul_natCast hq]; norm_num [quart, hFd]
  refine Good.le_two_thirds (by positivity) (mul_nonneg hF.le (abs_nonneg _)) ?_
  calc (k*(quart f s p y^(1/3:ℝ)*y⁻¹))^3 = k^3*(y*F^4)*(y⁻¹)^3 := by rw [mul_pow, mul_pow, e]; ring
    _ = k*(k*(F^2/y))^2 := by field_simp
    _ ≤ 1*(k*(F^2/y))^2 := by gcongr; exact h.kone
    _ ≤ _ := by rw [one_mul]; gcongr

/-- **A pole with finite J.** -/
theorem pole_log (h : PoleAt f s p r k) (hS : SDens f) (hJ : Integrable (TameRisk.rate f) unitVol)
    (hm : Mono (quart f s p) (Ioo 0 r)) :
    ∃ C, ∀ᶠ y in 𝓝[>] (0:ℝ), quart f s p y * Real.log (1/y)^3 ≤ C := by
  have hk := h.kpos
  have hr := h.pos
  have hr1 : r ≤ 1 := by
    have h1 : rgt s p 0 r - lft s p 0 r = r - 0 := rgt_sub_lft
    linarith [h.left, h.right]
  have q0 {y} (hy : y ∈ Ioo 0 r) : 0 < quart f s p y := mul_pos hy.1 (pow_pos (h.fpos y hy) 4)
  have hGi (a b : ℝ) : IntervalIntegrable ((Ioc (0:ℝ) 1).indicator (TameRisk.rate f)) volume a b :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr hJ).intervalIntegrable
  set w : ℝ → ℝ := fun y => (Ioc (0:ℝ) 1).indicator (TameRisk.rate f) (pt s p y) with hw
  have hwi : IntervalIntegrable w volume 0 r := side_integrable' (s := s) (p := p) hGi
  have hw0 (y) : 0 ≤ w y := indicator_nonneg (fun _ _ => rate_nonneg' hS.nonneg _) _
  have hwe {y} (hy : y ∈ Ioo 0 r) : w y = TameRisk.rate f (pt s p y) := by
    have h3 : pt s p y ∈ Ioo (lft s p 0 r) (rgt s p 0 r) := pt_mem.mpr hy
    exact indicator_of_mem (show pt s p y ∈ Ioc (0:ℝ) 1 from ⟨h.left.trans_lt h3.1, h3.2.le.trans h.right⟩) _
  set I := ∫ y in (0:ℝ)..r, w y with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg_of_forall hr.le hw0
  -- a part of J
  have key {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < r) (hc : ∀ y ∈ Ioo a b, c ≤ quart f s p y^(1/3:ℝ)) :
      k*(c*Real.log (b/a)) ≤ I := by
    have hb0 := ha.trans_le hab
    have h0 : (0:ℝ) ∉ uIcc a b := by rw [uIcc_of_le hab]; exact fun h => by linarith [h.1]
    calc k*(c*Real.log (b/a)) = ∫ y in a..b, k*(c*y⁻¹) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_inv h0]
      _ ≤ ∫ y in a..b, w y := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo hab ?_ (hwi.mono_set ?_) fun y hy => ?_
          · exact ((intervalIntegral.intervalIntegrable_inv (fun y hy => fun e => h0 (e ▸ hy)) continuousOn_id).const_mul c).const_mul k
          · rw [uIcc_of_le hab, uIcc_of_le hr.le]; exact Icc_subset_Icc ha.le hb.le
          · have my : y ∈ Ioo 0 r := ⟨ha.trans hy.1, hy.2.trans hb⟩
            have hy0 := my.1
            rw [hwe my]
            refine le_trans ?_ (rate_ge h my)
            gcongr; exact hc y hy
      _ ≤ I := intervalIntegral.integral_mono_interval ha.le hab hb.le (ae_of_all _ hw0) hwi
  rcases hm with hm | hm
  · refine ⟨(2*I/k)^3, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show 0 < r^2 by positivity)] with y hy
    have hy0 := hy.1
    have hy1 : y < 1 := hy.2.trans_le (by nlinarith)
    have s1 : √y < r := (Real.sqrt_lt' hr).mpr hy.2
    have s2 : y ≤ √y := Real.le_sqrt_of_sq_le (by nlinarith)
    have my : y ∈ Ioo 0 r := ⟨hy0, s2.trans_lt s1⟩
    have h1 := key (c := quart f s p y^(1/3:ℝ)) hy0 s2 s1 fun z hz =>
      Real.rpow_le_rpow (q0 my).le (hm my ⟨hy0.trans hz.1, hz.2.trans s1⟩ hz.1.le) (by norm_num)
    have e1 : Real.log (√y/y) = Real.log (1/y)/2 := by
      rw [Real.log_div (by positivity) hy0.ne', Real.log_sqrt hy0.le, one_div, Real.log_inv]; ring
    have hl : 0 ≤ Real.log (1/y) := Real.log_nonneg (by rw [le_div_iff₀ hy0]; linarith)
    have e2 : (quart f s p y^(1/3:ℝ))^3 = quart f s p y := by rw [← Real.rpow_mul_natCast (q0 my).le]; norm_num
    have h2 : quart f s p y^(1/3:ℝ)*Real.log (1/y) ≤ 2*I/k := by
      rw [le_div_iff₀ hk]; rw [e1] at h1; linarith
    have hq := q0 my
    calc _ = (quart f s p y^(1/3:ℝ)*Real.log (1/y))^3 := by rw [mul_pow, e2]
      _ ≤ _ := by gcongr
  · exfalso
    have mb : r/2 ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
    set c := quart f s p (r/2)^(1/3:ℝ) with hc
    have hc0 : 0 < c := Real.rpow_pos_of_pos (q0 mb) _
    set a := r/2*Real.exp (-((I+1)/(k*c))) with ha
    have ha0 : 0 < a := by positivity
    have hab : a ≤ r/2 := by
      have : Real.exp (-((I+1)/(k*c))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      exact mul_le_of_le_one_right (by linarith) this
    have h1 := key (c := c) ha0 hab mb.2 fun z hz =>
      Real.rpow_le_rpow (q0 mb).le (hm ⟨ha0.trans hz.1, hz.2.trans mb.2⟩ mb hz.2.le) (by norm_num)
    have e : Real.log (r/2/a) = (I+1)/(k*c) := by
      have : r/2/a = Real.exp ((I+1)/(k*c)) := by rw [ha, Real.exp_neg]; field_simp
      rw [this, Real.log_exp]
    rw [e] at h1
    have : k*(c*((I+1)/(k*c))) = I+1 := by field_simp
    linarith

/-- y f⁴ is monotone near each place. -/
def Turns (f : ℝ → ℝ) (E : Finset ℝ) : Prop := ∀ p ∈ E, ∀ s, ∀ R, 0 < R → 0 ≤ lft s p 0 R → rgt s p 0 R ≤ 1 →
  ∃ r > 0, Mono (quart f s p) (Ioo 0 r)

universe u v
variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]

/-- It is for a definable f. -/
theorem turns_tame (hL : OMinimal L) (hf : DefinableFun L f) (E : Finset ℝ) : Turns (cut f) E := by
  intro p _ s R hR h0 h1
  have hf := hf.dfun
  have hp : DFun L (pt s p) := by
    cases s
    · change DFun L fun y : ℝ => p-y
      definable
    · change DFun L fun y : ℝ => p+y
      definable
  have hF : DFun L fun y => f (pt s p y) := hf.comp hp
  have hQ : DFun L (quart f s p) := by
    change DFun L fun y => y * f (pt s p y)^4
    definable
  obtain ⟨Z, hZ⟩ := Shape.mono_pieces hL hQ
  obtain ⟨r, hr, hrR, hj⟩ := free_near Z true 0 hR
  have hj : Disjoint (Ioo 0 r) (Z : Set ℝ) := by simpa [lft, rgt] using hj
  have e {y} (hy : y ∈ Ioo 0 r) : quart (cut f) s p y = quart f s p y := by
    have h3 : pt s p y ∈ Ioo (lft s p 0 R) (rgt s p 0 R) := pt_mem.mpr ⟨hy.1, hy.2.trans_le hrR⟩
    rw [quart, quart, cut_eq ⟨h0.trans_lt h3.1, h3.2.le.trans h1⟩]
  refine ⟨r, hr, (hZ 0 r hj).2.imp (fun h x hx y hy hxy => ?_) fun h x hx y hy hxy => ?_⟩
  · rw [e hx, e hy]; exact h hx hy hxy
  · rw [e hx, e hy]; exact h hx hy hxy

end OracleCount.PrunedTree.FloorTame
