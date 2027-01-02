module
public import Penalised.FastEstimator
import Mathlib.Tactic

/-! The Bregman divergence of a power, compared with squared differences. The bounds hold
for all nonnegative heights, so they apply where the density vanishes. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology
open Penalised.Extreme.Fast.Bias

variable {a x y u g k θ H t m U ε : ℝ}

/-- The divergence of the power a between heights x and y. -/
abbrev dev (a x y : ℝ) := Penalised.Extreme.Fast.Bias.residual (phi a) (psi a) x y

theorem dev_self (a x : ℝ) : dev a x x = 0 := by simp [Penalised.Extreme.Fast.Bias.residual]

/-- The constant in the lower bound for the divergence. -/
def devC (a : ℝ) : ℝ := (2:ℝ)^(-a)/2

theorem devC_pos (a : ℝ) : 0 < devC a := by unfold devC; positivity

private theorem dev_lower_pos (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    devC a * (x+y)^(a-1) * (x-y)^2 ≤ dev a x y := by
  rcases le_total a 1 with h|h
  · refine le_trans ?_ (curvature ha hx hy (k := (x+y)^(a-1)) ?_)
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      refine mul_le_of_le_one_left (by positivity) ?_
      unfold devC
      have : (2:ℝ)^(-a) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      linarith
    · intro z hz
      have hz0 : 0 < z := (lt_min hx hy).trans_le hz.1
      refine rpow_le_rpow_of_nonpos hz0 (hz.2.trans ?_) (by linarith)
      exact max_le (by linarith) (by linarith)
  have hmon : MonotoneOn (psi a) (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun z hz => (psi_deriv ha hz).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun z hz => (psi_deriv ha hz).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro z hz
      rw [(psi_deriv ha hz).deriv]
      have : (0:ℝ) < z := hz
      positivity
  let v := (x+y)/2
  have hv : 0 < v := by unfold v; positivity
  have hkey : devC a * (x+y)^(a-1) = v^(a-1)/4 := by
    unfold devC v
    rw [div_rpow (by positivity) (by norm_num),rpow_sub (by norm_num : (0:ℝ) < 2),
      rpow_neg (by norm_num),rpow_one]
    field_simp
    norm_num
  have h3 : dev a x y = dev a x v + dev a v y + (psi a v - psi a y)*(x-v) := by
    unfold dev Penalised.Extreme.Fast.Bias.residual; ring
  rw [hkey,h3]
  have hsq : v^(a-1)*(x-v)^2 = v^(a-1)/4*(x-y)^2 := by unfold v; ring
  have hsq' : v^(a-1)*(v-y)^2 = v^(a-1)/4*(x-y)^2 := by unfold v; ring
  have h0 (z z' : ℝ) (hz : 0 < z) (hz' : 0 < z') : 0 ≤ dev a z z' := by
    have := curvature ha hz hz' (k := 0) (fun s hs =>
      (rpow_nonneg ((lt_min hz hz').trans_le hs.1).le _))
    simpa using this
  rcases le_total y x with hyx|hyx
  · have h1 := curvature ha hx hv (k := v^(a-1)) (fun s hs => by
      refine rpow_le_rpow hv.le ?_ (by linarith)
      refine le_trans ?_ hs.1
      exact le_min (by unfold v; linarith) le_rfl)
    have h2 := mul_nonneg (sub_nonneg.mpr (hmon hy hv (by unfold v; linarith)))
      (show 0 ≤ x-v by unfold v; linarith)
    linarith [h0 v y hv hy]
  · have h1 := curvature ha hv hy (k := v^(a-1)) (fun s hs => by
      refine rpow_le_rpow hv.le ?_ (by linarith)
      refine le_trans ?_ hs.1
      exact le_min le_rfl (by unfold v; linarith))
    have h2 := mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (hmon hv hy (by unfold v; linarith)))
      (show x-v ≤ 0 by unfold v; linarith)
    linarith [h0 x v hx hv]

theorem dev_lower (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 < y) :
    devC a * (x+y)^(a-1) * (x-y)^2 ≤ dev a x y := by
  have hc : ContinuousAt (fun z => dev a z y - devC a * (z+y)^(a-1) * (z-y)^2) x := by
    have h1 : ContinuousAt (fun z => (z+y)^(a-1)) x :=
      (continuousAt_id.add continuousAt_const).rpow_const (Or.inl (by simp; positivity))
    have h2 : ContinuousAt (fun z => dev a z y) x := by
      unfold dev Penalised.Extreme.Fast.Bias.residual
      have := phi_cont ha
      fun_prop
    exact h2.sub ((continuousAt_const.mul h1).mul (by fun_prop))
  have h := ge_of_tendsto (b := 0) (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi x))) (by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact sub_nonneg.mpr (dev_lower_pos ha (hx.trans_lt hz) hy))
  exact sub_nonneg.mp h

theorem dev_nonneg (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y = 0 → x = 0) :
    0 ≤ dev a x y := by
  rcases hy.eq_or_lt with h'|h'
  · rw [← h',h h'.symm,dev_self]
  · exact le_trans (by have := devC_pos a; positivity) (dev_lower ha hx h')

/-- Powers at most one: the weight is a power of the height bound. -/
theorem gain_low (ha : 0 ≤ a) (ha1 : a ≤ 1) (hu : 0 ≤ u) (hg : 0 ≤ g) (h : g = 0 → u = 0)
    (hH : 0 < H) (hu' : u ≤ H) (hg' : g ≤ H) (hθ : 0 ≤ θ) :
    devC a*(u-g)^2 - θ*(2*H) ≤ (2*H)^(1-a)*(dev a u g - θ*u^a) := by
  have hp : (2*H)^(1-a)*u^a ≤ 2*H := by
    calc
      _ ≤ (2*H)^(1-a)*(2*H)^a := by gcongr; linarith
      _ = _ := by rw [← rpow_add (by positivity)]; simp
  have hd : devC a*(u-g)^2 ≤ (2*H)^(1-a)*dev a u g := by
    rcases hg.eq_or_lt with h'|h'
    · rw [← h',h h'.symm,dev_self]; simp
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (dev_lower ha hu h') (by positivity))
    have hh : 1 ≤ (2*H)^(1-a)*(u+g)^(a-1) := by
      have : (2*H)^(a-1) ≤ (u+g)^(a-1) :=
        rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      calc
        (1:ℝ) = (2*H)^(1-a)*(2*H)^(a-1) := by rw [← rpow_add (by positivity)]; simp
        _ ≤ _ := by gcongr
    have := mul_le_mul_of_nonneg_left hh (mul_nonneg (devC_pos a).le (sq_nonneg (u-g)))
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hp hθ]

/-- Powers at least one: the weight is a power of the parent height, cut off at t. Only
heights with sum at least t are controlled. -/
theorem gain_high (ha1 : 1 ≤ a) (hu : 0 ≤ u) (hg : 0 ≤ g) (h : g = 0 → u = 0)
    (ht : 0 < t) (hθ : 0 ≤ θ) (hθ' : 8*θ/devC a ≤ t) :
    devC a/2*(if t ≤ u+g then (u-g)^2 else 0) - θ*((2:ℝ)^a*g + 8*θ/devC a) ≤
      (max g t)^(1-a)*(dev a u g - θ*u^a) := by
  have ha : 0 ≤ a := by linarith
  have hk := devC_pos a
  let s := 8*θ/devC a
  have hs : 0 ≤ s := by unfold s; positivity
  have hks : devC a*s = 8*θ := by unfold s; field_simp
  let T := max g t
  have hT : 0 < T := ht.trans_le (le_max_right _ _)
  have hω : 0 < T^(1-a) := by positivity
  have hsT : s ≤ T := le_trans hθ' (le_max_right _ _)
  have hlow (z : ℝ) (hz : 0 ≤ z) (hzT : z ≤ T) : T^(1-a)*z^a ≤ z := by
    rcases hz.eq_or_lt with h'|h'
    · rw [← h',zero_rpow (by linarith)]; simp
    calc
      _ = T^(1-a)*z^(a-1)*z := by rw [mul_assoc,← rpow_add_one h'.ne']; simp
      _ ≤ T^(1-a)*T^(a-1)*z := by gcongr
      _ = z := by rw [← rpow_add hT]; simp
  have hB : dev a u g ≥ devC a*(u+g)^(a-1)*(u-g)^2 := by
    rcases hg.eq_or_lt with h'|h'
    · rw [← h',h h'.symm,dev_self]; simp
    exact dev_lower ha hu h'
  have hq : 0 ≤ (u+g)^(a-1)*(u-g)^2 := by positivity
  have hpow : θ*u^a ≤ devC a/2*((u+g)^(a-1)*(u-g)^2) + θ*((2*g)^a+s^a) := by
    rcases le_total u (2*g) with h1|h1
    · have : u^a ≤ (2*g)^a := rpow_le_rpow hu h1 ha
      have h2 : 0 ≤ s^a := by positivity
      nlinarith [mul_nonneg hk.le hq,mul_le_mul_of_nonneg_left (this.trans (le_add_of_nonneg_right h2)) hθ]
    rcases le_total u s with h2|h2
    · have : u^a ≤ s^a := rpow_le_rpow hu h2 ha
      have h2 : 0 ≤ (2*g)^a := by positivity
      nlinarith [mul_nonneg hk.le hq,mul_le_mul_of_nonneg_left (this.trans (le_add_of_nonneg_left h2)) hθ]
    rcases hu.eq_or_lt with h3|h3
    · have h0 : u^a = 0 := by rw [← h3]; exact zero_rpow (by linarith)
      rw [h0]
      have : 0 ≤ θ*((2*g)^a+s^a) := by positivity
      linarith [mul_nonneg hk.le hq]
    have e1 : u^(a-1) ≤ (u+g)^(a-1) := rpow_le_rpow hu (by linarith) (by linarith)
    have e2 : u^2/4 ≤ (u-g)^2 := by nlinarith
    have e3 : u^(a-1)*(u^2/4) ≤ (u+g)^(a-1)*(u-g)^2 := by gcongr
    have e4 : θ*u^a ≤ devC a/2*(u^(a-1)*(u^2/4)) := by
      have : u^a = u^(a-1)*u := by rw [← rpow_add_one h3.ne']; simp
      rw [this]
      have h5 : θ*u ≤ devC a/2*(u^2/4) := by
        have := mul_le_mul_of_nonneg_left h2 hk.le
        rw [hks] at this
        nlinarith
      have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ u^(a-1))
      linarith
    have h4 : 0 ≤ θ*((2*g)^a+s^a) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ devC a/2)]
  have h1 : T^(1-a)*(θ*((2*g)^a+s^a)) ≤ θ*((2:ℝ)^a*g+s) := by
    rw [mul_rpow (by norm_num) hg]
    have p1 := mul_le_mul_of_nonneg_left (hlow g hg (le_max_left _ _)) (by positivity : 0 ≤ (2:ℝ)^a)
    have p2 := mul_le_mul_of_nonneg_left (add_le_add p1 (hlow s hs hsT)) hθ
    linarith
  have h2 : (if t ≤ u+g then (u-g)^2 else 0) ≤ T^(1-a)*((u+g)^(a-1)*(u-g)^2) := by
    split_ifs with hc
    · have : 1 ≤ T^(1-a)*(u+g)^(a-1) := by
        calc
          (1:ℝ) = T^(1-a)*T^(a-1) := by rw [← rpow_add hT]; simp
          _ ≤ _ := by gcongr; exact max_le (by linarith) hc
      have := mul_le_mul_of_nonneg_right this (sq_nonneg (u-g))
      linarith
    · positivity
  have h3 := mul_le_mul_of_nonneg_left (show devC a/2*((u+g)^(a-1)*(u-g)^2) -
    θ*((2*g)^a+s^a) ≤ dev a u g - θ*u^a by linarith) hω.le
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ devC a/2)
  change _ - θ*((2:ℝ)^a*g+s) ≤ T^(1-a)*_
  linarith

/-- Heights bounded above, with the reference height bounded below. -/
theorem dev_square (ha : 0 ≤ a) (hm : 0 < m) (U : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ Icc 0 U, ∀ y ∈ Icc m U, κ*(x-y)^2 ≤ dev a x y := by
  rcases lt_or_ge U m with h|h
  · exact ⟨1,one_pos,fun x _ y hy => absurd (hy.1.trans hy.2) (not_le.mpr h)⟩
  have hU : 0 < U := hm.trans_le h
  refine ⟨devC a*min (m^(a-1)) ((2*U)^(a-1)),mul_pos (devC_pos a) (by positivity),?_⟩
  intro x hx y hy
  have hy0 : 0 < y := hm.trans_le hy.1
  refine le_trans ?_ (dev_lower ha hx.1 hy0)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (devC_pos a).le) (sq_nonneg _)
  rcases le_total 1 a with h1|h1
  · exact (min_le_left _ _).trans (rpow_le_rpow hm.le (by linarith [hx.1,hy.1]) (by linarith))
  · exact (min_le_right _ _).trans (rpow_le_rpow_of_nonpos (by linarith [hx.1])
      (by linarith [hx.2,hy.2]) (by linarith))

end OracleCount.WidthPower
