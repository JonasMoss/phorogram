module
public import WidthLog.Key
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! The loss for Brownian motion with a slope is continuous in the slope and the price. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {θ θ' p p' q q' : ℝ}

theorem total_le {F G : Bin → ℝ} {κ a b : ℝ} {l : List Bin} (h : Tiles a b l)
    (hF : ∀ x y : ℝ, x+1 ≤ y → F (x,y) ≤ κ*G (x,y)) : total F l ≤ κ*total G l := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab _ ih =>
    change F (a,b)+total F l ≤ κ*(G (a,b)+total G l)
    linarith [hF a b hab]

/-- Multiplying all costs by θ'/θ changes the slope, up to a small tilt. -/
theorem H_compare (h0 : 0 < θ) (h0' : 0 < θ') (hp : 0 ≤ p) (hq : |q| ≤ 1/2) (hq' : |q'| ≤ 1/2)
    (h1 : θ'*(1+q') ≤ θ*(1+q)) (h2 : θ'*(1-q) ≤ θ*(1-q')) :
    H θ' (θ'/θ*p) q' ≤ θ'/θ*H θ p q := by
  set κ := θ'/θ
  have hκ : 0 < κ := div_pos h0' h0
  have eκ : θ' = κ*θ := (div_mul_cancel₀ _ h0.ne').symm
  have key (n : ℕ) (W : Path) : value θ' (κ*p) q' n W ≤ κ*value θ p q n W := by
    obtain ⟨l,hl,he⟩ := attained θ p q n W
    rw [he]
    refine (value_le _ _ _ W hl).trans (total_le hl fun x y hxy => ?_)
    have hd : 0 < y-x := by linarith
    have a1 : 0 ≤ (y-x)^3/12 := by positivity
    have a2 := WidthLog.noise_nonneg W hxy
    have b1 : θ'^2*(1+q') ≤ κ*θ^2*(1+q) := by
      have := mul_le_mul_of_nonneg_left h1 h0'.le
      rw [show κ*θ^2*(1+q) = (κ*θ)*(θ*(1+q)) by ring,← eκ]; linarith
    have b2 : κ*(1-q) ≤ 1-q' := by
      rw [eκ] at h2
      have : θ*(κ*(1-q)) ≤ θ*(1-q') := by linarith
      exact le_of_mul_le_mul_left this h0
    have c1 := mul_le_mul_of_nonneg_right b1 a1
    have c2 := mul_le_mul_of_nonneg_right b2 a2
    have c3 : cross W θ' (x,y) = κ*cross W θ (x,y) := by unfold cross; rw [eκ]; ring
    unfold cost bias
    rw [c3]
    simp only
    linarith
  refine le_of_tendsto_of_tendsto (mean_limit θ' (mul_nonneg hκ.le hp) hq') ((mean_limit θ hp hq).const_mul κ) ?_
  filter_upwards with n
  have h := integral_mono (value_int θ' (mul_nonneg hκ.le hp) hq' n) ((value_int θ hp hq n).const_mul κ) (key n)
  rw [integral_const_mul] at h
  simpa only [mean,mul_div_assoc] using div_le_div_of_nonneg_right h (Nat.cast_nonneg n)

theorem H_concaveOn (θ : ℝ) (hp : 0 ≤ p) : ConcaveOn ℝ (Icc (-1/2:ℝ) (1/2)) (H θ p) := by
  refine ⟨convex_Icc _ _,fun x hx y hy a b ha hb hab => ?_⟩
  have h := H_concave θ hp hp (abs_le.mpr ⟨by linarith [hx.1],hx.2⟩) (abs_le.mpr ⟨by linarith [hy.1],hy.2⟩) ha hb hab
  rw [show a*p+b*p = p by rw [← add_mul,hab,one_mul]] at h
  simpa only [smul_eq_mul] using h

theorem H_tilt (θ : ℝ) (hp : 0 ≤ p) (hq : |q| < 1/2) : ContinuousAt (H θ p) q := by
  have h := ConcaveOn.continuousOn_interior (H_concaveOn θ hp)
  rw [interior_Icc] at h
  exact h.continuousAt (Ioo_mem_nhds (by linarith [(abs_lt.mp hq).1]) (abs_lt.mp hq).2)

/-- Slopes that are positive and prices that are not negative. -/
def region : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 ≤ z.2}

/-- The limiting optimum is continuous in the slope and the price. -/
theorem H_continuous (hq : |q| < 1/2) : ContinuousOn (fun z : ℝ × ℝ => H z.1 z.2 q) region := by
  rintro ⟨θ,p⟩ ⟨h0,hp⟩
  simp only at h0 hp
  have hf : Tendsto (fun z : ℝ × ℝ => z.1/θ) (𝓝[region] (θ,p)) (𝓝 1) := by
    have : ContinuousAt (fun z : ℝ × ℝ => z.1/θ) (θ,p) := by fun_prop
    have h := this.tendsto
    simp only [div_self h0.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun z : ℝ × ℝ => z.2) (𝓝[region] (θ,p)) (𝓝 p) :=
    (continuous_snd.tendsto (θ,p)).mono_left nhdsWithin_le_nhds
  have t1 : Tendsto (fun z : ℝ × ℝ => z.1/θ*(1+q)-1) (𝓝[region] (θ,p)) (𝓝 q) := by
    have := (hf.mul_const (1+q)).sub_const 1
    rwa [one_mul,add_sub_cancel_left] at this
  have t2 : Tendsto (fun z : ℝ × ℝ => 1-(1-q)/(z.1/θ)) (𝓝[region] (θ,p)) (𝓝 q) := by
    have := (tendsto_const_nhds (x := 1-q)).div hf one_ne_zero
    have := this.const_sub 1
    rwa [div_one,sub_sub_cancel] at this
  have tM := t1.max t2
  have tm := t1.min t2
  rw [max_self] at tM
  rw [min_self] at tm
  have up : Tendsto (fun z : ℝ × ℝ => z.1/θ*H θ p (max (z.1/θ*(1+q)-1) (1-(1-q)/(z.1/θ)))+|z.2-z.1/θ*p|)
      (𝓝[region] (θ,p)) (𝓝 (H θ p q)) := by
    have := (hf.mul ((H_tilt θ hp hq).tendsto.comp tM)).add ((hs.sub (hf.mul_const p)).abs)
    simpa using this
  have lo : Tendsto (fun z : ℝ × ℝ => z.1/θ*(H θ p (min (z.1/θ*(1+q)-1) (1-(1-q)/(z.1/θ)))-|p-θ/z.1*z.2|))
      (𝓝[region] (θ,p)) (𝓝 (H θ p q)) := by
    have hf' : Tendsto (fun z : ℝ × ℝ => θ/z.1) (𝓝[region] (θ,p)) (𝓝 1) := by
      have := hf.inv₀ one_ne_zero
      simpa using this
    have := hf.mul (((H_tilt θ hp hq).tendsto.comp tm).sub ((tendsto_const_nhds (x := p)).sub (hf'.mul hs)).abs)
    simpa using this
  have hI : Ioo (-1/2:ℝ) (1/2) ∈ 𝓝 q := Ioo_mem_nhds (by linarith [(abs_lt.mp hq).1]) (abs_lt.mp hq).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,tm hI] with z hz hm
    obtain ⟨z1,z2⟩ := hz
    have hκ : 0 < z.1/θ := div_pos z1 h0
    set m := min (z.1/θ*(1+q)-1) (1-(1-q)/(z.1/θ))
    have m1 : m ≤ z.1/θ*(1+q)-1 := min_le_left _ _
    have m2 : m ≤ 1-(1-q)/(z.1/θ) := min_le_right _ _
    have hm' : |m| ≤ 1/2 := abs_le.mpr ⟨by have : -1/2 < m := hm.1; linarith,hm.2.le⟩
    have h := H_compare (p := z.2) (q := q) (q' := m) z1 h0 z2 hq.le hm' (by
      have := mul_le_mul_of_nonneg_left m1 h0.le
      have e : θ*(z.1/θ*(1+q)-1) = z.1*(1+q)-θ := by field_simp
      linarith) (by
      have := mul_le_mul_of_nonneg_left m2 z1.le
      have e : z.1*(1-(1-q)/(z.1/θ)) = z.1-θ*(1-q) := by field_simp
      linarith)
    have h3 := H_price_le θ p (θ/z.1*z.2) hm'
    have h4 : z.1/θ*(θ/z.1*H z.1 z.2 q) = H z.1 z.2 q := by field_simp
    rw [← h4]
    exact mul_le_mul_of_nonneg_left (by linarith) hκ.le
  · filter_upwards [self_mem_nhdsWithin,tM hI] with z hz hm
    obtain ⟨z1,z2⟩ := hz
    have hκ : 0 < z.1/θ := div_pos z1 h0
    set m := max (z.1/θ*(1+q)-1) (1-(1-q)/(z.1/θ))
    have m1 : z.1/θ*(1+q)-1 ≤ m := le_max_left _ _
    have m2 : 1-(1-q)/(z.1/θ) ≤ m := le_max_right _ _
    have hm' : |m| ≤ 1/2 := abs_le.mpr ⟨by have : -1/2 < m := hm.1; linarith,hm.2.le⟩
    have h := H_compare (p := p) (q := m) (q' := q) h0 z1 hp hm' hq.le (by
      have := mul_le_mul_of_nonneg_left m1 h0.le
      have e : θ*(z.1/θ*(1+q)-1) = z.1*(1+q)-θ := by field_simp
      linarith) (by
      have := mul_le_mul_of_nonneg_left m2 z1.le
      have e : z.1*(1-(1-q)/(z.1/θ)) = z.1-θ*(1-q) := by field_simp
      linarith)
    linarith [H_price_le z.1 z.2 (z.1/θ*p) hq.le]

/-- A tangent lies above a concave function. -/
theorem tangent (θ : ℝ) (hp : 0 ≤ p) (hq : |q| ≤ 1/2) :
    H θ p q-H θ p 0 ≤ lossConstant θ p*q := by
  have hd := (brownian_deriv θ hp).2
  have hc := H_concaveOn θ hp
  have m0 : (0:ℝ) ∈ Icc (-1/2:ℝ) (1/2) := by constructor <;> norm_num
  have mq : q ∈ Icc (-1/2:ℝ) (1/2) := ⟨by linarith [(abs_le.mp hq).1],(abs_le.mp hq).2⟩
  rcases lt_trichotomy q 0 with h|h|h
  · have := ConcaveOn.le_slope_of_hasDerivAt hc mq m0 h hd
    rw [slope_def_field,le_div_iff₀ (by linarith)] at this
    linarith
  · rw [h]; simp
  · have := ConcaveOn.slope_le_of_hasDerivAt hc m0 mq h hd
    rw [slope_def_field,div_le_iff₀ (by linarith)] at this
    linarith

/-- **The loss is continuous** in a positive slope and a nonnegative price. -/
theorem loss_continuous : ContinuousOn (fun z : ℝ × ℝ => lossConstant z.1 z.2) region := by
  rintro ⟨θ,p⟩ hz
  have hd := (brownian_deriv θ hz.2).2
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  simp only [zero_add,smul_eq_mul] at hd
  have hc (q : ℝ) (hq : |q| < 1/2) : Tendsto (fun z : ℝ × ℝ => q⁻¹*(H z.1 z.2 q-H z.1 z.2 0))
      (𝓝[region] (θ,p)) (𝓝 (q⁻¹*(H θ p q-H θ p 0))) :=
    ((H_continuous hq (θ,p) hz).sub (H_continuous (by norm_num) (θ,p) hz)).const_mul _
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · obtain ⟨q,h1,h2⟩ := (((hd.mono_left (nhdsGT_le_nhdsNE 0)).eventually_const_lt ha).and
      (Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num))).exists
    have hq : |q| < 1/2 := by rw [abs_of_pos h2.1]; exact h2.2
    filter_upwards [(hc q hq).eventually_const_lt h1,self_mem_nhdsWithin] with z h3 h4
    refine h3.trans_le ?_
    rw [inv_mul_le_iff₀ h2.1,mul_comm]
    exact tangent z.1 h4.2 hq.le
  · obtain ⟨q,h1,h2⟩ := (((hd.mono_left (nhdsLT_le_nhdsNE 0)).eventually_lt_const ha).and
      (Ioo_mem_nhdsLT (show (-1/2:ℝ) < 0 by norm_num))).exists
    have hq : |q| < 1/2 := by rw [abs_of_neg h2.2]; linarith [h2.1]
    filter_upwards [(hc q hq).eventually_lt_const h1,self_mem_nhdsWithin] with z h3 h4
    refine lt_of_le_of_lt ?_ h3
    have h5 := tangent z.1 h4.2 hq.le
    have h6 := mul_le_mul_of_nonpos_left h5 (inv_lt_zero.mpr h2.2).le
    rwa [mul_left_comm,inv_mul_cancel₀ h2.2.ne,mul_one] at h6

end OracleCount.BestWidth
