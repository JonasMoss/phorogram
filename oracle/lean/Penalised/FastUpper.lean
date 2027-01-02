module
public import Penalised.FastMatch
import Mathlib.Tactic

/-! A midpoint comparator for sharp upper bias bounds. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.Bias
open MeasureTheory Real Set
variable {f g : ℝ → ℝ} {e : Cell} {a V C G k R : ℝ}

private theorem upper_secants (hf : Continuous f)
    (hd : ∀ x ∈ Ioo e.1 e.2, HasDerivAt f (g x) x)
    (hs : ∀ x ∈ Ioo e.1 e.2, g x ^ 2 ≤ G)
    (x) (hx : x ∈ Icc e.1 e.2) (y) (hy : y ∈ Icc e.1 e.2) :
    (f x-f y)^2 ≤ G*(x-y)^2 := by
  have aux (l r : ℝ) (hl : e.1 ≤ l) (hr : r ≤ e.2) (hlt : l < r) :
      (f r-f l)^2 ≤ G*(r-l)^2 := by
    have sub : Ioo l r ⊆ Ioo e.1 e.2 := Ioo_subset_Ioo hl hr
    obtain ⟨z,hz,ha⟩ := exists_hasDerivAt_eq_slope f g hlt hf.continuousOn
      fun z hz => hd z (sub hz)
    have h := hs z (sub hz)
    rw [ha] at h
    have hp := sub_pos.mpr hlt
    field_simp at h
    simpa only [mul_comm G] using h
  rcases lt_trichotomy x y with h|h|h
  · rw [sub_sq_comm x y,sub_sq_comm (f x) (f y)]
    exact aux _ _ hx.1 hy.2 h
  · simp [h]
  exact aux _ _ hy.1 hx.2 h

theorem midpoint_bound (h : Regular f g a V C) (ha : 0 ≤ a) (he : Inside e)
    (hd : ∀ x ∈ Ioo e.1 e.2, HasDerivAt f (g x) x)
    (hs : ∀ x ∈ Ioo e.1 e.2, g x ^ 2 ≤ G)
    (hk : 0 ≤ k) (hc : ∀ x ∈ Icc e.1 e.2, f x ^ (a-1) ≤ k) :
    gap f (phi a) e ≤ k*G*(e.2-e.1)^3/12 := by
  let b := (e.1+e.2)/2
  have hb : b ∈ Icc e.1 e.2 := by unfold b; constructor <;> linarith [he.2.1]
  have sub := Icc_subset_Icc he.1 he.2.2
  have hpos := h.pos _ (sub hb)
  have hp := (phi_cont ha).comp h.cont
  have hr : Continuous fun x => residual (phi a) (psi a) (f x) (f b) :=
    (hp.sub continuous_const).sub (continuous_const.mul (h.cont.sub continuous_const))
  have hm : Continuous fun x : ℝ => k*G*(x-b)^2 := by fun_prop
  calc
    _ ≤ ∫ x in e.1..e.2, residual (phi a) (psi a) (f x) (f b) := by
      rw [decomposition h.cont hp he]
      obtain ⟨y,hy,hy'⟩ := avg_attained h.cont he
      rw [← hy']
      have hyf := h.pos y (sub (Ioo_subset_Icc_self hy))
      apply le_add_of_nonneg_right
      apply mul_nonneg (sub_nonneg.mpr he.2.1.le)
      simpa using curvature ha hyf hpos (k := 0)
        (fun z hz => rpow_nonneg ((lt_min hyf hpos).trans_le hz.1).le _)
    _ ≤ ∫ x in e.1..e.2, k*G*(x-b)^2 := by
      apply intervalIntegral.integral_mono_on he.2.1.le (hr.intervalIntegrable _ _)
        (hm.intervalIntegrable _ _)
      intro x hx
      rw [mul_assoc]
      refine (upper_curvature ha (h.pos x (sub hx)) hpos ?_).trans
        (mul_le_mul_of_nonneg_left (upper_secants h.cont hd hs x hx b hb) hk)
      intro y hy
      obtain ⟨z,hz,rfl⟩ := intermediate_value_uIcc (a := x) (b := b) h.cont.continuousOn hy
      exact hc z (uIcc_subset_Icc hx hb hz)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun z => z^2),integral_pow]
      unfold b
      push_cast
      ring

def speed (f g : ℝ → ℝ) (x : ℝ) := (g x^2/f x)^(1/3:ℝ)

theorem profile_speed (g : ℝ → ℝ) (a : ℝ) {x : ℝ} (hf : 0 < f x) :
    profile f g a x * speed f g x^2 = f x^(a-1)*g x^2 := by
  change f x^a * speed f g x * speed f g x^2 = _
  rw [mul_assoc,← pow_succ',speed,← rpow_mul_natCast (by positivity : 0 ≤ g x^2/f x),
    rpow_sub hf,rpow_one]
  norm_num
  ring

structure SmoothCell (f g : ℝ → ℝ) (a R : ℝ) (e : Cell) : Prop where
  deriv : ∀ x ∈ Ioo e.1 e.2, HasDerivAt f (g x) x
  weight : Varies R (Icc e.1 e.2) (fun x => f x ^ a)
  curv : Varies R (Icc e.1 e.2) (fun x => f x ^ (a-1))
  slope : Varies R (Ioo e.1 e.2) (fun x => g x ^ 2)
  velocity : Varies R (Ioo e.1 e.2) (speed f g)

theorem upper_cell (h : Regular f g a V C) (ha : 0 ≤ a) (he : Inside e)
    (hr : 0 < R) (hs : SmoothCell f g a R e)
    (hi : IntervalIntegrable (speed f g) volume e.1 e.2) :
    12*R^4*gap f (phi a) e ≤ (inc (speed f g) e)^2 * inc (profile f g a) e := by
  have sub := Icc_subset_Icc he.1 he.2.2
  have hj := h.integ.mono_set (show uIcc e.1 e.2 ⊆ uIcc (0:ℝ) 1 by
    rw [uIcc_of_le he.2.1.le,uIcc_of_le zero_le_one]; exact sub)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr he.2.1)
  let W := e.2-e.1
  have hw : 0 < W := sub_pos.mpr he.2.1
  have pt (x) (hx : x ∈ Ioo e.1 e.2) :
      12*R^4*gap f (phi a) e ≤ ((inc (speed f g) e)^2*W)*profile f g a x := by
    have hx' := Ioo_subset_Icc_self hx
    have hf := h.pos x (sub hx')
    have hm := midpoint_bound h ha he hs.deriv (G := g x^2/R)
      (fun y hy => (le_div_iff₀ hr).mpr (by rw [mul_comm]; exact hs.slope y hy x hx))
      (k := f x^(a-1)/R) (by positivity)
      (fun y hy => (le_div_iff₀ hr).mpr (by rw [mul_comm]; exact hs.curv y hy x hx'))
    have hq : W*(R*speed f g x) ≤ inc (speed f g) e := by
      simpa only [W,inc,intervalIntegral.integral_const,smul_eq_mul] using
        intervalIntegral.integral_mono_on_of_le_Ioo he.2.1.le intervalIntegrable_const hi
          (hs.velocity x hx)
    have eq := profile_speed g a hf
    have hn : 0 ≤ speed f g x := by unfold speed; positivity
    have hq' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq 2)
      (mul_nonneg hw.le (h.nn _ (sub hx')))
    field_simp at hm
    unfold W at *
    linarith only [hq',mul_le_mul_of_nonneg_left hm (sq_nonneg R),
      congrArg (fun u => R^2*(e.2-e.1)^3*u) eq]
  have hu := intervalIntegral.integral_mono_on_of_le_Ioo he.2.1.le intervalIntegrable_const
    (hj.const_mul _) pt
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at hu
  unfold inc W at *
  linarith only [hu]

theorem cell_count (h : Regular f g a V C) (he : Inside e)
    (hs : SmoothCell f g a R e) (hi : IntervalIntegrable (speed f g) volume e.1 e.2) :
    R*powerWeight f a e * inc (speed f g) e ≤ inc (profile f g a) e ∧
    R*inc (profile f g a) e ≤ powerWeight f a e * inc (speed f g) e := by
  have sub := Icc_subset_Icc he.1 he.2.2
  have hj := h.integ.mono_set (show uIcc e.1 e.2 ⊆ uIcc (0:ℝ) 1 by
    rw [uIcc_of_le he.2.1.le,uIcc_of_le zero_le_one]; exact sub)
  obtain ⟨b,hb,heq⟩ := avg_attained h.cont he
  have hb' := Ioo_subset_Icc_self hb
  have hn (x) (hx : x ∈ Icc e.1 e.2) : 0 ≤ speed f g x := by
    have := h.pos _ (sub hx)
    unfold speed
    positivity
  rw [show powerWeight f a e = f b^a by rw [heq]; rfl]
  unfold inc
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
  constructor
  · exact intervalIntegral.integral_mono_on he.2.1.le (hi.const_mul _) hj
      fun x hx => mul_le_mul_of_nonneg_right (hs.weight b hb' x hx) (hn x hx)
  apply intervalIntegral.integral_mono_on he.2.1.le (hj.const_mul _) (hi.const_mul _)
  intro x hx
  change R*(f x^a*speed f g x) ≤ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hs.weight x hx b hb') (hn x hx)

theorem lower_cell (h : Regular f g a V C) (ha : 0 ≤ a) (he : Inside e)
    (hr : 0 < R) (hs : SmoothCell f g a R e)
    (hi : IntervalIntegrable (speed f g) volume e.1 e.2) :
    R^4*(inc (speed f g) e)^2 * inc (profile f g a) e ≤ 12*gap f (phi a) e := by
  have sub := Icc_subset_Icc he.1 he.2.2
  have hj := h.integ.mono_set (show uIcc e.1 e.2 ⊆ uIcc (0:ℝ) 1 by
    rw [uIcc_of_le he.2.1.le,uIcc_of_le zero_le_one]; exact sub)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr he.2.1)
  let W := e.2-e.1
  have hw : 0 < W := sub_pos.mpr he.2.1
  have hn : 0 ≤ inc (speed f g) e := by
    apply intervalIntegral.integral_nonneg he.2.1.le
    intro x hx
    have := h.pos _ (sub hx)
    unfold speed
    positivity
  have pt (x) (hx : x ∈ Ioo e.1 e.2) :
      (R^4*(inc (speed f g) e)^2*W)*profile f g a x ≤ 12*gap f (phi a) e := by
    have hx' := Ioo_subset_Icc_self hx
    have hf := h.pos _ (sub hx')
    have hm := gap_floor h.cont ((phi_cont ha).comp h.cont) he
      (ψ := psi a) (k := R*f x^(a-1)) (by positivity) (s := √(R*g x^2)) (by
        intro y hy
        obtain ⟨b,hb,hb'⟩ := avg_attained h.cont he
        rw [← hb']
        have hb'' := Ioo_subset_Icc_self hb
        apply curvature ha (h.pos _ (sub hy)) (h.pos _ (sub hb''))
        intro z hz
        obtain ⟨u,hu,rfl⟩ := intermediate_value_uIcc (a := y) (b := b) h.cont.continuousOn hz
        exact hs.curv _ hx' _ (uIcc_subset_Icc hy hb'' hu)) (by
        apply secants h.cont
        intro y hy
        exact ⟨g y,hs.deriv y hy,(sq_sqrt (by positivity : 0 ≤ R*g x^2)).trans_le
          (hs.slope _ hx _ hy)⟩)
    rw [sq_sqrt (by positivity : 0 ≤ R*g x^2)] at hm
    have hq : R*inc (speed f g) e ≤ W*speed f g x := by
      have hu := intervalIntegral.integral_mono_on_of_le_Ioo he.2.1.le (hi.const_mul R)
        intervalIntegrable_const (fun y hy => hs.velocity y hy x hx)
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at hu
      exact hu
    have eq := profile_speed g a hf
    have hq' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hr.le hn) hq 2)
      (mul_nonneg (mul_nonneg (sq_nonneg R) hw.le) (h.nn _ (sub hx')))
    unfold W at *
    linarith only [hq',hm,congrArg (fun u => R^2*(e.2-e.1)^3*u) eq]
  have hu := intervalIntegral.integral_mono_on_of_le_Ioo he.2.1.le (hj.const_mul _)
    intervalIntegrable_const pt
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at hu
  unfold inc W at *
  linarith only [hu]

end OracleCount.Penalised.Extreme.Fast.Bias
