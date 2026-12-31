import MenuOrder.Kept
import MenuOrder.Chain
import MenuOrder.Drop
import MenuOrder.Gain

/-! # From a kept block to the standard units

If f' is close to a around c, then the density in the units of the block has slope near 1
(`block_bias`), and time and place agree up to a small error (`block_time`). If the noise has a bump in
time, then it has a bump in the units of the block (`block_tent`). -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.MenuOrder

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {a T c k v R η ζ μ ε : ℝ}

theorem cost_shift (b : ℝ → ℝ → ℝ) (W : ℝ → ℝ) (e : ℝ) : cost b (fun s => W s - e) = cost b W := by
  funext u v; simp only [cost, sub_sub_sub_cancel_right]

theorem Fit.shift {b E : ℝ → ℝ → ℝ} {W : ℝ → ℝ} {K S : Set ℝ} (h : Fit b W K S E R μ) (e : ℝ) :
    Fit b (fun s => W s - e) K S E R μ :=
  ⟨h.fin, h.sub, h.mem, h.mesh, h.add,
    by simpa only [sub_sub_sub_cancel_right] using h.low,
    by simpa only [cost_shift] using h.opt, h.first, h.last⟩

theorem Cross.shift {W : ℝ → ℝ} {h o o' : ℝ} (H : Cross W h o o') (e : ℝ) :
    Cross (fun s => W s - e) h o o' := by
  constructor
  · simpa only [sub_sub_sub_cancel_right] using H.right
  · simpa only [sub_sub_sub_cancel_right] using H.left

theorem place_int (hD : Dens f g) (ha : a ≠ 0) (hk : 0 < k) (s : ℝ) :
    shape f c (f c) a k s - s = (∫ x in c..c+k*s, (g x - a))/(a*k) := by
  rw [intervalIntegral.integral_sub (hD.int _ _) intervalIntegrable_const, ← hD.ftc,
    intervalIntegral.integral_const, smul_eq_mul, shape]
  field_simp; ring

theorem block_bias (hD : Dens f g) (ha : a ≠ 0) (hk : 0 < k) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hη' : η ≤ 1/2) (dev : (∫ x in c-k*R..c+k*R, |g x - a|) ≤ η*(|a| *k)) :
    ∃ G, Bias (SharpRisk.bias (shape f c (f c) a k)) G R (5*η) := by
  have hf := hD.cont
  have hak : 0 < |a| *k := mul_pos (abs_pos.2 ha) hk
  have hφ : Continuous (shape f c (f c) a k) := by unfold shape; fun_prop
  have hgi (x y : ℝ) : IntervalIntegrable (fun t => |g t|) volume x y := (hD.int _ _).abs
  have mon {x y : ℝ} (h : x ≤ y) : c+k*x ≤ c+k*y := by
    have := mul_le_mul_of_nonneg_left h hk.le; linarith
  have part {x y : ℝ} (h1 : -R ≤ x) (h2 : x ≤ y) (h3 : y ≤ R) :
      (∫ t in c+k*x..c+k*y, |g t - a|) ≤ η*(|a| *k) := by
    refine le_trans (intervalIntegral.integral_mono_interval ?_ (mon h2) (mon h3)
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hD.dev_int _ _ _)) dev
    have := mon h1; linarith
  refine ⟨fun s => (∫ t in c..c+k*s, |g t|)/(|a| *k), bias_of_near hφ hη hη' ?_ ?_ ?_⟩
  · intro s hs
    rw [place_int hD ha hk, abs_div, abs_mul, abs_of_pos hk, div_le_iff₀ hak]
    have hn := intervalIntegral.norm_integral_le_abs_integral_norm (μ := volume)
      (f := fun x => g x - a) (a := c) (b := c+k*s)
    simp only [Real.norm_eq_abs] at hn
    refine hn.trans ?_
    rcases le_total 0 s with h | h
    · have := part (by linarith) h hs.2
      rw [mul_zero, add_zero] at this
      rwa [abs_of_nonneg (intervalIntegral.integral_nonneg_of_forall
        (by have := mon h; simpa using this) fun _ => abs_nonneg _)]
    · have := part hs.1 h (by linarith)
      rw [mul_zero, add_zero] at this
      rwa [intervalIntegral.integral_symm, abs_neg, abs_of_nonneg
        (intervalIntegral.integral_nonneg_of_forall
          (by have := mon h; simpa using this) fun _ => abs_nonneg _)]
  · intro x y h1 h2 h3
    have e : shape f c (f c) a k y - shape f c (f c) a k x = (∫ t in c+k*x..c+k*y, g t)/(a*k) := by
      rw [← hD.ftc, shape, shape]; ring
    have e2 : (∫ t in c..c+k*y, |g t|) - (∫ t in c..c+k*x, |g t|) = ∫ t in c+k*x..c+k*y, |g t| :=
      intervalIntegral.integral_interval_sub_left (hgi _ _) (hgi _ _)
    rw [e, ← sub_div, e2, abs_div, abs_mul, abs_of_pos hk]
    exact div_le_div_of_nonneg_right (intervalIntegral.abs_integral_le_integral_abs (mon h2)) hak.le
  · intro x y h1 h2 h3
    have e2 : (∫ t in c..c+k*y, |g t|) - (∫ t in c..c+k*x, |g t|) = ∫ t in c+k*x..c+k*y, |g t| :=
      intervalIntegral.integral_interval_sub_left (hgi _ _) (hgi _ _)
    rw [← sub_div, e2, div_le_iff₀ hak]
    have h5 : (∫ t in c+k*x..c+k*y, |g t|) ≤ ∫ t in c+k*x..c+k*y, (|a| + |g t - a|) :=
      intervalIntegral.integral_mono_on (mon h2) (hgi _ _)
        (intervalIntegrable_const.add (hD.dev_int _ _ _)) fun t _ => by
          have := abs_add_le a (g t - a)
          rwa [add_sub_cancel] at this
    rw [intervalIntegral.integral_add intervalIntegrable_const (hD.dev_int _ _ _),
      intervalIntegral.integral_const, smul_eq_mul] at h5
    have := part h1 h2 h3
    linarith

/-- Time and place agree. -/
theorem block_time (hf : Continuous f) (hT : 0 < T) (hv : 0 < v) (hk : k = 1/(v*T)) (hR : 0 ≤ R)
    {e : ℝ} (hfe : ∀ s, |s| ≤ R → |f (c+k*s) - v| ≤ e) {s : ℝ} (hs : |s| ≤ R) :
    |T*prim f (c+k*s) - T*prim f c - s| ≤ T*(k*R*e) := by
  have hk0 : 0 < k := hk ▸ by positivity
  have he : 0 ≤ e := (abs_nonneg _).trans (hfe 0 (by simpa))
  have e1 : T*prim f (c+k*s) - T*prim f c - s = T*∫ x in c..c+k*s, (f x - v) := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
      ← prim_sub hf, intervalIntegral.integral_const, smul_eq_mul]
    subst hk; field_simp; ring
  rw [e1, abs_mul, abs_of_pos hT]
  refine mul_le_mul_of_nonneg_left ?_ hT.le
  have h2 : ‖∫ x in c..c+k*s, (f x - v)‖ ≤ e*|c+k*s-c| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have hx' : |(x-c)/k| ≤ |s| := by
      rw [abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
      have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hx)
      rw [show c+k*s-c = k*s by ring, abs_mul, abs_of_pos hk0] at this
      linarith
    have := hfe _ (hx'.trans hs)
    rwa [show c+k*((x-c)/k) = x by field_simp; ring] at this
  rw [Real.norm_eq_abs, show c+k*s-c = k*s by ring, abs_mul, abs_of_pos hk0] at h2
  refine h2.trans ?_
  have := mul_le_mul_of_nonneg_left hs (mul_nonneg he hk0.le)
  linarith

theorem block_tent {Z : ℝ → ℝ} {l r H τ z : ℝ} (hb : Bump Z τ l r H (|a|/v^2) ε μ z)
    (ha : a ≠ 0) (hv : 0 < v) (hR : 2 ≤ R) (hl : R+1 ≤ l) (hr : R+1 ≤ r) (hH : 2*R+2 ≤ H)
    (hμ : 0 < μ) (hμ' : μ ≤ 1/10^10) (hζ : ζ ≤ 1) (hε : v^2/|a| *(2*ε) ≤ ζ)
    (time : ∀ s, |s| ≤ R → |T*prim f (c+k*s) - τ - s| ≤ μ)
    (close : ∀ s, |s| ≤ R → |discr f X T (c+k*s) - Z (T*prim f (c+k*s))| ≤ ε) :
    Tent (fun s => noise f X T c v a k s - v^2/|a| *z) R ζ μ := by
  have hA : 0 < v^2/|a| := by have := abs_pos.2 ha; positivity
  have e1 : v^2/|a| *(|a|/v^2) = 1 := by have := (abs_pos.2 ha).ne'; field_simp
  have up {s h : ℝ} (hs : |s| ≤ R) (h1 : Z (T*prim f (c+k*s)) - z ≤ |a|/v^2*h + ε) :
      noise f X T c v a k s - v^2/|a| *z ≤ h + ζ := by
    have h2 := abs_le.1 (close s hs)
    have h3 := mul_le_mul_of_nonneg_left
      (show discr f X T (c+k*s) - z ≤ |a|/v^2*h + 2*ε by linarith) hA.le
    rw [mul_add, ← mul_assoc, e1] at h3
    unfold noise; linarith
  have lo {s h : ℝ} (hs : |s| ≤ R) (h1 : |a|/v^2*h - ε ≤ Z (T*prim f (c+k*s)) - z) :
      h - ζ ≤ noise f X T c v a k s - v^2/|a| *z := by
    have h2 := abs_le.1 (close s hs)
    have h3 := mul_le_mul_of_nonneg_left
      (show |a|/v^2*h - 2*ε ≤ discr f X T (c+k*s) - z by linarith) hA.le
    rw [mul_sub, ← mul_assoc, e1] at h3
    unfold noise; linarith
  have at' (s : ℝ) : T*prim f (c+k*s) = τ + (T*prim f (c+k*s) - τ) := by ring
  have near {s : ℝ} (hs : |s| ≤ R) : |s| - μ ≤ |T*prim f (c+k*s) - τ| ∧
      |T*prim f (c+k*s) - τ| ≤ |s| + μ := by
    have h1 := time s hs
    have h2 := abs_sub_abs_le_abs_sub s (T*prim f (c+k*s) - τ)
    have h3 := abs_sub_abs_le_abs_sub (T*prim f (c+k*s) - τ) s
    rw [abs_sub_comm s] at h2
    constructor <;> linarith
  have inn {s : ℝ} (hs : |s| ≤ R) : T*prim f (c+k*s) - τ ∈ Icc (-l) r := by
    have := abs_le.1 ((near hs).2)
    norm_num at hμ'
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  norm_num at hμ'
  have small {s : ℝ} (hs : |s| ≤ 1-1/10^8) : |s| ≤ R := by norm_num at hs; linarith
  constructor
  · intro s h1 h2
    have := hb.flat _ (inn h2) (by have := (near h2).1; norm_num; linarith)
    rw [← at', abs_le] at this
    have h3 := up (h := 0) h2 (by linarith)
    have h4 := lo (h := 0) h2 (by linarith)
    rw [abs_le]; constructor <;> linarith
  · intro s h2
    have := hb.floor _ (inn h2)
    rw [← at'] at this
    have h4 := lo (h := 0) h2 (by linarith)
    linarith
  · intro s h1 h3
    have h2 := small h3
    have := hb.wall (T*prim f (c+k*s) - τ) (by have := (near h2).1; norm_num at h1 ⊢; linarith)
      (by have := (near h2).2; norm_num at h3 ⊢; linarith)
    rw [← at'] at this
    have h4 := lo h2 this
    linarith
  · intro s h3
    have h2 := small h3
    have := hb.high (T*prim f (c+k*s) - τ) (by have := (near h2).2; norm_num at h3 ⊢; linarith)
    rw [← at'] at this
    exact lo h2 this
  · intro s h3
    have h2 : |s| ≤ R := by linarith
    have := hb.core (T*prim f (c+k*s) - τ) (by have := (near h2).2; linarith)
    rw [← at'] at this
    exact up h2 this

end OracleCount.MenuOrder
