module

public import NoUniform.BallFamily
import Mathlib.Tactic

/-! # A density with a linear piece close to a given density

A density f in H¹[0,1] is equal to one somewhere. Near such a point it is replaced by a linear
function with slope b on a short interval on which f has little energy. The height of the linear
function keeps the integral. The squared distance in H¹[0,1] is of the order of the length of the
interval. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.NoUniform
open SharpRisk

variable {f : ℝ → ℝ} {α r b t : ℝ}

/-! ### The cutoff -/

/-- The cutoff: one on [α+2r, α+6r] and zero outside [α, α+8r]. -/
def cutoff (α r t : ℝ) : ℝ := clip ((t-α)/(2*r)) - clip ((t-α-6*r)/(2*r))

@[fun_prop] theorem cutoff_cont : Continuous (cutoff α r) := by unfold cutoff; fun_prop

theorem cutoff_mem (hr : 0 < r) (t : ℝ) : 0 ≤ cutoff α r t ∧ cutoff α r t ≤ 1 := by
  have h := clip_mono (div_le_div_of_nonneg_right (show t-α-6*r ≤ t-α by linarith)
    (show 0 ≤ 2*r by linarith))
  unfold cutoff
  constructor <;> linarith [clip_le_one ((t-α)/(2*r)), clip_nonneg ((t-α-6*r)/(2*r))]

theorem cutoff_out (hr : 0 < r) (h : t ≤ α ∨ α+8*r ≤ t) : cutoff α r t = 0 := by
  have h2 : 0 < 2*r := by linarith
  unfold cutoff
  rcases h with h | h
  · rw [clip_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le),
      clip_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le), sub_self]
  · rw [clip_of_ge ((one_le_div h2).mpr (by linarith)),
      clip_of_ge ((one_le_div h2).mpr (by linarith)), sub_self]

theorem cutoff_one (hr : 0 < r) (h : t ∈ Icc (α+2*r) (α+6*r)) : cutoff α r t = 1 := by
  have h2 : 0 < 2*r := by linarith
  unfold cutoff
  rw [clip_of_ge ((one_le_div h2).mpr (by linarith [h.1])),
    clip_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith [h.2]) h2.le), sub_zero]

theorem cutoff_lip (hr : 0 < r) : LipschitzWith (1/r).toNNReal (cutoff α r) := by
  refine LipschitzWith.of_dist_le' fun t u => ?_
  rw [Real.dist_eq, Real.dist_eq]
  have h1 := clip_lip ((t-α)/(2*r)) ((u-α)/(2*r))
  have h2 := clip_lip ((t-α-6*r)/(2*r)) ((u-α-6*r)/(2*r))
  rw [← sub_div, abs_div, abs_of_pos (show 0 < 2*r by linarith)] at h1 h2
  rw [sub_sub_sub_cancel_right] at h1
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h2
  have e : cutoff α r t - cutoff α r u = (clip ((t-α)/(2*r)) - clip ((u-α)/(2*r))) -
      (clip ((t-α-6*r)/(2*r)) - clip ((u-α-6*r)/(2*r))) := by unfold cutoff; ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  field_simp; ring

/-! ### The linear function -/

/-- The linear function minus f. The number h is its height at α. -/
def lineGap (f : ℝ → ℝ) (α b h t : ℝ) : ℝ := h + b*(t-α) - f t

/-- The height for which the change has integral zero, and the size of the change. -/
theorem exists_height (hD : Dens f ((Ioc (0:ℝ) 1).indicator (deriv f))) (hb : 0 < b) (hb1 : b ≤ 1)
    (hr : 0 < r) (hα : 0 ≤ α) (h1 : α+8*r ≤ 1) : ∃ h : ℝ,
      ∫ t in (0:ℝ)..1, cutoff α r t * lineGap f α b h t = 0 ∧
      ∀ t ∈ Icc α (α+8*r), lineGap f α b h t ^ 2 ≤
        16*r*(∫ x in α..(α+8*r), (Ioc (0:ℝ) 1).indicator (deriv f) x ^ 2) + 128*r^2 := by
  have hf := hD.cont
  have hc : Continuous (cutoff α r) := cutoff_cont
  set I := ∫ t in (0:ℝ)..1, cutoff α r t with hI
  have hI0 : 0 < I := by
    have h2 := intervalIntegral.integral_mono_interval (μ := volume) (f := cutoff α r)
      (show 0 ≤ α+2*r by linarith) (show α+2*r ≤ α+6*r by linarith) (show α+6*r ≤ 1 by linarith)
      (Eventually.of_forall fun t => (cutoff_mem hr t).1) (hc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) fun t ht => by
      rw [uIcc_of_le (by linarith)] at ht; exact cutoff_one hr ht] at h2
    simp at h2; linarith
  let h := (∫ t in (0:ℝ)..1, cutoff α r t * (f t - b*(t-α)))/I
  have hz : ∫ t in (0:ℝ)..1, cutoff α r t * lineGap f α b h t = 0 := by
    have e : (fun t => cutoff α r t * lineGap f α b h t) =
        fun t => h*cutoff α r t - cutoff α r t * (f t - b*(t-α)) := by
      ext t; unfold lineGap; ring
    rw [e, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul]
    simp only [h]; rw [div_mul_cancel₀ _ hI0.ne', sub_self]
  refine ⟨h, hz, fun t ht => ?_⟩
  set Ω := 16*r*(∫ x in α..(α+8*r), (Ioc (0:ℝ) 1).indicator (deriv f) x ^ 2) + 128*r^2
  have hinc (s : ℝ) (hs : s ∈ Icc α (α+8*r)) :
      |lineGap f α b h t - lineGap f α b h s| ≤ √Ω := by
    refine Real.abs_le_sqrt ?_
    have a1 := incr_sq hD ht hs
    have a2 : (b*(t-s))^2 ≤ (8*r)^2 := by
      refine sq_le_sq' ?_ ?_ <;> nlinarith [ht.1, ht.2, hs.1, hs.2]
    have e : lineGap f α b h t - lineGap f α b h s = b*(t-s) - (f t - f s) := by
      unfold lineGap; ring
    rw [e]
    rw [add_sub_cancel_left] at a1
    nlinarith [sq_nonneg (b*(t-s) + (f t - f s))]
  have hW : Continuous (lineGap f α b h) := by unfold lineGap; fun_prop
  have key (s : ℝ) (hs : |s| = 1) : s*lineGap f α b h t ≤ √Ω := by
    refine le_of_mul_le_mul_right ?_ hI0
    have e : s*lineGap f α b h t*I = ∫ x in (0:ℝ)..1, cutoff α r x *
        (s*(lineGap f α b h t - lineGap f α b h x)) := by
      have e1 : (fun x => cutoff α r x * (s*(lineGap f α b h t - lineGap f α b h x))) =
          fun x => s*lineGap f α b h t*cutoff α r x -
            s*(cutoff α r x * lineGap f α b h x) := by ext x; ring
      rw [e1, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hz, mul_zero, sub_zero]
    rw [e, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ => ?_
    rw [mul_comm (√Ω)]
    by_cases hx : x ∈ Icc α (α+8*r)
    · refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (cutoff_mem hr x).1
      rw [abs_mul, hs, one_mul]; exact hinc x hx
    · rw [cutoff_out hr (by by_contra! h; exact hx ⟨h.1.le, h.2.le⟩), zero_mul, zero_mul]
  have hΩ : 0 ≤ Ω := by
    have : 0 ≤ ∫ x in α..(α+8*r), (Ioc (0:ℝ) 1).indicator (deriv f) x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
    positivity
  have k1 := key 1 (by norm_num)
  have k2 := key (-1) (by norm_num)
  rw [← Real.sq_sqrt hΩ]
  exact sq_le_sq' (by linarith) (by linarith)

/-! ### The distance -/

/-- **The size of a change** that vanishes outside a short interval. -/
theorem change_size {ψ : ℝ → ℝ} {β A : ℝ} (h : H1Density f)
    (hψ : AbsolutelyContinuousOnInterval ψ 0 1) (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1)
    (h0 : ∀ t, t ≤ α ∨ β ≤ t → ψ t = 0) (h2 : ∀ t, |ψ t| ≤ 2)
    (hd : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), x ∈ Ioo α β → deriv ψ x ^ 2 ≤ A + 4*deriv f x ^ 2) :
    IntervalIntegrable (fun x => deriv ψ x ^ 2) volume 0 1 ∧
      (∫ x in (0:ℝ)..1, ψ x ^ 2) + (∫ x in (0:ℝ)..1, deriv ψ x ^ 2) ≤
        (4+A)*(β-α) + 4*∫ x in α..β, deriv f x ^ 2 := by
  have hsub : uIcc α β ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hαβ, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hα hβ
  have hint {g : ℝ → ℝ} (hg : IntervalIntegrable g volume α β) :
      IntervalIntegrable ((Ioc α β).indicator g) volume 0 1 ∧
        ∫ x in (0:ℝ)..1, (Ioc α β).indicator g x = ∫ x in α..β, g x := by
    have hs : Ioc α β ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc hα hβ
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ).mp hg).integrable_indicator
        measurableSet_Ioc).integrableOn
    · rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hαβ,
        setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hs]
  have hi1 : IntervalIntegrable (fun x => A + 4*deriv f x ^ 2) volume α β :=
    intervalIntegrable_const.add ((h.sq.mono_set hsub).const_mul 4)
  obtain ⟨j1, j2⟩ := hint hi1
  obtain ⟨j3, j4⟩ := hint (g := fun _ => (4:ℝ)) intervalIntegrable_const
  have hb : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1),
      deriv ψ x ^ 2 ≤ (Ioc α β).indicator (fun x => A + 4*deriv f x ^ 2) x := by
    filter_upwards [hd, ae_restrict_of_ae (Measure.ae_ne volume α),
      ae_restrict_of_ae (Measure.ae_ne volume β)] with x hx n1 n2
    by_cases hxJ : x ∈ Ioo α β
    · rw [indicator_of_mem (Ioo_subset_Ioc_self hxJ)]; exact hx hxJ
    · rw [indicator_of_notMem fun h : x ∈ Ioc α β => hxJ ⟨h.1, h.2.lt_of_ne n2⟩]
      have : ψ =ᶠ[𝓝 x] fun _ => 0 := by
        rcases lt_or_gt_of_ne n1 with h3 | h3
        · filter_upwards [Iio_mem_nhds h3] with t ht using h0 t (.inl (le_of_lt ht))
        · have h4 : β < x := (not_lt.mp fun h5 => hxJ ⟨h3, h5⟩).lt_of_ne n2.symm
          filter_upwards [Ioi_mem_nhds h4] with t ht using h0 t (.inr (le_of_lt ht))
      rw [this.deriv_eq]; simp
  have hs : IntervalIntegrable (fun x => deriv ψ x ^ 2) volume 0 1 := by
    refine j1.mono_fun ((measurable_deriv _).pow_const 2).aestronglyMeasurable ?_
    rw [uIoc_of_le zero_le_one]
    filter_upwards [hb] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    exact hx.trans (le_abs_self _)
  refine ⟨hs, ?_⟩
  have h3 := intervalIntegral.integral_mono_ae_restrict zero_le_one hs j1
    (by rw [← restrict_Ioc_eq_restrict_Icc]; exact hb)
  have h4 := intervalIntegral.integral_mono_on zero_le_one
    ((hψ.continuousOn.pow 2).intervalIntegrable) j3 fun x _ => by
      change ψ x ^ 2 ≤ _
      by_cases hx : x ∈ Ioc α β
      · rw [indicator_of_mem hx]
        have := abs_le.mp (h2 x)
        nlinarith
      · rw [indicator_of_notMem hx, h0 x (by
          by_contra! h; exact hx ⟨h.1, h.2.le⟩)]
        norm_num
  rw [j2, intervalIntegral.integral_add intervalIntegrable_const
    ((h.sq.mono_set hsub).const_mul 4), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul] at h3
  rw [j4, intervalIntegral.integral_const, smul_eq_mul] at h4
  simp only [Pi.pow_apply] at h4
  linarith

/-- An interval with little energy, on which f is close to one. -/
theorem quiet_piece (H : H1Density f) (hD : Dens f ((Ioc (0:ℝ) 1).indicator (deriv f))) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1/16 ∧ ∀ m : ℕ, 1 ≤ m → ∃ α : ℝ, 0 ≤ α ∧ α + 8*(u/m) ≤ 1 ∧
      (∀ t ∈ Icc α (α+8*(u/m)), |f t - 1| ≤ 1/8) ∧
      ∫ x in α..(α+8*(u/m)), deriv f x ^ 2 ≤ (∫ x in (0:ℝ)..1, deriv f x ^ 2)/m := by
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope (prim f) f zero_lt_one
    (prim_cont hD.cont).continuousOn fun x _ => prim_deriv hD.cont x
  rw [hD.prim_one, prim_zero, sub_zero, div_one] at he
  obtain ⟨ρ, hρ, hc⟩ := Metric.continuous_iff.mp hD.cont y (1/8) (by norm_num)
  have hy1 := sub_pos.mpr hy.2
  let u := min (min (ρ/2) (1-y)/8) (1/16)
  have hu : 0 < u := by positivity
  have hu1 : 8*u ≤ min (ρ/2) (1-y) := by
    have : u ≤ min (ρ/2) (1-y)/8 := min_le_left _ _
    linarith
  have hu2 := hu1.trans (min_le_left _ _)
  have hu3 := hu1.trans (min_le_right _ _)
  refine ⟨u, hu, min_le_right _ _, fun m hm => ?_⟩
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  set w := 8*(u/m) with hw
  have hw0 : 0 < w := by positivity
  have hwm : m*w = 8*u := by rw [hw]; field_simp
  let a (i : ℕ) : ℝ := y + i*w
  have ha0 (i : ℕ) : y ≤ a i := le_add_of_nonneg_right (by positivity)
  have ha (i : ℕ) : a (i+1) = a i + w := by simp only [a]; push_cast; ring
  have ham (i : ℕ) (hi : i ≤ m) : a i ≤ y + 8*u := by
    have := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ m by exact_mod_cast hi) hw0.le
    simp only [a]; linarith
  have hsub {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
      IntervalIntegrable (fun x => deriv f x ^ 2) volume p q :=
    H.sq.mono_set (uIcc_sub_unit hp hpq hq)
  obtain ⟨i, hi, h1⟩ : ∃ i ∈ Finset.range m, ∫ x in a i..a (i+1), deriv f x ^ 2 ≤
      (∫ x in (0:ℝ)..1, deriv f x ^ 2)/m := by
    refine Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr (by omega)) ?_
    rw [intervalIntegral.sum_integral_adjacent_intervals fun i hi => hsub (hy.1.le.trans (ha0 i))
      (by rw [ha]; linarith) ((ham (i+1) hi).trans (by linarith)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hm0.ne']
    exact intervalIntegral.integral_mono_interval (hy.1.le.trans (ha0 0))
      ((show a 0 = y by simp [a]).trans_le (ha0 m)) ((ham m le_rfl).trans (by linarith))
      (Eventually.of_forall fun _ => sq_nonneg _) H.sq
  have hi := Finset.mem_range.mp hi
  rw [ha] at h1
  have h2 := ham (i+1) hi
  rw [ha] at h2
  refine ⟨a i, hy.1.le.trans (ha0 i), by linarith, fun t ht => ?_, h1⟩
  have h3 := hc t (by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1, ha0 i])]; linarith [ht.2])
  rw [Real.dist_eq, he] at h3
  exact h3.le

/-- **The base density.** For every large m there is a density f₁ with a linear piece of slope b and
length 4u/m such that f₁ and all its small changes on this piece are close to f. -/
theorem flat_near (H : H1Density f) (he : ext f = f) (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ u C : ℝ, 0 < u ∧ 0 < C ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∃ (f₁ : ℝ → ℝ) (lo k : ℝ),
      Flat f₁ lo (u/m) b k ∧ ∫ x in (0:ℝ)..1, deriv f₁ x ^ 2 ≤ C ∧
      ∀ φ : ℝ → ℝ, LipschitzWith 1 φ → (∀ t, |φ t| ≤ 1) →
        (∀ t, t ≤ lo ∨ lo+4*(u/m) ≤ t → φ t = 0) →
        (∫ x in (0:ℝ)..1, (f₁ x + φ x - f x)^2) +
          (∫ x in (0:ℝ)..1, (deriv (fun x => f₁ x + φ x) x - deriv f x)^2) ≤ C/m := by
  have hD : Dens f ((Ioc (0:ℝ) 1).indicator (deriv f)) := by have := H.dens; rwa [he] at this
  obtain ⟨u, hu, hu1, hp⟩ := quiet_piece H hD
  have hE : 0 ≤ ∫ x in (0:ℝ)..1, deriv f x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  set E := ∫ x in (0:ℝ)..1, deriv f x ^ 2
  let A := 16*E/u + 128
  have hA : 0 < A := by positivity
  let C₀ := 8*u*(12+4*A) + 4*E
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨u, 2*E + 2*C₀, hu, by positivity, max 1 ⌈64*u*A⌉₊, le_max_left _ _, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hm1' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0:ℝ) < m := by linarith
  have hmA : 64*u*A ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  obtain ⟨α, hα, hα1, hf1, he1⟩ := hp m hm1
  set r := u/m with hrd
  have hr : 0 < r := by positivity
  have hrm : r*m = u := by rw [hrd]; field_simp
  have hr1 : r ≤ 1/16 := (div_le_self hu.le hm1').trans hu1
  have hrA : r*A ≤ 1/64 := by rw [hrd, div_mul_eq_mul_div, div_le_iff₀ hm0]; linarith
  obtain ⟨h, hz, hW⟩ := exists_height hD hb hb1 hr hα hα1
  set W := lineGap f α b h with hWd
  -- the size of the change
  have hWA (t : ℝ) (ht : t ∈ Icc α (α+8*r)) : W t ^ 2 ≤ r^2*A := by
    refine (hW t ht).trans ?_
    have e1 : ∫ x in α..(α+8*r), (Ioc (0:ℝ) 1).indicator (deriv f) x ^ 2 =
        ∫ x in α..(α+8*r), deriv f x ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le
        (by linarith)]
      exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by
        simp only [indicator_of_mem (Ioc_subset_Ioc hα hα1 hx)]
    have e2 : r^2*A = 16*r*(E/m) + 128*r^2 := by simp only [A, hrd]; field_simp
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left he1 (show 0 ≤ 16*r by positivity)
    linarith
  have hW8 (t : ℝ) (ht : t ∈ Icc α (α+8*r)) : |W t| ≤ 1/8 := by
    refine abs_le_of_sq_le_sq ((hWA t ht).trans ?_) (by norm_num)
    have := mul_le_mul hr1 hrA (by positivity) (by norm_num)
    linarith
  have hin {t : ℝ} (ht : t ∉ Icc α (α+8*r)) : t ≤ α ∨ α+8*r ≤ t := by
    by_contra! h; exact ht ⟨h.1.le, h.2.le⟩
  have hcW (t : ℝ) : |cutoff α r t * W t| ≤ 1/8 := by
    by_cases ht : t ∈ Icc α (α+8*r)
    · obtain ⟨c0, c1⟩ := cutoff_mem (α := α) hr t
      rw [abs_mul, abs_of_nonneg c0]
      exact (mul_le_of_le_one_left (abs_nonneg _) c1).trans (hW8 t ht)
    · rw [cutoff_out hr (hin ht), zero_mul, abs_zero]; norm_num
  have hWac : AbsolutelyContinuousOnInterval W 0 1 := by
    have h1 : LipschitzWith b.toNNReal fun t => h + b*(t-α) :=
        LipschitzWith.of_dist_le' fun s t => by
      rw [Real.dist_eq, Real.dist_eq, show h + b*(s-α) - (h + b*(t-α)) = b*(s-t) by ring, abs_mul,
        abs_of_pos hb]
    exact (lip_ac h1 0 1).sub H.ac
  have hcac := lip_ac (cutoff_lip (α := α) hr) 0 1
  have size (φ : ℝ → ℝ) (h1 : LipschitzWith 1 φ) (h2 : ∀ t, |φ t| ≤ 1)
      (h3 : ∀ t, t ≤ α+2*r ∨ α+2*r+4*r ≤ t → φ t = 0) :
      AbsolutelyContinuousOnInterval (fun t => cutoff α r t * W t + φ t) 0 1 ∧
      IntervalIntegrable (fun x => deriv (fun t => cutoff α r t * W t + φ t) x ^ 2) volume 0 1 ∧
      (∫ x in (0:ℝ)..1, (cutoff α r x * W x + φ x)^2) +
        (∫ x in (0:ℝ)..1, deriv (fun t => cutoff α r t * W t + φ t) x ^ 2) ≤ C₀/m := by
    have hac := (hcac.mul hWac).add (lip_ac h1 0 1)
    obtain ⟨g1, g2⟩ := change_size (A := 4*A+8) H hac hα (show α ≤ α+8*r by linarith) hα1
      (fun t ht => by
        change cutoff α r t * W t + φ t = 0
        rw [cutoff_out hr ht, h3 t (ht.imp (by intro; linarith) (by intro; linarith))]; ring)
      (fun t => by
        change |cutoff α r t * W t + φ t| ≤ 2
        linarith [abs_add_le (cutoff α r t * W t) (φ t), hcW t, h2 t]) (by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [H.ac.ae_differentiableAt, h1.ae_differentiableAt_real,
          (cutoff_lip (α := α) hr).ae_differentiableAt_real] with x d1 d2 d3 hx hxJ
        have d1 := (d1 (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hx)).hasDerivAt
        have d4 : HasDerivAt W (b - deriv f x) x := by
          refine ((((hasDerivAt_id x).sub_const α).const_mul b).const_add h).sub d1
            |>.congr_deriv ?_
          simp
        have d5 := (d3.hasDerivAt.mul d4).add d2.hasDerivAt
        have d6 : deriv (fun t => cutoff α r t * W t + φ t) x =
            deriv (cutoff α r) x * W x + cutoff α r x * (b - deriv f x) + deriv φ x := d5.deriv
        change deriv (fun t => cutoff α r t * W t + φ t) x ^ 2 ≤ _
        rw [d6]
        have c1 : (deriv (cutoff α r) x * W x)^2 ≤ A := by
          have a1 := norm_deriv_le_of_lipschitz (cutoff_lip (α := α) hr) (x₀ := x)
          rw [Real.coe_toNNReal _ (by positivity)] at a1
          have a2 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) a1 2)
            (hWA x (Ioo_subset_Icc_self hxJ)) (sq_nonneg _) (by positivity)
          rw [Real.norm_eq_abs, sq_abs, ← mul_pow] at a2
          refine a2.trans_eq ?_
          field_simp
        have c2 : (cutoff α r x * b)^2 ≤ 1 := by
          obtain ⟨c0, c1⟩ := cutoff_mem (α := α) hr x
          exact pow_le_one₀ (by positivity)
            ((mul_le_mul c1 hb1 hb.le zero_le_one).trans_eq (one_mul _))
        have c3 : (cutoff α r x * deriv f x)^2 ≤ deriv f x ^ 2 := by
          obtain ⟨c0, c1⟩ := cutoff_mem (α := α) hr x
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ c0 c1)
        have c4 := lip_deriv h1 x
        set p := deriv (cutoff α r) x * W x
        set q := cutoff α r x * b
        set s := cutoff α r x * deriv f x
        set v := deriv φ x
        have e : p + cutoff α r x * (b - deriv f x) + v = p + q - s + v := by
          simp only [q, s]; ring
        rw [e]
        nlinarith [sq_nonneg (p-q), sq_nonneg (p+s), sq_nonneg (p-v), sq_nonneg (q+s),
          sq_nonneg (q-v), sq_nonneg (s+v)])
    refine ⟨hac, g1, g2.trans ?_⟩
    have e : C₀/m = (4+(4*A+8))*(α+8*r-α) + 4*(E/m) := by
      simp only [C₀, hrd]; field_simp; ring
    rw [e]; linarith
  -- the base density
  let f₁ (t : ℝ) := f t + cutoff α r t * W t
  have hzero : LipschitzWith 1 fun _ : ℝ => (0:ℝ) := LipschitzWith.const' 0
  obtain ⟨k1, k2, k3⟩ := size (fun _ => 0) hzero (by simp) fun _ _ => rfl
  simp only [add_zero] at k1 k2 k3
  have hbase : ∀ t ∈ Icc α (α+8*r), 3/4 ≤ f₁ t ∧ f₁ t ≤ 3/2 := fun t ht => by
    have a1 := abs_le.mp (hf1 t ht)
    have a2 := abs_le.mp (hcW t)
    simp only [f₁]
    constructor <;> linarith
  obtain ⟨h1, h2⟩ := add_h1 H k1 k2 hz fun t _ => by
    by_cases ht : t ∈ Icc α (α+8*r)
    · have := (hbase t ht).1; simp only [f₁] at this; linarith
    · rw [cutoff_out hr (hin ht), zero_mul, add_zero]; exact hD.nonneg t
  have hsub {t : ℝ} (ht : t ∈ Icc (α+2*r) (α+2*r+4*r)) : t ∈ Icc α (α+8*r) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨f₁, α+2*r, h + b*(2*r), ⟨h1, ?_, by linarith, hr, by linarith, by linarith,
    fun t ht => ?_, fun t ht => (hbase t (hsub ht)).1, fun t ht => (hbase t (hsub ht)).2⟩, ?_, ?_⟩
  · funext t
    have e : f (clip t) = f t := congrFun he t
    change f (clip t) + cutoff α r (clip t) * W (clip t) = f t + cutoff α r t * W t
    rw [e]
    rcases le_total t 0 with h | h
    · rw [clip_of_le h, cutoff_out hr (.inl hα), cutoff_out hr (.inl (h.trans hα))]; ring
    rcases le_total t 1 with h' | h'
    · rw [clip_of_mem h h']
    · rw [clip_of_ge h', cutoff_out hr (.inr hα1), cutoff_out hr (.inr (hα1.trans h'))]; ring
  · simp only [f₁]
    rw [cutoff_one hr ⟨ht.1, by linarith [ht.2]⟩, hWd, lineGap]; ring
  · have h3 : 0 ≤ ∫ x in (0:ℝ)..1, (cutoff α r x * W x)^2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
    have h4 : C₀/m ≤ C₀ := div_le_self hC₀.le hm1'
    refine h2.trans ?_
    linarith
  · intro φ p1 p2 p3
    obtain ⟨q1, -, q3⟩ := size φ p1 p2 p3
    have e0 : (fun x => f₁ x + φ x) = fun x => f x + (cutoff α r x * W x + φ x) := by
      ext x; simp only [f₁]; ring
    have e1 : ∫ x in (0:ℝ)..1, (f₁ x + φ x - f x)^2 =
        ∫ x in (0:ℝ)..1, (cutoff α r x * W x + φ x)^2 := by
      congr 1; ext x; simp only [f₁]; ring
    have e2 : ∫ x in (0:ℝ)..1, (deriv (fun x => f₁ x + φ x) x - deriv f x)^2 =
        ∫ x in (0:ℝ)..1, deriv (fun t => cutoff α r t * W t + φ t) x ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        e0]
      refine integral_congr_ae ?_
      filter_upwards [deriv_change H.ac q1] with x hx
      rw [hx, add_sub_cancel_left]
    rw [e1, e2]
    refine q3.trans (div_le_div_of_nonneg_right (by linarith) hm0.le)

end OracleCount.NoUniform
