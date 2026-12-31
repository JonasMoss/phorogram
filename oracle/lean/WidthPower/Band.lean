module
public import WidthPower.Swap
public import Penalised.FastCross
import Mathlib.Tactic

/-! On a narrow band of heights around v, the generator of a power is close to a multiple of
the square. The difference is summed over cells with a small error. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised
open Penalised.Extreme.Fast (localTerm variationCost)
open Penalised.Extreme.Fast.Bias (phi psi)

variable {a v x y l u L U κ N w g : ℝ} {f g₀ : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ}

/-- The generator of the power a minus the matching multiple of the square. -/
def gapP (a v x : ℝ) := phi a x - v^(a-1)*phi 1 x
def gapQ (a v x : ℝ) := psi a x - v^(a-1)*psi 1 x

/-- The band [L,U] of heights, on which the second derivatives nearly agree. -/
structure Band (a v κ L U : ℝ) : Prop where
  a0 : 0 ≤ a
  pos : 0 < L
  le : L ≤ U
  close : ∀ y ∈ Icc L U, |y^(a-1)-v^(a-1)| ≤ κ

theorem Band.nonneg (h : Band a v κ L U) : 0 ≤ κ :=
  (abs_nonneg _).trans (h.close L ⟨le_rfl,h.le⟩)

theorem gapP_deriv (hx : 0 < x) : HasDerivAt (gapP a v) (gapQ a v x) x :=
  (Extreme.Fast.Bias.phi_deriv hx a).sub ((Extreme.Fast.Bias.phi_deriv hx 1).const_mul _)

theorem gapQ_deriv (ha : 0 ≤ a) (hx : 0 < x) :
    HasDerivAt (gapQ a v) (2*(x^(a-1)-v^(a-1))) x := by
  have h := (Extreme.Fast.Bias.psi_deriv ha hx).sub
    ((Extreme.Fast.Bias.psi_deriv zero_le_one hx).const_mul (v^(a-1)))
  exact h.congr_deriv (by rw [sub_self,rpow_zero]; ring)

/-- Remainder of the first-order expansion at c. -/
def gapR (a v x c : ℝ) := gapP a v x - gapP a v c - gapQ a v c*(x-c)

theorem Band.res (h : Band a v κ L U) (hx : x ∈ Icc L U) (hy : y ∈ Icc L U) :
    |gapR a v x y| ≤ κ*(x-y)^2 := by
  have key (s : ℝ) (hs : |s| ≤ 1) : -κ*(x-y)^2 ≤ s*gapR a v x y :=
    Extreme.Fast.Bias.general_curvature (H := fun y => y^(a-1)-v^(a-1))
      (fun _ h => gapP_deriv h) (fun _ hy => gapQ_deriv h.a0 hy) (h.pos.trans_le hx.1)
      (h.pos.trans_le hy.1) s fun t ht => by
        have h1 := h.close t (uIcc_subset_Icc hx hy ht)
        have h2 : |s*(t^(a-1)-v^(a-1))| ≤ κ := by
          rw [abs_mul]
          exact (mul_le_mul hs h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact (abs_le.mp h2).1
  have h1 := key 1 (by simp)
  have h2 := key (-1) (by simp)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Band.lip (h : Band a v κ L U) (hx : x ∈ Icc L U) (hy : y ∈ Icc L U) :
    |gapQ a v x-gapQ a v y| ≤ 2*κ*|x-y| := by
  have := (convex_Icc L U).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := gapQ a v) (C := 2*κ) (fun t (ht : t ∈ Icc L U) => (gapQ_deriv (v := v) h.a0
      (h.pos.trans_le ht.1)).hasDerivWithinAt) (fun t ht => by
        rw [Real.norm_eq_abs,abs_mul,abs_two]
        exact mul_le_mul_of_nonneg_left (h.close t ht) zero_le_two) hy hx
  simpa [Real.norm_eq_abs] using this

/-- Projection to the band. -/
def clip (L U y : ℝ) := max L (min y U)

theorem clip_mem_band (h : L ≤ U) (y : ℝ) : clip L U y ∈ Icc L U :=
  ⟨le_max_left _ _,max_le h (min_le_right _ _)⟩

theorem clip_eq (h : y ∈ Icc L U) : clip L U y = y := by
  rw [clip,min_eq_left h.2,max_eq_right h.1]

theorem clip_lip (x y : ℝ) : |clip L U x-clip L U y| ≤ |x-y| := by
  have h1 := abs_max_sub_max_le_max L (min x U) L (min y U)
  have h2 := abs_min_sub_min_le_max x U y U
  simp only [sub_self,abs_zero] at h1 h2
  exact h1.trans (max_le (abs_nonneg _) (h2.trans (max_le le_rfl (abs_nonneg _))))

theorem clip_cont : Continuous (clip L U) := by unfold clip; fun_prop

theorem Band.contQ (h : Band a v κ L U) : Continuous fun y => gapQ a v (clip L U y) :=
  continuous_iff_continuousAt.mpr fun y =>
    ((gapQ_deriv h.a0 (h.pos.trans_le (clip_mem_band h.le y).1)).continuousAt.comp
      clip_cont.continuousAt : _)

theorem Band.contP (h : Band a v κ L U) : Continuous fun y => gapP a v (clip L U y) :=
  continuous_iff_continuousAt.mpr fun y =>
    ((gapP_deriv (h.pos.trans_le (clip_mem_band h.le y).1)).continuousAt.comp
      clip_cont.continuousAt : _)

theorem dens_ac (hf : Dens f g₀) (l u : ℝ) : AbsolutelyContinuousOnInterval f l u := by
  have h1 : AbsolutelyContinuousOnInterval (fun x => f l + ∫ t in l..x, g₀ t) l u :=
    ((LipschitzWith.const (f l)).lipschitzOnWith (s := uIcc l u)
      |>.absolutelyContinuousOnInterval).add
      ((hf.int l u).absolutelyContinuousOnInterval_intervalIntegral (c := l) (by simp))
  exact h1.congr fun x _ => by dsimp only; rw [← hf.ftc l x]; ring

theorem dens_deriv (hf : Dens f g₀) (l u : ℝ) : ∀ᵐ x : ℝ, x ∈ uIcc l u → HasDerivAt f (g₀ x) x := by
  filter_upwards [(hf.int l u).ae_hasDerivAt_integral] with x hx hm
  have h := (hx hm l (by simp)).const_add (f l)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  dsimp only; rw [← hf.ftc l y]; ring

/-- The test function and the size of its derivative. -/
theorem Band.test (h : Band a v κ L U) (hf : Dens f g₀) (hl : l < u) :
    AbsolutelyContinuousOnInterval (fun x => gapQ a v (clip L U (f x))) l u ∧
    variationCost (fun x => gapQ a v (clip L U (f x))) (l,u) ≤ 2*κ*∫ x in l..u, |g₀ x| := by
  have hk := h.nonneg
  let F := fun x => gapQ a v (clip L U (f x))
  have hlip (x y : ℝ) : |F x-F y| ≤ 2*κ*|f x-f y| :=
    (h.lip (clip_mem_band h.le _) (clip_mem_band h.le _)).trans
      (mul_le_mul_of_nonneg_left (clip_lip _ _) (by positivity))
  have hac : AbsolutelyContinuousOnInterval F l u := by
    have hL : LipschitzWith ⟨2*κ,by positivity⟩ fun y => gapQ a v (clip L U y) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [Real.dist_eq,Real.dist_eq]
        exact (h.lip (clip_mem_band h.le _) (clip_mem_band h.le _)).trans
          (mul_le_mul_of_nonneg_left (clip_lip _ _) (by positivity))
    exact hL.comp_absolutelyContinuousOnInterval (dens_ac hf l u)
  refine ⟨hac,?_⟩
  unfold variationCost
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_ae_restrict hl.le hac.intervalIntegrable_deriv.abs
    ((hf.int l u).abs.const_mul _) ?_
  rw [EventuallyLE,ae_restrict_iff' measurableSet_Icc]
  filter_upwards [dens_deriv hf l u,hac.ae_differentiableAt] with x h1 h2 hx
  have hx' : x ∈ uIcc l u := by rwa [uIcc_of_le hl.le]
  have d1 := (hasDerivAt_iff_tendsto_slope.mp (h1 hx')).abs.const_mul (2*κ)
  have d2 := (hasDerivAt_iff_tendsto_slope.mp (h2 hx').hasDerivAt).abs
  refine le_of_tendsto_of_tendsto d2 d1 (Eventually.of_forall fun y => ?_)
  simp only [slope_def_field,abs_div]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hlip y x) (abs_nonneg _)

/-- The part of the sum that does not depend on the partition. -/
def common (a v L U : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (x : ℝ) : ℝ :=
  (∑ i, if X i < x then gapQ a v (clip L U (f (X i))) else 0) -
    n*(∫ t in (0:ℝ)..x, f t*gapQ a v (clip L U (f t))) + n*∫ t in (0:ℝ)..x, gapP a v (clip L U (f t))

theorem common_sub (h : Band a v κ L U) (hf : Continuous f) (hl : l ≤ u) :
    common a v L U f X u-common a v L U f X l =
      (∑ i, if l ≤ X i ∧ X i < u then gapQ a v (clip L U (f (X i))) else 0) -
      n*(∫ t in l..u, f t*gapQ a v (clip L U (f t))) + n*∫ t in l..u, gapP a v (clip L U (f t)) := by
  have c1 : Continuous fun t => f t*gapQ a v (clip L U (f t)) := hf.mul (h.contQ.comp hf)
  have c2 : Continuous fun t => gapP a v (clip L U (f t)) := h.contP.comp hf
  rw [← intervalIntegral.integral_interval_sub_left (c1.intervalIntegrable 0 u)
    (c1.intervalIntegrable 0 l),← intervalIntegral.integral_interval_sub_left
    (c2.intervalIntegrable 0 u) (c2.intervalIntegrable 0 l)]
  have hs : (∑ i, if l ≤ X i ∧ X i < u then gapQ a v (clip L U (f (X i))) else 0) =
      (∑ i, if X i < u then gapQ a v (clip L U (f (X i))) else 0) -
      ∑ i, if X i < l then gapQ a v (clip L U (f (X i))) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : X i < l
    · simp [h1,h1.trans_le hl,h1.not_ge]
    · simp [h1,not_lt.mp h1]
  rw [hs]
  unfold common
  ring

end OracleCount.WidthPower
