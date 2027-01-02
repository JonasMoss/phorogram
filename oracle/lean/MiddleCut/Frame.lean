import MiddleCut.GoodBlock
import Greedy.GrownTheorem

/-! # Blocks of twice the locally best width

`Blocks`: for every sample size n the cuts b n 0 < … < b n (k n) divide [0,1], and n f'² ρ³ / f is
uniformly close to 48, where ρ is the width of the block. Two equal bins in such a block have the width
(6 f / (n f'²))^(1/3), which is the best one. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace MiddleCut
open OracleCount GrownTree

variable {f : ℝ → ℝ} {k : ℕ → ℕ} {b : ℕ → ℕ → ℝ}

/-- The slope of f on [0,1]. -/
abbrev slope (f : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin f (Icc 0 1) x

structure Blocks (f : ℝ → ℝ) (k : ℕ → ℕ) (b : ℕ → ℕ → ℝ) : Prop where
  zero : ∀ n, b n 0 = 0
  one : ∀ n, b n (k n) = 1
  lt : ∀ n, ∀ i < k n, b n i < b n (i+1)
  width : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i < k n,
    |n*slope f (b n i)^2*(b n (i+1) - b n i)^3 - 48*f (b n i)| ≤ ε

theorem Blocks.mono (H : Blocks f k b) (n : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k n) : b n i ≤ b n j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (H.lt n j (by omega)).le

theorem Blocks.strict (H : Blocks f k b) (n : ℕ) {i j : ℕ} (hij : i < j) (hj : j ≤ k n) : b n i < b n j :=
  (H.lt n i (by omega)).trans_le (H.mono n hij hj)

theorem Blocks.mem (H : Blocks f k b) (n : ℕ) {i : ℕ} (hi : i ≤ k n) : b n i ∈ Icc (0:ℝ) 1 :=
  ⟨(H.zero n).symm.trans_le (H.mono n (Nat.zero_le _) hi), (H.mono n hi le_rfl).trans_eq (H.one n)⟩

/-- Over a short distance the slope is nearly constant. -/
theorem modulus (hf : SmoothDensity f) {ζ : ℝ} (hζ : 0 < ζ) : ∃ Δ > 0, ∀ l ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc l 1, x - l ≤ Δ →
    |slope f x - slope f l| ≤ ζ ∧ |f x - f l| ≤ ζ ∧ |f x - (f l + slope f l*(x-l))| ≤ ζ*(x-l) := by
  have hc : ContinuousOn (slope f) (Icc 0 1) := hf.smooth.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have u1 := isCompact_Icc.uniformContinuousOn_of_continuous hc
  have u2 := isCompact_Icc.uniformContinuousOn_of_continuous hf.smooth.continuousOn
  obtain ⟨a, ha, h1⟩ := Metric.uniformContinuousOn_iff_le.mp u1 ζ hζ
  obtain ⟨c, hc', h2⟩ := Metric.uniformContinuousOn_iff_le.mp u2 ζ hζ
  refine ⟨min a c, lt_min ha hc', fun l hl x hx hd => ?_⟩
  have mx : x ∈ Icc (0:ℝ) 1 := ⟨hl.1.trans hx.1, hx.2⟩
  have dx : dist x l = x - l := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
  have s1 {y : ℝ} (hy : y ∈ Icc l x) : |slope f y - slope f l| ≤ ζ := by
    refine h1 y ⟨hl.1.trans hy.1, hy.2.trans mx.2⟩ l hl ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    linarith [hy.2, min_le_left a c]
  refine ⟨s1 ⟨hx.1, le_rfl⟩, h2 x mx l hl (by rw [dx]; exact hd.trans (min_le_right _ _)), ?_⟩
  have sub : Icc l x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hl.1 mx.2
  have dif : ∀ y ∈ Icc l x, HasDerivWithinAt (fun y => f y - slope f l*(y-l)) (slope f y - slope f l) (Icc l x) y := fun y hy => by
    have a1 := ((hf.smooth.differentiableOn one_ne_zero) y (sub hy)).hasDerivWithinAt.mono sub
    have a2 : HasDerivWithinAt (fun y => slope f l*(y-l)) (slope f l) (Icc l x) y := by
      simpa using ((hasDerivWithinAt_id y (Icc l x)).sub_const l).const_mul (slope f l)
    exact a1.sub a2
  have := (convex_Icc l x).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ζ) dif (fun y hy => s1 hy)
    (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] at this
  refine Eq.trans_le ?_ this
  congr 1; ring

/-- The bounds used below. -/
theorem bounds (hf : SmoothDensity f) (hs : ∀ x ∈ Icc (0:ℝ) 1, slope f x ≠ 0) : ∃ s₀ v₀ S V : ℝ, 0 < s₀ ∧ 0 < v₀ ∧
    ∀ x ∈ Icc (0:ℝ) 1, s₀ ≤ |slope f x| ∧ v₀ ≤ f x ∧ |slope f x| ≤ S ∧ f x ≤ V := by
  have hc : ContinuousOn (slope f) (Icc 0 1) := hf.smooth.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨v₀, h1, h2⟩ := hf.lower
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc.abs
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.abs
  obtain ⟨z, hz, hmax'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf.smooth.continuousOn
  exact ⟨|slope f x|, v₀, |slope f y|, f z, abs_pos.mpr (hs x hx), h1, fun u hu => ⟨hmin hu, h2 u hu, hmax hu, hmax' hu⟩⟩

/-- All blocks become short. -/
theorem Blocks.short (H : Blocks f k b) (hf : SmoothDensity f) (hs : ∀ x ∈ Icc (0:ℝ) 1, slope f x ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ᶠ n : ℕ in atTop, ∀ i < k n, b n (i+1) - b n i ≤ Δ := by
  obtain ⟨s₀, v₀, S, V, h1, h2, h3⟩ := bounds hf hs
  have big : ∀ᶠ n : ℕ in atTop, 48*V + 1 < n*(s₀^2*Δ^3) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)).eventually_gt_atTop _
  filter_upwards [H.width 1 one_pos, big] with n a1 a2 i hi
  by_contra hc; push Not at hc
  have m := h3 _ (H.mem n hi.le)
  have a3 := (abs_le.mp (a1 i hi)).2
  have a4 : s₀^2 ≤ slope f (b n i)^2 := by rw [← sq_abs (slope f _)]; exact pow_le_pow_left₀ h1.le m.1 2
  have a5 : (n:ℝ)*(s₀^2*Δ^3) ≤ n*slope f (b n i)^2*(b n (i+1) - b n i)^3 := by rw [mul_assoc]; gcongr
  linarith [m.2.2.2]

end MiddleCut
