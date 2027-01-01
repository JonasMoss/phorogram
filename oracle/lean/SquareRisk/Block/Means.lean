module

public import SquareRisk.Block.Dens
public import RoughRisk.Block.Means

/-! # Bias and means near a point with a slope, without a bound for f

The statements and proofs are those of `RoughRisk.Block.Means`, for `LDens f`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Block
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk

variable {f : ℝ → ℝ} {d x l r : ℝ} {T k : ℕ}

theorem cell_line_int (h : LDens f) (x d a b : ℝ) :
    IntervalIntegrable (fun y => (f y - lineAt f x d y)^2) volume a b := by
  have h1 : IntervalIntegrable (fun y => 2*f y^2 + 2*lineAt f x d y^2) volume a b :=
    ((by simpa using h.sq_int 0 a b : IntervalIntegrable (fun y => f y^2) volume a b).const_mul
      2).add ((((lineAt_cont f x d).pow 2).intervalIntegrable a b).const_mul 2)
  refine h1.mono_fun ((h.meas.sub (lineAt_cont f x d).measurable).pow_const
    2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  change ‖(f y - lineAt f x d y)^2‖ ≤ ‖2*f y^2 + 2*lineAt f x d y^2‖
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (f y + lineAt f x d y)]

/-- The distance to the line on a part of the block of x. -/
theorem part_le (h : LDens f) (hx : 0 ≤ x) {n : ℕ} (hN : 0 < blocks T n) (hlr : l ≤ r)
    (hl : (⌊(blocks T n:ℝ) * x⌋₊:ℝ)/blocks T n ≤ l)
    (hr : r ≤ ((⌊(blocks T n:ℝ) * x⌋₊:ℝ)+1)/blocks T n) :
    ∫ y in l..r, (f y - lineAt f x d y)^2 ≤ RoughRisk.lineErr f x d T n := by
  have h1 := abs_le.mp (block_dist hx hN ⟨hl, hlr.trans hr⟩)
  have h2 := abs_le.mp (block_dist hx hN ⟨hl.trans hlr, hr⟩)
  exact intervalIntegral.integral_mono_interval (by linarith) hlr (by linarith)
    (ae_of_all _ fun _ => sq_nonneg _) (cell_line_int h x d _ _)

/-- **Means over chains of cells of the block of x** tend to f x. -/
theorem cell_means (h : LDens f) (hT : 0 < T) (hk : 0 < k) (hx : 0 ≤ x) (hd : SlopeAt f x d)
    {i j : ℕ} (hij : i < j) (hj : j ≤ T*k) :
    Tendsto (fun n : ℕ => (prim f (node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ j) -
      prim f (node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ i)) /
      (node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ j -
        node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ i)) atTop (𝓝 (f x)) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hm' : (0:ℝ) < (T*k:ℕ) := by exact_mod_cast hm
  have hij' : (0:ℝ) < (j:ℝ) - i := sub_pos.mpr (by exact_mod_cast hij)
  have h1 := ((line_cube hT hd).const_mul (2*((T*k:ℕ):ℝ)/((j:ℝ)-i))).mul
    ((inv_blocks_tendsto hT).pow 2)
  have h2 := h1.add (((inv_blocks_tendsto hT).pow 2).const_mul (2*d^2))
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hN := blocks_pos hT hn
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  set z := node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊
  have hz : z i < z j := node_strict hN hm _ hij
  have hw := sub_pos.mpr hz
  have hwe : z j - z i = ((j:ℝ)-i)/((blocks T n:ℝ)*(T*k:ℕ)) := node_sub _ _ _ i j
  have a1 : (⌊(blocks T n:ℝ) * x⌋₊:ℝ)/blocks T n ≤ z i := node_ge_first _ _ _ i
  have a2 : z j ≤ ((⌊(blocks T n:ℝ) * x⌋₊:ℝ)+1)/blocks T n := node_le_last hm hj _ _
  have b1 := sq_pert (w := f) (u := fun _ => f x) (v := lineAt f x d) (h.sq_int (f x) _ _)
    (cell_line_int h x d (z i) (z j)) hz.le one_pos (e := |d| * (1/blocks T n)) fun y hy => by
      rw [lineAt, sub_add_cancel_left, abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (block_dist hx hN ⟨a1.trans hy.1, hy.2.trans a2⟩) (abs_nonneg d)
  have b2 := part_le (d := d) h hx hN hz.le a1 a2
  have b3 : 0 ≤ bias f (z i) (z j) := intervalIntegral.integral_nonneg hz.le fun _ _ => sq_nonneg _
  rw [h.sq_dist hz] at b1
  rw [Function.comp, Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  have b4 : ((prim f (z j) - prim f (z i))/(z j - z i) - f x)^2 =
      ((prim f (z j) - prim f (z i)) - f x*(z j - z i))^2/(z j - z i)/(z j - z i) := by
    field_simp
  rw [b4, div_le_iff₀ hw]
  have b5 : (2*((T*k:ℕ):ℝ)/((j:ℝ)-i) * ((blocks T n:ℝ)^3 * RoughRisk.lineErr f x d T n) *
      (1/(blocks T n:ℝ))^2 + 2*d^2*(1/(blocks T n:ℝ))^2) * (z j - z i) =
      2*RoughRisk.lineErr f x d T n + 2*((z j - z i)*(|d| * (1/blocks T n))^2) := by
    rw [mul_pow, sq_abs, add_mul]
    congr 1
    · rw [hwe]; field_simp
    · ring
  rw [b5]
  norm_num at b1 ⊢
  linarith

/-- **The scaled bias** of a chain of cells in the block of x. -/
theorem slope_bias (h : LDens f) (hT : 0 < T) (hk : 0 < k) (hx : 0 ≤ x)
    (hd : SlopeAt f x d) {i j : ℕ} (hij : i < j) (hj : j ≤ T*k) :
    Tendsto (fun n : ℕ => (n:ℝ) * bias f (node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ i)
      (node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ j)) atTop
        (𝓝 (d^2 * (((j:ℝ)-i) * (1/k))^3 / 12)) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hu := lineAt_cont f x d
  have hud : HasDerivAt (lineAt f x d) d x := by
    have := (((hasDerivAt_id' x).sub_const x).const_mul d).const_add (f x)
    rwa [mul_one] at this
  have h1 := SharpRisk.bias_limit hu hT hk hx hud hij hj
  set β := d^2 * (((j:ℝ)-i) * (1/k))^3 / 12
  have hβ : 0 ≤ β := by
    have : (0:ℝ) ≤ (j:ℝ)-i := sub_nonneg.2 (Nat.cast_le.2 hij.le)
    positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s, hs, hs1, hsD⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s*(2*β+5) < ε :=
    ⟨min 1 (ε/(2*(2*β+5))), by positivity, min_le_left _ _, by
      have := mul_le_mul_of_nonneg_right (min_le_right 1 (ε/(2*(2*β+5))))
        (by positivity : 0 ≤ 2*β+5)
      have e : ε/(2*(2*β+5))*(2*β+5) = ε/2 := by field_simp
      linarith⟩
  have h2 := (line_error hT hd).const_mul (1+1/s)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually_lt_const hs, Metric.tendsto_nhds.mp h1 s hs,
    eventually_gt_atTop 0] with n a2 a3 hn
  have hN := blocks_pos hT hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set z := node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊
  have hz : z i < z j := node_strict hN hm _ hij
  have b2 := part_le (d := d) h hx hN hz.le (node_ge_first _ _ _ i) (node_le_last hm hj _ _)
  have b2' : (n:ℝ) * ((1+1/s) * ∫ y in (z i)..(z j), (f y - lineAt f x d y)^2) ≤ s := by
    refine le_trans ?_ a2.le
    rw [mul_left_comm]
    gcongr
  have hl (c : ℝ) : IntervalIntegrable (fun y => (c - lineAt f x d y)^2) volume (z i) (z j) :=
    ((continuous_const.sub hu).pow 2).intervalIntegrable _ _
  have he := cell_line_int h x d (z i) (z j)
  have he' : IntervalIntegrable (fun y => (lineAt f x d y - f y)^2) volume (z i) (z j) := by
    simpa only [sub_sq_comm] using he
  have p1 : bias f (z i) (z j) ≤ (1+s) * bias (lineAt f x d) (z i) (z j) +
      (1+1/s) * ∫ y in (z i)..(z j), (f y - lineAt f x d y)^2 := by
    refine (h.bias_le hz ((prim (lineAt f x d) (z j) - prim (lineAt f x d) (z i)) /
      (z j - z i))).trans ?_
    have := cell_sq_pert_int (h.sq_int' _ _ _) (hl ((prim (lineAt f x d) (z j) -
      prim (lineAt f x d) (z i)) / (z j - z i))) he hz.le hs
    simpa only [bias, sub_sq_comm] using this
  have p2 : bias (lineAt f x d) (z i) (z j) ≤ (1+s) * bias f (z i) (z j) +
      (1+1/s) * ∫ y in (z i)..(z j), (f y - lineAt f x d y)^2 := by
    refine (SharpRisk.bias_le hu hz.le ((prim f (z j) - prim f (z i))/(z j - z i))).trans ?_
    have := cell_sq_pert_int (hl _) (h.sq_int' ((prim f (z j) - prim f (z i))/(z j - z i)) _ _)
      he' hz.le hs
    simpa only [bias, sub_sq_comm] using this
  have q1 := mul_le_mul_of_nonneg_left p1 hn'.le
  have q2 := mul_le_mul_of_nonneg_left p2 hn'.le
  rw [mul_add] at q1 q2
  rw [Real.dist_eq, abs_lt] at a3 ⊢
  set A := (n:ℝ) * bias f (z i) (z j)
  set B := (n:ℝ) * bias (lineAt f x d) (z i) (z j)
  have q1' : A ≤ (1+s)*B + s := by
    refine (q1.trans (add_le_add_right b2' _)).trans_eq ?_
    simp only [B]; ring
  have q2' : B ≤ (1+s)*A + s := by
    refine (q2.trans (add_le_add_right b2' _)).trans_eq ?_
    simp only [A]; ring
  obtain ⟨a3, a4⟩ : -s < B - β ∧ B - β < s := a3
  have r1 : A ≤ β + s*(β + 3) := by nlinarith
  have r2 : A ≤ 2*β + 3 := by nlinarith
  have r3 : s*A ≤ s*(2*β + 3) := mul_le_mul_of_nonneg_left r2 hs.le
  have r4 : 0 ≤ s*β := by positivity
  constructor <;> linarith

end OracleCount.SquareRisk.Block
