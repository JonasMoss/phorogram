module

public import JumpRisk.Oracle.Bias
public import SharpRisk.BlockBias

/-! # Blocks on which a density is close to a line

`NearLine f N J R θ`: on the block J of N the function is within θ/N of a line with slope at most
R. At a point of differentiability this holds for all large n, for every θ. So no uniform
convergence of difference quotients is needed. The scaled bias has the limit of the tangent. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot hiding bias
open SharpRisk

variable {f : ℝ → ℝ} {M R θ a x : ℝ} {N J T k : ℕ}

/-- On block J the function is within θ/N of a line with slope at most R. -/
def NearLine (f : ℝ → ℝ) (N J : ℕ) (R θ : ℝ) : Prop := ∃ b a : ℝ, |a| ≤ R ∧
  ∀ y ∈ Icc ((J:ℝ)/N) (((J:ℝ)+1)/N), |f y - (b + a*y)| ≤ θ/N

/-- The tangent on the block of x. -/
theorem near_tangent (hT : 0 < T) (hx : 0 ≤ x) (hd : HasDerivAt f a x) (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ Icc ((⌊(blocks T n:ℝ) * x⌋₊:ℝ)/blocks T n)
      (((⌊(blocks T n:ℝ) * x⌋₊:ℝ)+1)/blocks T n),
        |f y - ((f x - a*x) + a*y)| ≤ θ/blocks T n := by
  obtain ⟨d, hd0, hd1⟩ := Metric.eventually_nhds_iff.mp
    (hasDerivAt_iff_isLittleO.mp hd |>.def hθ)
  filter_upwards [(inv_blocks_tendsto hT).eventually_lt_const hd0, eventually_gt_atTop 0]
    with n a1 hn y hy
  have b1 : |y - x| ≤ 1/blocks T n := block_dist hx (blocks_pos hT hn) hy
  have b2 := hd1 (y := y) (b1.trans_lt a1)
  simp only [Real.norm_eq_abs, smul_eq_mul] at b2
  have b3 : f y - ((f x - a*x) + a*y) = f y - f x - (y - x)*a := by ring
  rw [b3, div_eq_mul_one_div]
  exact b2.trans (mul_le_mul_of_nonneg_left b1 hθ.le)

theorem near_line (hT : 0 < T) (hx : 0 ≤ x) (hd : HasDerivAt f a x) (hθ : 0 < θ) (ha : |a| ≤ R) :
    ∀ᶠ n : ℕ in atTop, NearLine f (blocks T n) ⌊(blocks T n:ℝ) * x⌋₊ R θ :=
  (near_tangent hT hx hd hθ).mono fun _ h => ⟨_, _, ha, h⟩

/-- The biases of a density and of a nearby continuous function. -/
theorem bias_pert (h : BDens f M) {u : ℝ → ℝ} (hu : Continuous u) {l r e s : ℝ} (hlr : l < r)
    (hs : 0 < s) (he : ∀ y ∈ Icc l r, |f y - u y| ≤ e) :
    bias f l r ≤ (1+s) * bias u l r + (1+1/s) * ((r-l)*e^2) ∧
      bias u l r ≤ (1+s) * bias f l r + (1+1/s) * ((r-l)*e^2) := by
  have hi (c : ℝ) : IntervalIntegrable (fun y => (c - u y)^2) volume l r :=
    ((continuous_const.sub hu).pow 2).intervalIntegrable _ _
  constructor
  · refine (h.bias_le hlr ((prim u r - prim u l)/(r-l))).trans ?_
    have h1 := sq_pert (h.sq_int' _ l r) (hi ((prim u r - prim u l)/(r-l))) hlr.le hs he
    simpa only [bias, sub_sq_comm] using h1
  · refine (SharpRisk.bias_le hu hlr.le ((prim f r - prim f l)/(r-l))).trans ?_
    have h1 := sq_pert (hi _) (h.sq_int' ((prim f r - prim f l)/(r-l)) l r) hlr.le hs
      fun y hy => by rw [abs_sub_comm]; exact he y hy
    simpa only [bias, sub_sq_comm] using h1

/-- The scaled bias of a chain of cells in the block of a point of differentiability. -/
theorem BDens.bias_limit (h : BDens f M) (hT : 0 < T) (hk : 0 < k) (hx : 0 ≤ x)
    (hd : HasDerivAt f a x) {i j : ℕ} (hij : i < j) (hj : j ≤ T*k) :
    Tendsto (fun n : ℕ => (n:ℝ) * bias f (node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ i)
      (node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ j)) atTop
        (𝓝 (a^2 * (((j:ℝ)-i) * (1/k))^3 / 12)) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  let u (y : ℝ) : ℝ := (f x - a*x) + a*y
  have hu : Continuous u := by fun_prop
  have hud : HasDerivAt u a x := by
    have := ((hasDerivAt_id' x).const_mul a).const_add (f x - a*x)
    rwa [mul_one] at this
  have h1 := SharpRisk.bias_limit hu hT hk hx hud hij hj
  set β := a^2 * (((j:ℝ)-i) * (1/k))^3 / 12
  have hβ : 0 ≤ β := by
    have : (0:ℝ) ≤ (j:ℝ)-i := sub_nonneg.2 (Nat.cast_le.2 hij.le)
    positivity
  let C : ℝ := 2*T^3
  have hC : 0 ≤ C := by positivity
  have h2 : Tendsto (fun n : ℕ => (n:ℝ) / ((blocks T n:ℝ) * T)^3) atTop (𝓝 1) :=
    blocks_cube_tendsto hT
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  rw [Metric.tendsto_nhds]
  intro ε hε
  let D := 2*β + 3 + 4*C
  have hD : 0 < D := by positivity
  obtain ⟨s, hs, hs1, hsD⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s*D < ε :=
    ⟨min 1 (ε/(2*D)), by positivity, min_le_left _ _, by
      have := mul_le_mul_of_nonneg_right (min_le_right 1 (ε/(2*D))) hD.le
      have e : ε/(2*D)*D = ε/2 := by field_simp
      linarith⟩
  filter_upwards [near_tangent hT hx hd hs, h2.eventually_lt_const one_lt_two,
    Metric.tendsto_nhds.mp h1 s hs, eventually_gt_atTop 0] with n a1 a2 a3 hn
  have hN := blocks_pos hT hn
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let z (i : ℕ) : ℝ := node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ i
  have hz : z i < z j := node_strict hN hm _ hij
  have hw : z j - z i ≤ 1/blocks T n := by
    have b1 := node_ge_first (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ i
    have b2 := node_le_last hm hj (blocks T n) ⌊(blocks T n:ℝ)*x⌋₊
    rw [add_div] at b2
    simp only [z]; linarith
  obtain ⟨p1, p2⟩ := bias_pert h hu hz hs fun y hy =>
    a1 y ⟨(node_ge_first _ _ _ i).trans hy.1, hy.2.trans (node_le_last hm hj _ _)⟩
  have p3 : (n:ℝ) * ((1+1/s) * ((z j - z i)*(s/blocks T n)^2)) ≤ 2*C*s := by
    have e1 : (n:ℝ) / (blocks T n:ℝ)^3 ≤ C := by
      have : (n:ℝ) / (blocks T n:ℝ)^3 = n/((blocks T n:ℝ) * T)^3 * T^3 := by field_simp
      rw [this]; exact mul_le_mul_of_nonneg_right a2.le (by positivity)
    calc _ ≤ (n:ℝ) * ((1+1/s) * (1/blocks T n*(s/blocks T n)^2)) := by gcongr
      _ = n / (blocks T n:ℝ)^3 * ((s+1)*s) := by field_simp
      _ ≤ C * (2*s) := by gcongr; linarith
      _ = _ := by ring
  have q1 := mul_le_mul_of_nonneg_left p1 hn'.le
  have q2 := mul_le_mul_of_nonneg_left p2 hn'.le
  rw [mul_add] at q1 q2
  rw [Real.dist_eq, abs_lt] at a3 ⊢
  change (n:ℝ) * ((1+1/s) * ((z j - z i)*(s/blocks T n)^2)) ≤ 2*C*s at p3
  set A := (n:ℝ) * bias f (z i) (z j)
  set B := (n:ℝ) * bias u (z i) (z j)
  change -ε < A - β ∧ A - β < ε
  have q1' : A ≤ (1+s)*B + 2*C*s := by
    refine (q1.trans (add_le_add_right p3 _)).trans_eq ?_
    simp only [B]; ring
  have q2' : B ≤ (1+s)*A + 2*C*s := by
    refine (q2.trans (add_le_add_right p3 _)).trans_eq ?_
    simp only [A]; ring
  have a3' : -s < B - β ∧ B - β < s := a3
  have r1 : A ≤ β + s*(β + 2 + 2*C) := by nlinarith
  have r2 : A ≤ 2*β + 2 + 2*C := by nlinarith
  have r3 : s*A ≤ s*(2*β + 2 + 2*C) := mul_le_mul_of_nonneg_left r2 hs.le
  have r4 : 0 ≤ s*β := by positivity
  have r5 : 0 ≤ s*C := by positivity
  simp only [D] at hsD
  constructor <;> linarith

end OracleCount.JumpRisk
