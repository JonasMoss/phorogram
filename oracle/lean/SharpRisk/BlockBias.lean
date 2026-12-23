module

public import SharpRisk.Scales

/-! # The block that contains a point: bias and mean density

For x in [0,1) the block ⌊N x⌋ contains x and has length 1/N. As n grows, the scaled bias of its
cells tends to that of a line with the slope of f at x, and means of f over cells or over the
block tend to f x. This is the first half of Lemma 12 of the note. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

variable {N m n T k : ℕ} {f g : ℝ → ℝ} {x : ℝ}

/-! ### The block of a point -/

theorem floor_lt (hx : x ∈ Ico (0:ℝ) 1) (hN : 0 < N) : ⌊(N:ℝ) * x⌋₊ < N := by
  have : (0:ℝ) < N := by exact_mod_cast hN
  exact (Nat.floor_lt (mul_nonneg this.le hx.1)).mpr (by nlinarith [hx.2])

theorem floor_left (hx : 0 ≤ x) (hN : 0 < N) : (⌊(N:ℝ) * x⌋₊:ℝ)/N ≤ x := by
  have : (0:ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ this, mul_comm x]
  exact Nat.floor_le (mul_nonneg this.le hx)

theorem floor_right (x : ℝ) (hN : 0 < N) : x < ((⌊(N:ℝ) * x⌋₊:ℝ)+1)/N := by
  have : (0:ℝ) < N := by exact_mod_cast hN
  rw [lt_div_iff₀ this, mul_comm x]
  exact Nat.lt_floor_add_one _

theorem block_dist (hx : 0 ≤ x) (hN : 0 < N) {y : ℝ}
    (hy : y ∈ Icc ((⌊(N:ℝ) * x⌋₊:ℝ)/N) (((⌊(N:ℝ) * x⌋₊:ℝ)+1)/N)) : |y - x| ≤ 1/N := by
  have h1 := floor_left hx hN
  have h2 := floor_right x hN
  have h3 : ((⌊(N:ℝ) * x⌋₊:ℝ)+1)/N = (⌊(N:ℝ) * x⌋₊:ℝ)/N + 1/N := by ring
  rw [abs_le]
  constructor <;> linarith [hy.1, hy.2]

theorem inv_blocks_tendsto (hT : 0 < T) :
    Tendsto (fun n : ℕ => 1/(blocks T n:ℝ)) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (blocks_atTop hT))

/-- Points of the block tend to x. -/
theorem block_point_tendsto (hT : 0 < T) (hx : 0 ≤ x) {y : ℕ → ℝ}
    (hy : ∀ᶠ n in atTop, y n ∈ Icc ((⌊(blocks T n:ℝ) * x⌋₊:ℝ)/blocks T n)
      (((⌊(blocks T n:ℝ) * x⌋₊:ℝ)+1)/blocks T n)) : Tendsto y atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (inv_blocks_tendsto hT)
  filter_upwards [hy, eventually_gt_atTop 0] with n h hn
  exact block_dist hx (blocks_pos hT hn) h

/-! ### Means over small intervals -/

/-- The mean of f over intervals that shrink to x tends to f x. The intervals need not
contain x. -/
theorem mean_tendsto (hf : Continuous f) {l r : ℕ → ℝ} (h : ∀ᶠ n in atTop, l n < r n)
    (hl : Tendsto l atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 x)) :
    Tendsto (fun n => (prim f (r n) - prim f (l n)) / (r n - l n)) atTop (𝓝 (f x)) := by
  have h1 : ∀ n, ∃ c, l n < r n → c ∈ Ioo (l n) (r n) ∧
      f c = (prim f (r n) - prim f (l n)) / (r n - l n) := fun n => by
    by_cases hn : l n < r n
    · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (prim f) f hn (prim_cont hf).continuousOn
        fun y _ => prim_deriv hf y
      exact ⟨c, fun _ => ⟨hc, he⟩⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose c hc using h1
  have h2 : Tendsto c atTop (𝓝 x) := tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr
    (h.mono fun n hn => (hc n hn).1.1.le) (h.mono fun n hn => (hc n hn).1.2.le)
  exact ((hf.tendsto x).comp h2).congr' (h.mono fun n hn => (hc n hn).2)

/-! ### Bias of a nearly linear function -/

/-- If f is within e of a line of slope a, its bias is close to that of the line. -/
theorem bias_near (hf : Continuous f) {l r a b e : ℝ} (hlr : l < r)
    (h : ∀ y ∈ Icc l r, |f y - (b + a*y)| ≤ e) :
    |bias f l r - a^2*(r-l)^3/12| ≤ (r-l) * (2*|a| * (r-l)*(2*e) + (2*e)^2) := by
  have hw := sub_pos.mpr hlr
  let ρ (y : ℝ) : ℝ := f y - (b + a*y)
  have hρ : Continuous ρ := by fun_prop
  let R := (∫ y in l..r, ρ y) / (r-l)
  have hR : |R| ≤ e := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r) (C := e)
      (f := ρ) fun y hy => h y (Ioc_subset_Icc_self (by rwa [uIoc_of_le hlr.le] at hy))
    rw [Real.norm_eq_abs, abs_of_pos hw] at h1
    rwa [abs_div, abs_of_pos hw, div_le_iff₀ hw]
  have hmean : (prim f r - prim f l)/(r-l) = b + a*((l+r)/2) + R := by
    have h1 : ∫ y in l..r, f y = (∫ y in l..r, (b + a*y)) + ∫ y in l..r, ρ y := by
      rw [← intervalIntegral.integral_add ((by fun_prop : Continuous fun y : ℝ =>
        b + a*y).intervalIntegrable _ _) (hρ.intervalIntegrable _ _)]
      congr 1; ext y; simp [ρ]
    have h2 : ∫ y in l..r, (b + a*y) = b*(r-l) + a*((r^2-l^2)/2) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous fun y : ℝ => a*y).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
        smul_eq_mul, mul_comm b]
    rw [prim_sub hf, h1, h2]
    simp only [R]
    field_simp
    ring
  have hlin : ∫ y in l..r, (a*(y - (l+r)/2))^2 = a^2*(r-l)^3/12 := by
    simp only [mul_pow]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun y => y^2), integral_pow]
    push_cast; ring
  have hc1 : Continuous fun y => (f y - (b + a*((l+r)/2) + R))^2 := by fun_prop
  have hc2 : Continuous fun y => (a*(y - (l+r)/2))^2 := by fun_prop
  rw [bias, hmean, ← hlin, ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
    (hc2.intervalIntegrable _ _), ← Real.norm_eq_abs]
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r)
    (C := 2*|a| * (r-l)*(2*e) + (2*e)^2)
    (f := fun y => (f y - (b + a*((l+r)/2) + R))^2 - (a*(y - (l+r)/2))^2) fun y hy => ?_
  · rw [abs_of_pos hw] at h3; linarith
  rw [uIoc_of_le hlr.le] at hy
  have h4 : |ρ y - R| ≤ 2*e :=
    (abs_sub _ _).trans (by linarith [h y (Ioc_subset_Icc_self hy)])
  have h5 : |y - (l+r)/2| ≤ r-l := abs_le.mpr ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
  have h6 : (f y - (b + a*((l+r)/2) + R))^2 - (a*(y - (l+r)/2))^2 =
      2*a*(y - (l+r)/2)*(ρ y - R) + (ρ y - R)^2 := by simp only [ρ]; ring
  have he : 0 ≤ 2*e := (abs_nonneg _).trans h4
  rw [h6]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_two]
    gcongr
  · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h4 2

/-- The scaled bias of a chain of cells in the block of x. -/
theorem bias_limit (hf : Continuous f) (hT : 0 < T) (hk : 0 < k) (hx : 0 ≤ x) {a : ℝ}
    (hd : HasDerivAt f a x) {i j : ℕ} (hij : i < j) (hj : j ≤ T*k) :
    Tendsto (fun n : ℕ => (n:ℝ) * bias f (node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ i)
      (node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ j)) atTop
        (𝓝 (a^2 * (((j:ℝ)-i) * (1/k))^3 / 12)) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let z (n i : ℕ) : ℝ := node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ i
  let c (n : ℕ) : ℝ := n / ((blocks T n:ℝ)*T)^3
  have hc : Tendsto c atTop (𝓝 1) := blocks_cube_tendsto hT
  have hmain : Tendsto (fun n : ℕ => a^2 * (((j:ℝ)-i) * (1/k))^3 / 12 * c n) atTop
      (𝓝 (a^2 * (((j:ℝ)-i) * (1/k))^3 / 12)) := by simpa using hc.const_mul _
  have hdiff : Tendsto (fun n : ℕ => (n:ℝ) * bias f (z n i) (z n j) -
      a^2 * (((j:ℝ)-i) * (1/k))^3 / 12 * c n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    -- the relative error ϑ of the tangent
    obtain ⟨ϑ, h0, h1, h2⟩ : ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ ≤ 1 ∧ 2*(T:ℝ)^3*((4*|a|+4)*ϑ) < ε := by
      have hA : 0 < 2*(T:ℝ)^3*(4*|a|+4) := by positivity
      refine ⟨min 1 (ε/(2*(2*(T:ℝ)^3*(4*|a|+4)))), by positivity, min_le_left _ _, ?_⟩
      have h3 := mul_le_mul_of_nonneg_left
        (min_le_right 1 (ε/(2*(2*(T:ℝ)^3*(4*|a|+4))))) hA.le
      have h4 : 2*(T:ℝ)^3*(4*|a|+4) * (ε/(2*(2*(T:ℝ)^3*(4*|a|+4)))) = ε/2 := by field_simp
      rw [h4] at h3
      linarith
    obtain ⟨d, hd0, hd1⟩ := Metric.eventually_nhds_iff.mp
      (hasDerivAt_iff_isLittleO.mp hd |>.def h0)
    filter_upwards [(inv_blocks_tendsto hT).eventually_lt_const hd0,
      hc.eventually_lt_const one_lt_two, eventually_gt_atTop 0] with n a1 a2 hn
    have hN := blocks_pos hT hn
    have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hz : z n i < z n j := node_strict hN hm _ hij
    have hw : z n j - z n i = ((j:ℝ)-i) * (1/k) / (blocks T n * T) := by
      simp only [z, node_sub]; push_cast; field_simp
    have hw1 : z n j - z n i ≤ 1/blocks T n := by
      have b1 := node_ge_first (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ i
      have b2 := node_le_last hm hj (blocks T n) ⌊(blocks T n:ℝ)*x⌋₊
      have b3 : ((⌊(blocks T n:ℝ) * x⌋₊:ℝ)+1)/blocks T n =
        (⌊(blocks T n:ℝ) * x⌋₊:ℝ)/blocks T n + 1/blocks T n := by ring
      simp only [z]; linarith
    have hnear : ∀ y ∈ Icc (z n i) (z n j), |f y - ((f x - a*x) + a*y)| ≤ ϑ * (1/blocks T n) := by
      intro y hy
      have b1 : |y - x| ≤ 1/blocks T n := block_dist hx hN
        ⟨(node_ge_first _ _ _ i).trans hy.1, hy.2.trans (node_le_last hm hj _ _)⟩
      have b2 := hd1 (y := y) (b1.trans_lt a1)
      simp only [Real.norm_eq_abs, smul_eq_mul] at b2
      have b3 : f y - ((f x - a*x) + a*y) = f y - f x - (y - x)*a := by ring
      rw [b3]
      exact b2.trans (mul_le_mul_of_nonneg_left b1 h0.le)
    have h5 := bias_near hf hz hnear
    set H := 1/(blocks T n:ℝ)
    have hH : 0 < H := by positivity
    have hw0 := sub_pos.mpr hz
    have h6 : (z n j - z n i) * (2*|a| * (z n j - z n i)*(2*(ϑ*H)) + (2*(ϑ*H))^2) ≤
        H^3 * ((4*|a|+4)*ϑ) := by
      calc _ ≤ H * (2*|a| * H*(2*(ϑ*H)) + (2*(ϑ*H))^2) := by gcongr
        _ = H^3 * (4*|a| * ϑ + 4*(ϑ*ϑ)) := by ring
        _ ≤ _ := by
          have : ϑ*ϑ ≤ ϑ := by nlinarith
          gcongr; linarith
    have h7 : (n:ℝ) * H^3 = c n * T^3 := by simp only [H, c]; field_simp
    have h8 : (n:ℝ) * (a^2 * (z n j - z n i)^3/12) = a^2 * (((j:ℝ)-i) * (1/k))^3 / 12 * c n := by
      rw [hw]; simp only [c]; field_simp
    rw [Real.dist_eq, sub_zero, ← h8, ← mul_sub, abs_mul, abs_of_pos hn']
    calc _ ≤ (n:ℝ) * (H^3 * ((4*|a|+4)*ϑ)) := by gcongr; exact h5.trans h6
      _ = c n * T^3 * ((4*|a|+4)*ϑ) := by rw [← mul_assoc, h7]
      _ ≤ 2*(T:ℝ)^3*((4*|a|+4)*ϑ) := by gcongr
      _ < ε := h2
  have := hdiff.add hmain
  rw [zero_add] at this
  exact this.congr fun n => by simp only [z]; ring

end OracleCount.SharpRisk
