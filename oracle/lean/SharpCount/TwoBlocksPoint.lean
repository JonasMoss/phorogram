module

public import SharpCount.TwoBlocksModel
public import SharpCount.PerturbedMean

/-! # The gain of the block that contains a point

At a point x where f is differentiable the gain of the block of x is, up to an error that tends to
zero in mean, the model gain `vecGain` at the normalized counts of the block. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {n N m T k J : ℕ} {f g : ℝ → ℝ} {x a a₁ η : ℝ}

/-- Gain of block J at the sample X. -/
def blockGain (a η : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (N m J : ℕ) : ℝ :=
  (tiltOpt a η f X N m J - blockOpt f X N m J) / η

/-! ### Second order expansion of the distribution function -/

theorem prim_taylor (hf : Continuous f) (hd : HasDerivAt f a₁ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ y, |y - x| < r →
      |prim f y - prim f x - f x * (y-x) - a₁/2 * (y-x)^2| ≤ ε * (y-x)^2 := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    (hasDerivAt_iff_isLittleO.mp hd |>.def hε)
  refine ⟨r, hr, fun y hy => ?_⟩
  let R (u : ℝ) : ℝ := prim f u - f x * (u-x) - a₁/2 * (u-x)^2
  have hR (u : ℝ) : HasDerivAt R (f u - f x - a₁ * (u-x)) u := by
    have h0 : HasDerivAt (fun v => v - x) 1 u := (hasDerivAt_id u).sub_const x
    have h1 := ((prim_deriv hf u).sub (h0.const_mul (f x))).sub ((h0.pow 2).const_mul (a₁/2))
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v => rfl)
    norm_num; ring
  have h2 := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := R) (C := ε * |y-x|) (fun u _ => (hR u).hasDerivWithinAt) (fun u hu => ?_)
    left_mem_uIcc right_mem_uIcc
  · have e : R y - R x = prim f y - prim f x - f x * (y-x) - a₁/2 * (y-x)^2 := by
      simp only [R]; ring
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← pow_two, sq_abs] at h2
    exact h2
  · have h3 : |u - x| ≤ |y - x| := abs_sub_left_of_mem_uIcc hu
    have h4 := h (y := u) (by rw [Real.dist_eq]; exact h3.trans_lt hy)
    rw [smul_eq_mul, mul_comm (u-x)] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left h3 hε.le)

/-- Cell length in units of n^{-1/3}. -/
def cellLen (T k n : ℕ) : ℝ := (n:ℝ)^(1/3:ℝ) / ((blocks T n:ℝ)*(T*k:ℕ))

theorem cellLen_tendsto (hT : 0 < T) (hk : 0 < k) :
    Tendsto (cellLen T k) atTop (𝓝 (1/(k:ℝ))) := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h := ((blocks_ratio T).inv₀ (by positivity)).div_const ((T*k:ℕ):ℝ)
  have e : (1/(T:ℝ))⁻¹/((T*k:ℕ):ℝ) = 1/k := by push_cast; field_simp
  rw [e] at h
  refine h.congr fun n => ?_
  rw [inv_div, div_div]; rfl

/-- The node i of the block of x. -/
def pnode (T k : ℕ) (x : ℝ) (n i : ℕ) : ℝ := node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ i

theorem pnode_sub (T k : ℕ) (x : ℝ) (n i j : ℕ) :
    pnode T k x n j - pnode T k x n i = ((j:ℝ)-i) * (1/((blocks T n:ℝ)*(T*k:ℕ))) := by
  unfold pnode; rw [node_sub]; ring

theorem pnode_mem (hm : 0 < T*k) {i : ℕ} (hi : i ≤ T*k) (n : ℕ) :
    pnode T k x n i ∈ Icc ((⌊(blocks T n:ℝ) * x⌋₊:ℝ)/blocks T n)
      (((⌊(blocks T n:ℝ) * x⌋₊:ℝ)+1)/blocks T n) :=
  ⟨node_ge_first _ _ _ i, node_le_last hm hi _ _⟩

/-- The remainder of the expansion at a node is o(n^{-2/3}). -/
theorem taylor_node (hf : Continuous f) (hT : 0 < T) (hk : 0 < k) (hx : 0 ≤ x)
    (hd : HasDerivAt f a₁ x) {i : ℕ} (hi : i ≤ T*k) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (prim f (pnode T k x n i) - prim f x -
      f x * (pnode T k x n i - x) - a₁/2 * (pnode T k x n i - x)^2)) atTop (𝓝 0) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, h⟩ := prim_taylor hf hd (show 0 < ε/(2*(T:ℝ)^2) by positivity)
  filter_upwards [(inv_blocks_tendsto hT).eventually_lt_const hr, eventually_gt_atTop 0]
    with n h1 hn
  have hN := blocks_pos hT hn
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  obtain ⟨-, -, he⟩ := cube_scale n
  have h2 := block_dist hx hN (pnode_mem (k := k) hm hi n)
  have h3 := h _ (h2.trans_lt h1)
  have h4 : (pnode T k x n i - x)^2 ≤ (1/(blocks T n:ℝ))^2 := by
    rw [← sq_abs]; gcongr
  have h5 := blocks_mul_ge hT n
  have h6 : 0 ≤ (n:ℝ)^(2/3:ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg h6]
  calc _ ≤ (n:ℝ)^(2/3:ℝ) * (ε/(2*(T:ℝ)^2) * (1/(blocks T n:ℝ))^2) :=
        mul_le_mul_of_nonneg_left (h3.trans (by gcongr)) h6
    _ ≤ ((blocks T n:ℝ)*T)^2 * (ε/(2*(T:ℝ)^2) * (1/(blocks T n:ℝ))^2) := by
        rw [← he]; gcongr
    _ = ε/2 := by field_simp
    _ < ε := half_lt_self hε

/-- Scaled distance of the distribution function from its chord. -/
def chordDev (f : ℝ → ℝ) (T k : ℕ) (x : ℝ) (i j l n : ℕ) : ℝ :=
  (n:ℝ)^(2/3:ℝ) * ((prim f (pnode T k x n l) - prim f (pnode T k x n i)) -
    ((l:ℝ)-i)/((j:ℝ)-i) * (prim f (pnode T k x n j) - prim f (pnode T k x n i)))

theorem chordDev_tendsto (hf : Continuous f) (hT : 0 < T) (hk : 0 < k) (hx : 0 ≤ x)
    (hd : HasDerivAt f a₁ x) {i j l : ℕ} (hil : i ≤ l) (hlj : l < j) (hj : j ≤ T*k) :
    Tendsto (chordDev f T k x i j l) atTop
      (𝓝 (-(a₁/2 * (((l:ℝ)-i)*(1/k)) * (((j:ℝ)-l)*(1/k))))) := by
  have t (i : ℕ) (hi : i ≤ T*k) := taylor_node hf hT hk hx hd hi
  have t1 := ((t l (by omega)).sub (t i (by omega))).sub
    (((t j hj).sub (t i (by omega))).const_mul (((l:ℝ)-i)/((j:ℝ)-i)))
  have t2 := ((cellLen_tendsto hT hk).pow 2).const_mul (-(a₁/2 * ((l:ℝ)-i) * ((j:ℝ)-l)))
  have h := t1.add t2
  have hij : (0:ℝ) < (j:ℝ)-i := sub_pos.2 (Nat.cast_lt.2 (hil.trans_lt hlj))
  have e : (0:ℝ) - 0 - ((l:ℝ)-i)/((j:ℝ)-i) * (0-0) + -(a₁/2 * ((l:ℝ)-i) * ((j:ℝ)-l)) * (1/k)^2 =
      -(a₁/2 * (((l:ℝ)-i)*(1/k)) * (((j:ℝ)-l)*(1/k))) := by ring
  rw [e] at h
  refine h.congr fun n => ?_
  obtain ⟨-, -, he⟩ := cube_scale n
  have e1 := pnode_sub T k x n i l
  have e2 := pnode_sub T k x n i j
  unfold chordDev cellLen
  set w := 1/((blocks T n:ℝ)*(T*k:ℕ))
  have e3 : pnode T k x n l - x = (pnode T k x n i - x) + ((l:ℝ)-i)*w := by linarith
  have e4 : pnode T k x n j - x = (pnode T k x n i - x) + ((j:ℝ)-i)*w := by linarith
  have e5 : (n:ℝ)^(1/3:ℝ) / ((blocks T n:ℝ)*(T*k:ℕ)) = (n:ℝ)^(1/3:ℝ) * w := by
    simp only [w]; ring
  rw [e5, e3, e4, mul_pow, he]
  field_simp
  ring

/-! ### The tube mass in terms of the normalized counts -/

/-- Scaled mass of the cell l. -/
def cellW (f : ℝ → ℝ) (T k : ℕ) (x : ℝ) (l n : ℕ) : ℝ :=
  (n:ℝ)^(1/3:ℝ) * (prim f (pnode T k x n (l+1)) - prim f (pnode T k x n l))

theorem cellW_tendsto (hf : Continuous f) (hT : 0 < T) (hk : 0 < k) (hx : 0 ≤ x) {l : ℕ}
    (hl : l < T*k) : Tendsto (cellW f T k x l) atTop (𝓝 (f x * (1/k))) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hp (i : ℕ) (hi : i ≤ T*k) : Tendsto (fun n => pnode T k x n i) atTop (𝓝 x) :=
    block_point_tendsto hT hx (Eventually.of_forall fun n => pnode_mem hm hi n)
  have hlt : ∀ᶠ n in atTop, pnode T k x n l < pnode T k x n (l+1) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact node_strict (blocks_pos hT hn) hm _ (Nat.lt_succ_self l)
  refine ((mean_tendsto hf hlt (hp l hl.le) (hp (l+1) hl)).mul (cellLen_tendsto hT hk)).congr' ?_
  filter_upwards [hlt] with n hn
  have h1 := pnode_sub T k x n l (l+1)
  push_cast at h1
  rw [add_sub_cancel_left, one_mul] at h1
  have h2 := sub_pos.mpr hn
  unfold cellW cellLen
  rw [div_mul_eq_mul_div, div_eq_iff h2.ne', h1]
  push_cast
  ring

/-- The argument of the kernel in terms of the normalized counts. -/
theorem tube_arg (hT : 0 < T) (hk : 0 < k) (hn : 0 < n) (X : Fin n → ℝ) {i j l : ℕ}
    (hil : i ≤ l) (hlj : l < j) (hj : j ≤ T*k) :
    (n:ℝ)^(2/3:ℝ) * (sampleMass X (pnode T k x n i) (pnode T k x n l) -
      (pnode T k x n l - pnode T k x n i) *
        sampleHeight X (pnode T k x n i) (pnode T k x n j)) =
    √(cellLen T k n) * ((∑ p ∈ Finset.Ico i l,
        vecExt (cellVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ X) p) -
      ((l:ℝ)-i)/((j:ℝ)-i) * ∑ p ∈ Finset.Ico i j,
        vecExt (cellVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ X) p) +
      chordDev f T k x i j l n := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hN := blocks_pos hT hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  have hm' : (0:ℝ) < (T*k:ℕ) := by exact_mod_cast hm
  obtain ⟨-, hn3, he⟩ := cube_scale n
  have hij : (0:ℝ) < (j:ℝ)-i := sub_pos.2 (Nat.cast_lt.2 (hil.trans_lt hlj))
  have key (l : ℕ) (hl : i ≤ l) (hl' : l ≤ T*k) : √(cellLen T k n) * ∑ p ∈ Finset.Ico i l,
      vecExt (cellVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ X) p =
        (n:ℝ)^(2/3:ℝ) * massErr f X (pnode T k x n i) (pnode T k x n l) := by
    rcases hl.eq_or_lt with rfl | hl
    · simp [massErr, sampleMass]
    · rw [vecExt_cellVec f X _ _ hl hl', ← mul_assoc, ← mul_assoc]
      congr 1
      have ht : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
      unfold cellLen
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← he]
      set t := (n:ℝ)^(1/3:ℝ)
      have e : t / ((blocks T n:ℝ)*(T*k:ℕ)) * (n/((blocks T n:ℝ)*(T*k:ℕ)))⁻¹ = (t⁻¹)^2 := by
        rw [hn3]; field_simp
      rw [e, Real.sqrt_sq (by positivity), hn3]
      field_simp
  have e1 : (pnode T k x n l - pnode T k x n i) *
      sampleHeight X (pnode T k x n i) (pnode T k x n j) =
      ((l:ℝ)-i)/((j:ℝ)-i) * sampleMass X (pnode T k x n i) (pnode T k x n j) := by
    unfold sampleHeight
    rw [pnode_sub, pnode_sub]
    field_simp
  rw [e1, mul_sub (√_), mul_left_comm (√_), key l hil (by omega), key j (by omega) hj]
  unfold chordDev massErr
  ring

/-- Sum of the absolute normalized counts. -/
def vecSum (ξ : EuclideanSpace ℝ (Fin m)) : ℝ := ∑ l : Fin m, |ξ l|

theorem vecExt_sum_le (ξ : EuclideanSpace ℝ (Fin m)) {i j : ℕ} (hj : j ≤ m) :
    |∑ p ∈ Finset.Ico i j, vecExt ξ p| ≤ vecSum ξ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have e : vecSum ξ = ∑ p ∈ Finset.range m, |vecExt ξ p| := by
    rw [← Fin.sum_univ_eq_sum_range fun p => |vecExt ξ p|]
    exact Finset.sum_congr rfl fun l _ => by simp [vecExt]
  rw [e]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => abs_nonneg _
  exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hp).2.trans_le hj)

/-- Deterministic distance of the tube mass from the model. -/
def tubeErr₀ (a a₁ : ℝ) (f : ℝ → ℝ) (T k : ℕ) (x : ℝ) (i j n : ℕ) : ℝ :=
  ∑ l ∈ Finset.Ico i j, (|cellW f T k x l n - f x * (1/k)| * (1/a) + f x * (1/k) *
    (|chordDev f T k x i j l n - -(a₁/2 * (((l:ℝ)-i)*(1/k)) * (((j:ℝ)-l)*(1/k)))| / a^2))

/-- Factor of the random part of the distance. -/
def tubeErr₁ (a : ℝ) (f : ℝ → ℝ) (T k : ℕ) (x : ℝ) (i j n : ℕ) : ℝ :=
  ∑ _l ∈ Finset.Ico i j, f x * (1/k) * (|√(cellLen T k n) - √(1/(k:ℝ))| * 2 / a^2)

theorem tube_near (hT : 0 < T) (hk : 0 < k) (hn : 0 < n) (ha : 0 < a) (hb : 0 ≤ f x)
    (X : Fin n → ℝ) {i j : ℕ} (hj : j ≤ T*k) :
    |blockTube a f X (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ i j -
      vecTube a a₁ (f x) (1/k) (cellVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ X) i j| ≤
    tubeErr₀ a a₁ f T k x i j n + tubeErr₁ a f T k x i j n *
      vecSum (cellVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ X) := by
  set ξ := cellVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ X
  unfold blockTube vecTube tubeErr₀ tubeErr₁
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  obtain ⟨hil, hlj⟩ := Finset.mem_Ico.mp hl
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h1 := tube_arg (f := f) (x := x) hT hk hn X hil hlj hj
  change |cellW f T k x l n * tri a ((n:ℝ)^(2/3:ℝ) * (sampleMass X (pnode T k x n i)
    (pnode T k x n l) - (pnode T k x n l - pnode T k x n i) *
      sampleHeight X (pnode T k x n i) (pnode T k x n j))) -
        f x * (1/k) * tri a (vecArg a₁ (1/k) ξ i j l)| ≤ _
  rw [h1]
  set A := √(cellLen T k n) * ((∑ p ∈ Finset.Ico i l, vecExt ξ p) -
      ((l:ℝ)-i)/((j:ℝ)-i) * ∑ p ∈ Finset.Ico i j, vecExt ξ p) + chordDev f T k x i j l n with hA
  have hij : (0:ℝ) < (j:ℝ)-i := sub_pos.2 (Nat.cast_lt.2 (hil.trans_lt hlj))
  have hil' : (0:ℝ) ≤ (l:ℝ)-i := sub_nonneg.2 (Nat.cast_le.2 hil)
  have hlj' : (l:ℝ) ≤ j := Nat.cast_le.2 hlj.le
  have hρ : |((l:ℝ)-i)/((j:ℝ)-i)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hij]; linarith
  have h2 : |(∑ p ∈ Finset.Ico i l, vecExt ξ p) -
      ((l:ℝ)-i)/((j:ℝ)-i) * ∑ p ∈ Finset.Ico i j, vecExt ξ p| ≤ 2 * vecSum ξ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h3 := vecExt_sum_le ξ (i := i) (hlj.le.trans hj)
    have h4 := vecExt_sum_le ξ (i := i) hj
    have h5 := mul_le_of_le_one_left (abs_nonneg (∑ p ∈ Finset.Ico i j, vecExt ξ p)) hρ
    linarith
  have h3 : |A - vecArg a₁ (1/k) ξ i j l| ≤ |√(cellLen T k n) - √(1/(k:ℝ))| * (2 * vecSum ξ) +
      |chordDev f T k x i j l n - -(a₁/2 * (((l:ℝ)-i)*(1/k)) * (((j:ℝ)-l)*(1/k)))| := by
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans
      (add_le_add ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))) le_rfl))
    rw [hA]; unfold vecArg; congr 1; ring
  have h4 := (tri_dist ha A (vecArg a₁ (1/k) ξ i j l)).trans
    (div_le_div_of_nonneg_right h3 (sq_nonneg a))
  have h5 : |tri a A| ≤ 1/a := by rw [abs_of_nonneg (tri_pos' ha _)]; exact tri_top ha _
  have h0 : 0 ≤ f x * (1/k) := by positivity
  calc _ = |(cellW f T k x l n - f x * (1/k)) * tri a A +
        f x * (1/k) * (tri a A - tri a (vecArg a₁ (1/k) ξ i j l))| := by congr 1; ring
    _ ≤ |cellW f T k x l n - f x * (1/k)| * (1/a) + f x * (1/k) *
        ((|√(cellLen T k n) - √(1/(k:ℝ))| * (2 * vecSum ξ) +
          |chordDev f T k x i j l n - -(a₁/2 * (((l:ℝ)-i)*(1/k)) * (((j:ℝ)-l)*(1/k)))|)/a^2) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      · rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left h4 h0
    _ = _ := by ring

theorem tubeErr₀_tendsto (hf : Continuous f) (hT : 0 < T) (hk : 0 < k) (hx : 0 ≤ x)
    (hd : HasDerivAt f a₁ x) (a : ℝ) {i j : ℕ} (hj : j ≤ T*k) :
    Tendsto (tubeErr₀ a a₁ f T k x i j) atTop (𝓝 0) := by
  rw [← Finset.sum_const_zero (s := Finset.Ico i j)]
  refine tendsto_finsetSum _ fun l hl => ?_
  obtain ⟨hil, hlj⟩ := Finset.mem_Ico.mp hl
  have h1 := ((cellW_tendsto hf hT hk hx (hlj.trans_le hj)).sub_const (f x * (1/k))).abs
  have h2 := ((chordDev_tendsto hf hT hk hx hd hil hlj hj).sub_const
    (-(a₁/2 * (((l:ℝ)-i)*(1/k)) * (((j:ℝ)-l)*(1/k))))).abs
  rw [sub_self, abs_zero] at h1 h2
  simpa using (h1.mul_const (1/a)).add ((h2.div_const (a^2)).const_mul (f x * (1/k)))

theorem tubeErr₁_tendsto (hT : 0 < T) (hk : 0 < k) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) (i j : ℕ) :
    Tendsto (tubeErr₁ a f T k x i j) atTop (𝓝 0) := by
  rw [← Finset.sum_const_zero (s := Finset.Ico i j)]
  refine tendsto_finsetSum _ fun l _ => ?_
  have h1 := (((Real.continuous_sqrt.tendsto _).comp (cellLen_tendsto hT hk)).sub_const
    (√(1/(k:ℝ)))).abs
  rw [sub_self, abs_zero] at h1
  simpa using ((h1.mul_const 2).div_const (a^2)).const_mul (f x * (1/k))

end OracleCount.SharpCount
