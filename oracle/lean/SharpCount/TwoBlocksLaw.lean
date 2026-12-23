module

public import SharpRisk.BlockLimit

/-! # Joint limit of the counts of two blocks

For x ≠ y the blocks of x and y are different when n is large. Their normalized counts converge
jointly to a pair of independent vectors. The counts of both blocks form a sum over the
observations, so `charFun_row` applies. The mixed second moment is of order one over the number of
blocks. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {n N m T k : ℕ} {f g : ℝ → ℝ} {x y : ℝ}

/-! ### Blocks of different points -/

theorem floor_ne (hT : 0 < T) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    ∀ᶠ n in atTop, ⌊(blocks T n:ℝ)*x⌋₊ ≠ ⌊(blocks T n:ℝ)*y⌋₊ := by
  have h0 : 0 < |x-y|/2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hxy))
  filter_upwards [(inv_blocks_tendsto hT).eventually_lt_const h0, eventually_gt_atTop 0]
    with n h1 hn he
  have hN := blocks_pos hT hn
  have h2 := block_dist hx hN (y := (⌊(blocks T n:ℝ) * x⌋₊:ℝ)/blocks T n)
    ⟨le_rfl, by gcongr; linarith⟩
  have h3 := block_dist hy hN (y := (⌊(blocks T n:ℝ) * y⌋₊:ℝ)/blocks T n)
    ⟨le_rfl, by gcongr; linarith⟩
  rw [← he] at h3
  have h4 := abs_sub_le x ((⌊(blocks T n:ℝ) * x⌋₊:ℝ)/blocks T n) y
  rw [abs_sub_comm x (_/_)] at h4
  linarith

/-- The indicators of cells of different blocks have product zero. -/
theorem cellInd_blocks (hm : 0 < m) {J K : ℕ} (hJK : J < K) {l l' : ℕ} (hl : l < m) (u : ℝ) :
    cellInd (node N m J) l u * cellInd (node N m K) l' u = 0 := by
  have h1 : node N m J (l+1) ≤ node N m K l' := by
    refine (node_le_last hm hl N J).trans (le_trans ?_ (node_ge_first N m K l'))
    have : (J:ℝ)+1 ≤ K := by exact_mod_cast hJK
    gcongr
  unfold cellInd
  by_cases h2 : u ∈ Ico (node N m J l) (node N m J (l+1))
  · have h3 : u ∉ Ico (node N m K l') (node N m K (l'+1)) := fun h => by
      linarith [h2.2, h.1]
    simp [h3]
  · simp [h2]

theorem cellLin_eq (f : ℝ → ℝ) (z : ℕ → ℝ) (t : Fin m → ℝ) (u : ℝ) :
    cellLin f z t u = ∑ l, t l * cellInd z l u - ∑ l, t l * cellProb f z l := by
  simp only [cellLin, mul_sub, Finset.sum_sub_distrib]

/-- Mixed second moment of the counts of two blocks. -/
theorem cellLin_mixed (hD : Dens f g) (hm : 0 < m) {J K : ℕ} (hJ : J < N) (hK : K < N)
    (hJK : J ≠ K) (t s : Fin m → ℝ) :
    ∫ u, cellLin f (node N m J) t u * cellLin f (node N m K) s u ∂densLaw f =
      -((∑ l, t l * cellProb f (node N m J) l) * ∑ l, s l * cellProb f (node N m K) l) := by
  have := hD.prob
  let z (J : ℕ) := node N m J
  have hi (J : ℕ) (t : Fin m → ℝ) :
      Integrable (fun u => ∑ l, t l * cellInd (z J) l u) (densLaw f) :=
    integrable_finsetSum _ fun l _ => (cellInd_integrable hD (z J) l).const_mul _
  have hp {J : ℕ} (hJ : J < N) (t : Fin m → ℝ) :
      ∫ u, ∑ l, t l * cellInd (z J) l u ∂densLaw f = ∑ l, t l * cellProb f (z J) l := by
    rw [integral_finsetSum Finset.univ (f := fun (l : Fin m) u => t l * cellInd (z J) l u)
      fun l _ => (cellInd_integrable hD (z J) l).const_mul _]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, cellInd_mean hD (node_mono _ _ _) (node_nonneg _ _ _ _)
      (node_le_one hJ hm l.isLt)]
  have h0 (u : ℝ) : (∑ l, t l * cellInd (z J) l u) * (∑ l, s l * cellInd (z K) l u) = 0 := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun l' _ => ?_
    have h1 : cellInd (z J) l u * cellInd (z K) l' u = 0 := by
      rcases Nat.lt_or_gt_of_ne hJK with h | h
      · exact cellInd_blocks hm h l.isLt u
      · rw [mul_comm]; exact cellInd_blocks hm h l'.isLt u
    calc _ = t l * s l' * (cellInd (z J) l u * cellInd (z K) l' u) := by ring
      _ = 0 := by rw [h1, mul_zero]
  set c := ∑ l, t l * cellProb f (z J) l
  set d := ∑ l, s l * cellProb f (z K) l
  have e (u : ℝ) : cellLin f (z J) t u * cellLin f (z K) s u =
      c * d - d * (∑ l, t l * cellInd (z J) l u) - c * ∑ l, s l * cellInd (z K) l u := by
    rw [cellLin_eq, cellLin_eq]
    linear_combination h0 u
  change ∫ u, cellLin f (z J) t u * cellLin f (z K) s u ∂densLaw f = _
  simp_rw [e]
  have i1 : Integrable (fun u => c * d - d * (∑ l, t l * cellInd (z J) l u)) (densLaw f) :=
    (integrable_const _).sub ((hi J t).const_mul d)
  rw [integral_sub i1 ((hi K s).const_mul c),
    integral_sub (integrable_const _) ((hi J t).const_mul d), integral_const_mul d,
    integral_const_mul c fun u => ∑ l, s l * cellInd (z K) l u, hp hJ, hp hK]
  simp only [integral_const, probReal_univ, one_smul]
  change c * d - d * c - c * d = _
  ring

/-! ### Cell probabilities -/

theorem cellProb_scaled (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (hx : 0 ≤ x)
    (t : Fin (T*k) → ℝ) :
    Tendsto (fun n : ℕ => ((blocks T n:ℝ)*(T*k:ℕ)) *
      ∑ l, t l * cellProb f (node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊) l) atTop
        (𝓝 (∑ l, t l * f x)) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hpt (i : ℕ) (hi : i ≤ T*k) : Tendsto
      (fun n => node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ i) atTop (𝓝 x) :=
    block_point_tendsto hT hx (Eventually.of_forall fun n =>
      ⟨node_ge_first _ _ _ i, node_le_last hm hi _ _⟩)
  have hp (l : Fin (T*k)) : Tendsto (fun n => ((blocks T n:ℝ)*(T*k:ℕ)) *
      cellProb f (node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊) l) atTop (𝓝 (f x)) := by
    refine (mean_tendsto hD.cont ?_ (hpt l l.isLt.le) (hpt (l+1) l.isLt)).congr fun n => ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact node_strict (blocks_pos hT hn) hm _ (Nat.lt_succ_self _)
    · simp only [node_sub, cellProb]
      push_cast
      rw [add_sub_cancel_left, one_div, div_inv_eq_mul, mul_comm]
  refine (tendsto_finsetSum _ fun l _ => (hp l).const_mul (t l)).congr fun n => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-! ### The joint limit -/

/-- Normalized counts of two blocks. -/
def pairVec (f : ℝ → ℝ) {n : ℕ} (N m J K : ℕ) (X : Fin n → ℝ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2 (cellVec f N m J X, cellVec f N m K X)

theorem pairVec_measurable (f : ℝ → ℝ) (n N m J K : ℕ) :
    Measurable (pairVec f (n := n) N m J K) :=
  (WithLp.measurable_toLp 2 _).comp
    ((cellVec_measurable f n N m J).prodMk (cellVec_measurable f n N m K))

theorem pair_tendsto (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (hx : x ∈ Ico (0:ℝ) 1)
    (hy : y ∈ Ico (0:ℝ) 1) (hxy : x ≠ y)
    {μ : ℕ → ProbabilityMeasure
      (WithLp 2 (EuclideanSpace ℝ (Fin (T*k)) × EuclideanSpace ℝ (Fin (T*k))))}
    {ν : ProbabilityMeasure
      (WithLp 2 (EuclideanSpace ℝ (Fin (T*k)) × EuclideanSpace ℝ (Fin (T*k))))}
    (hμ : ∀ n, (μ n : Measure _) = (iidLaw (densLaw f) n).map
      (pairVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ ⌊(blocks T n:ℝ)*y⌋₊))
    (hν : (ν : Measure _) = ((gaussLaw.map (limitVec (f x) (T*k))).prod
      (gaussLaw.map (limitVec (f y) (T*k)))).map (WithLp.toLp 2)) :
    Tendsto μ atTop (𝓝 ν) := by
  have := hD.prob
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hm' : (0:ℝ) < (T*k:ℕ) := by exact_mod_cast hm
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  have hp1 : IsProbabilityMeasure (gaussLaw.map (limitVec (f x) (T*k))) := inferInstance
  have hp2 : IsProbabilityMeasure (gaussLaw.map (limitVec (f y) (T*k))) := inferInstance
  simp only [hμ, hν]
  rw [charFun_prod, limitVec_charFun (hD.nonneg x), limitVec_charFun (hD.nonneg y),
    ← Complex.exp_add]
  set t₁ : Fin (T*k) → ℝ := fun l => (WithLp.ofLp t).1 l with ht₁
  set t₂ : Fin (T*k) → ℝ := fun l => (WithLp.ofLp t).2 l with ht₂
  let z (x : ℝ) (n : ℕ) : ℕ → ℝ := node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊
  let s (n : ℕ) : ℝ := (√((n:ℝ)/((blocks T n:ℝ)*(T*k:ℕ))))⁻¹
  let M (n : ℕ) : ℝ := (blocks T n:ℝ)*(T*k:ℕ)
  have hz1 {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (n : ℕ) : z x n (T*k) ≤ 1 := by
    rcases Nat.eq_zero_or_pos (blocks T n) with h | h
    · simp [z, node, h]
    · exact node_le_one (floor_lt hx h) hm le_rfl
  have hz0 (x : ℝ) (n : ℕ) : 0 ≤ z x n 0 := node_nonneg _ _ _ _
  have hzm (x : ℝ) (n : ℕ) : Monotone (z x n) := node_mono _ _ _
  have hs0 (n : ℕ) : 0 ≤ s n := by positivity
  have hs : Tendsto s atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
    refine (cell_count_atTop hT hk).congr fun n => ?_
    push_cast; rw [mul_assoc]
  have hβ : Tendsto (fun n => s n * (∑ l, |t₁ l| + ∑ l, |t₂ l|)) atTop (𝓝 0) := by
    simpa using hs.mul_const _
  have hM : Tendsto M atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (blocks_atTop hT)).atTop_mul_const hm'
  let Y (n : ℕ) (u : ℝ) : ℝ := s n * cellLin f (z x n) t₁ u + s n * cellLin f (z y n) t₂ u
  have hY1 {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (t : Fin (T*k) → ℝ) (n : ℕ) (u : ℝ) :
      |s n * cellLin f (z x n) t u| ≤ s n * ∑ l, |t l| := by
    rw [abs_mul, abs_of_nonneg (hs0 n)]
    exact mul_le_mul_of_nonneg_left (cellLin_bound hD (hzm x n) (hz0 x n) (hz1 hx n) u) (hs0 n)
  have hYm (x : ℝ) (t : Fin (T*k) → ℝ) (n : ℕ) :
      Measurable fun u => s n * cellLin f (z x n) t u := (cellLin_measurable f _ _).const_mul _
  have hYi {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (t : Fin (T*k) → ℝ) (n : ℕ) :
      Integrable (fun u => s n * cellLin f (z x n) t u) (densLaw f) :=
    Integrable.of_bound (hYm x t n).aestronglyMeasurable _ (ae_of_all _ (hY1 hx t n))
  have hYs {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (t : Fin (T*k) → ℝ) (n : ℕ) :
      MemLp (fun u => s n * cellLin f (z x n) t u) 2 (densLaw f) :=
    MemLp.of_bound (hYm x t n).aestronglyMeasurable _ (ae_of_all _ (hY1 hx t n))
  -- the mixed moment
  have hmix : Tendsto (fun n : ℕ => (n:ℝ) * ∫ u, (s n * cellLin f (z x n) t₁ u) *
      (s n * cellLin f (z y n) t₂ u) ∂densLaw f) atTop (𝓝 0) := by
    have h1 := ((cellProb_scaled hD hT hk hx.1 t₁).mul
      (cellProb_scaled hD hT hk hy.1 t₂)).mul (tendsto_inv_atTop_zero.comp hM)
    rw [mul_zero] at h1
    have h2 := h1.neg
    rw [neg_zero] at h2
    refine h2.congr' ?_
    filter_upwards [floor_ne hT hx.1 hy.1 hxy, eventually_gt_atTop 0] with n hne hn
    have hN := blocks_pos hT hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hM0 : 0 < M n := mul_pos (by exact_mod_cast hN) hm'
    have e (u : ℝ) : (s n * cellLin f (z x n) t₁ u) * (s n * cellLin f (z y n) t₂ u) =
        s n ^ 2 * (cellLin f (z x n) t₁ u * cellLin f (z y n) t₂ u) := by ring
    simp_rw [e]
    rw [integral_const_mul, cellLin_mixed hD hm (floor_lt hx hN) (floor_lt hy hN) hne]
    have hs2 : s n ^ 2 = (n / M n)⁻¹ := by
      simp only [s]; rw [inv_pow, Real.sq_sqrt (by positivity)]
    rw [hs2]
    change -(M n * _ * (M n * _) * (M n)⁻¹) = _
    field_simp
  have hv : Tendsto (fun n : ℕ => (n:ℝ) * ∫ u, Y n u ^ 2 ∂densLaw f) atTop
      (𝓝 (f x * ∑ l, t₁ l ^ 2 + f y * ∑ l, t₂ l ^ 2)) := by
    have h1 := ((cellLin_var_tendsto hD hT hk hx t₁).add
      (cellLin_var_tendsto hD hT hk hy t₂)).add (hmix.const_mul 2)
    rw [mul_zero, add_zero] at h1
    refine h1.congr fun n => ?_
    have i1 := (hYs hx t₁ n).integrable_sq
    have i2 := (hYs hy t₂ n).integrable_sq
    have i3 : Integrable (fun u => (s n * cellLin f (z x n) t₁ u) *
      (s n * cellLin f (z y n) t₂ u)) (densLaw f) := (hYs hx t₁ n).integrable_mul (hYs hy t₂ n)
    have e (u : ℝ) : Y n u ^ 2 = ((s n * cellLin f (z x n) t₁ u)^2 +
        (s n * cellLin f (z y n) t₂ u)^2) + 2 * ((s n * cellLin f (z x n) t₁ u) *
          (s n * cellLin f (z y n) t₂ u)) := by simp only [Y]; ring
    have i4 : Integrable (fun u => (s n * cellLin f (z x n) t₁ u)^2 +
      (s n * cellLin f (z y n) t₂ u)^2) (densLaw f) := i1.add i2
    simp_rw [e]
    rw [integral_add i4 (i3.const_mul 2), integral_add i1 i2, integral_const_mul]
    ring
  have key := charFun_row (μ := densLaw f) (Y := Y)
    (fun n => (hYm x t₁ n).add (hYm y t₂ n)) (fun n u => (abs_add_le _ _).trans
      ((add_le_add (hY1 hx t₁ n u) (hY1 hy t₂ n u)).trans_eq (mul_add _ _ _).symm)) hβ
    (fun n => by
      simp only [Y]
      rw [integral_add (hYi hx t₁ n) (hYi hy t₂ n), integral_const_mul, integral_const_mul,
        cellLin_mean hD (hzm x n) (hz0 x n) (hz1 hx n),
        cellLin_mean hD (hzm y n) (hz0 y n) (hz1 hy n)]
      simp) hv
  have e : -((f x * ∑ l, t₁ l ^ 2 + f y * ∑ l, t₂ l ^ 2 : ℝ) : ℂ)/2 =
      -((f x * ∑ l, t₁ l ^ 2 : ℝ) : ℂ)/2 + -((f y * ∑ l, t₂ l ^ 2 : ℝ) : ℂ)/2 := by
    push_cast; ring
  rw [e] at key
  refine key.congr fun n => ?_
  rw [charFun_apply, integral_map (pairVec_measurable f n _ _ _ _).aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  have h1 : ⟪pairVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ ⌊(blocks T n:ℝ)*y⌋₊ X, t⟫ =
      ∑ i, Y n (X i) := by
    rw [WithLp.prod_inner_apply]
    change ⟪cellVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ X, (WithLp.ofLp t).1⟫ +
      ⟪cellVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*y⌋₊ X, (WithLp.ofLp t).2⟫ = _
    rw [cellVec_inner, cellVec_inner, ← Finset.sum_add_distrib]
  simp only [h1]
  rw [mul_comm]

end OracleCount.SharpCount
