module

public import SharpRisk.BlockBias
public import SharpRisk.Model
public import SharpRisk.Weak
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # The block that contains a point: joint limit of the counts

The normalized count errors of the m cells of the block of x converge jointly in law to √(f x)
times independent standard normal variables. This is the second half of Lemma 12 of the note. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

variable {N m n T k : ℕ} {f g : ℝ → ℝ} {x : ℝ}

/-! ### Linear combinations of cell indicators -/

/-- Indicator of the cell l of the mesh z. -/
def cellInd (z : ℕ → ℝ) (l : ℕ) (u : ℝ) : ℝ := (Ico (z l) (z (l+1))).indicator (fun _ => 1) u

/-- Probability of the cell l. -/
def cellProb (f : ℝ → ℝ) (z : ℕ → ℝ) (l : ℕ) : ℝ := prim f (z (l+1)) - prim f (z l)

/-- Centered linear combination of the cell indicators. -/
def cellLin (f : ℝ → ℝ) (z : ℕ → ℝ) (t : Fin m → ℝ) (u : ℝ) : ℝ :=
  ∑ l : Fin m, t l * (cellInd z l u - cellProb f z l)

theorem cellInd_01 (z : ℕ → ℝ) (l : ℕ) (u : ℝ) : cellInd z l u = 0 ∨ cellInd z l u = 1 := by
  unfold cellInd; by_cases h : u ∈ Ico (z l) (z (l+1)) <;> simp [h]

theorem cellInd_measurable (z : ℕ → ℝ) (l : ℕ) : Measurable (cellInd z l) :=
  measurable_const.indicator measurableSet_Ico

theorem cellLin_measurable (f : ℝ → ℝ) (z : ℕ → ℝ) (t : Fin m → ℝ) :
    Measurable (cellLin f z t) :=
  Finset.measurable_fun_sum _ fun l _ => ((cellInd_measurable z l).sub_const _).const_mul _

theorem cellInd_integrable (hD : Dens f g) (z : ℕ → ℝ) (l : ℕ) :
    Integrable (cellInd z l) (densLaw f) := by
  have := hD.prob
  exact (integrable_const 1).indicator measurableSet_Ico

theorem cellInd_mean (hD : Dens f g) {z : ℕ → ℝ} (hz : Monotone z) {l : ℕ} (h0 : 0 ≤ z l)
    (h1 : z (l+1) ≤ 1) : ∫ u, cellInd z l u ∂densLaw f = cellProb f z l := by
  have hle : z l ≤ z (l+1) := hz (Nat.le_succ l)
  unfold cellInd cellProb
  rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, densLaw, withDensity_apply _ measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico]
  have h2 : (Ico (z l) (z (l+1)) ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume] Ioc (z l) (z (l+1)) := by
    filter_upwards [Measure.ae_ne volume (z l), Measure.ae_ne volume (z (l+1))] with u hu hu'
    refine ⟨fun h => ⟨h.1.1.lt_of_ne hu.symm, h.1.2.le⟩, fun h => ?_⟩
    exact ⟨⟨h.1.le, h.2.lt_of_ne hu'⟩, h0.trans_lt h.1, h.2.trans h1⟩
  rw [Measure.restrict_congr_set h2, ← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall hD.nonneg) hD.cont.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le hle, ← prim_sub hD.cont]

theorem cellProb_mem (hD : Dens f g) {z : ℕ → ℝ} (hz : Monotone z) {l : ℕ} (h0 : 0 ≤ z l)
    (h1 : z (l+1) ≤ 1) : cellProb f z l ∈ Icc (0:ℝ) 1 := by
  have h2 := hD.mono (hz (Nat.le_succ l))
  have h3 := hD.mono h0
  have h4 := hD.mono h1
  rw [prim_zero] at h3
  rw [hD.prim_one] at h4
  exact ⟨by unfold cellProb; linarith, by unfold cellProb; linarith⟩

section Combination
variable {z : ℕ → ℝ} {t : Fin m → ℝ}

theorem cellLin_bound (hD : Dens f g) (hz : Monotone z) (h0 : 0 ≤ z 0) (h1 : z m ≤ 1) (u : ℝ) :
    |cellLin f z t u| ≤ ∑ l, |t l| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  have h2 := cellProb_mem hD hz (h0.trans (hz (Nat.zero_le l))) ((hz l.isLt).trans h1)
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ?_)
  rcases cellInd_01 z l u with h | h <;> rw [h] <;> constructor <;> linarith [h2.1, h2.2]

theorem cellLin_mean (hD : Dens f g) (hz : Monotone z) (h0 : 0 ≤ z 0) (h1 : z m ≤ 1) :
    ∫ u, cellLin f z t u ∂densLaw f = 0 := by
  have := hD.prob
  have hi (l : Fin m) := cellInd_integrable hD z l
  have hi' (l : Fin m) : Integrable (fun u => t l * (cellInd z l u - cellProb f z l))
      (densLaw f) := ((hi l).sub (integrable_const _)).const_mul _
  unfold cellLin
  rw [integral_finsetSum _ fun l _ => hi' l]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [integral_const_mul, integral_sub (hi l) (integrable_const _),
    cellInd_mean hD hz (h0.trans (hz (Nat.zero_le l))) ((hz l.isLt).trans h1)]
  simp

/-- The cells are disjoint. -/
theorem cellInd_mul (hz : Monotone z) {l l' : ℕ} (h : l ≠ l') (u : ℝ) :
    cellInd z l u * cellInd z l' u = 0 := by
  have h1 : ∀ a b : ℕ, a < b → ¬ (u ∈ Ico (z a) (z (a+1)) ∧ u ∈ Ico (z b) (z (b+1))) :=
    fun a b hab hu => by linarith [hu.1.2, hu.2.1, hz (Nat.succ_le_of_lt hab)]
  unfold cellInd
  by_cases h2 : u ∈ Ico (z l) (z (l+1))
  · by_cases h3 : u ∈ Ico (z l') (z (l'+1))
    · rcases Nat.lt_or_gt_of_ne h with h4 | h4
      · exact absurd ⟨h2, h3⟩ (h1 _ _ h4)
      · exact absurd ⟨h3, h2⟩ (h1 _ _ h4)
    · simp [h3]
  · simp [h2]

theorem cellLin_sq (hD : Dens f g) (hz : Monotone z) (h0 : 0 ≤ z 0) (h1 : z m ≤ 1) :
    ∫ u, cellLin f z t u ^ 2 ∂densLaw f =
      ∑ l, t l ^ 2 * cellProb f z l - (∑ l, t l * cellProb f z l)^2 := by
  have := hD.prob
  have hi (l : Fin m) := cellInd_integrable hD z l
  have hp (l : Fin m) := cellInd_mean hD hz (h0.trans (hz (Nat.zero_le l))) ((hz l.isLt).trans h1)
  set c := ∑ l, t l * cellProb f z l
  have e1 (u : ℝ) : cellLin f z t u ^ 2 = ∑ l, (t l ^ 2 - 2 * c * t l) * cellInd z l u + c^2 := by
    have h2 : cellLin f z t u = ∑ l, t l * cellInd z l u - c := by
      simp only [cellLin, mul_sub, Finset.sum_sub_distrib, c]
    have h3 : (∑ l, t l * cellInd z l u)^2 = ∑ l, t l ^ 2 * cellInd z l u := by
      rw [pow_two, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single l]
      · rcases cellInd_01 z l u with h | h <;> rw [h] <;> ring
      · intro l' _ hne
        have h4 := cellInd_mul hz (fun h => hne (Fin.ext h).symm : (l:ℕ) ≠ l') u
        calc _ = t l * t l' * (cellInd z l u * cellInd z l' u) := by ring
          _ = 0 := by rw [h4, mul_zero]
      · simp
    rw [h2, sub_sq, h3]
    simp only [sub_mul, Finset.sum_sub_distrib]
    have h4 : ∑ l, 2 * c * t l * cellInd z l u = 2 * (∑ l, t l * cellInd z l u) * c := by
      rw [mul_right_comm, Finset.mul_sum Finset.univ (fun l : Fin m => t l * cellInd z l u)]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h4]
  simp_rw [e1]
  rw [integral_add (integrable_finsetSum _ fun l _ => (hi l).const_mul _) (integrable_const _),
    integral_finsetSum _ fun l _ => (hi l).const_mul _]
  simp_rw [integral_const_mul, hp, sub_mul, Finset.sum_sub_distrib]
  have h5 : ∑ l, 2 * c * t l * cellProb f z l = 2 * c * c := by
    conv_rhs => rw [show 2 * c * c = 2 * c * ∑ l, t l * cellProb f z l from rfl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h5]; simp; ring

theorem count_err (f : ℝ → ℝ) (X : Fin n → ℝ) (z : ℕ → ℝ) (l : ℕ) :
    (n:ℝ) * massErr f X (z l) (z (l+1)) = ∑ i, (cellInd z l (X i) - cellProb f z l) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold massErr sampleMass cellInd cellProb
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sub, mul_div_cancel₀ _ hn']
  simp only [indicator_apply, mem_Ico]

theorem cellLin_sum (f : ℝ → ℝ) (X : Fin n → ℝ) (z : ℕ → ℝ) (t : Fin m → ℝ) :
    ∑ i, cellLin f z t (X i) = ∑ l : Fin m, t l * (n * massErr f X (z l) (z (l+1))) := by
  simp only [cellLin, count_err, Finset.mul_sum]
  exact Finset.sum_comm

end Combination

/-! ### The normalized counts of a block -/

/-- Normalized count errors of the cells of a block. -/
def cellVec (f : ℝ → ℝ) {n : ℕ} (N m J : ℕ) (X : Fin n → ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun l : Fin m =>
    (√((n:ℝ)/((N:ℝ)*m)))⁻¹ * (n * massErr f X (node N m J l) (node N m J (l+1)))

theorem cellVec_measurable (f : ℝ → ℝ) (n N m J : ℕ) :
    Measurable (cellVec f (n := n) N m J) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun l => ?_)
  exact ((measurable_massErr_left f n _ _).const_mul _).const_mul _

theorem cellVec_inner (f : ℝ → ℝ) (N m J : ℕ) (X : Fin n → ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    ⟪cellVec f N m J X, t⟫ =
      ∑ i, (√((n:ℝ)/((N:ℝ)*m)))⁻¹ * cellLin f (node N m J) (fun l => t l) (X i) := by
  rw [← Finset.mul_sum, cellLin_sum, Finset.mul_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [cellVec, RCLike.inner_apply, conj_trivial]
  ring

/-- Limit of the scaled variance. -/
theorem cellLin_var_tendsto (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (hx : x ∈ Ico (0:ℝ) 1)
    (t : Fin (T*k) → ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ) * ∫ u, ((√((n:ℝ)/((blocks T n:ℝ)*(T*k:ℕ))))⁻¹ *
      cellLin f (node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊) t u) ^ 2 ∂densLaw f) atTop
      (𝓝 (f x * ∑ l, t l ^ 2)) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hm' : (0:ℝ) < (T*k:ℕ) := by exact_mod_cast hm
  let M (n : ℕ) : ℝ := (blocks T n:ℝ)*(T*k:ℕ)
  let z (n : ℕ) : ℕ → ℝ := node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊
  have hM : Tendsto M atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (blocks_atTop hT)).atTop_mul_const hm'
  have hpt (i : ℕ) (hi : i ≤ T*k) : Tendsto (fun n => z n i) atTop (𝓝 x) :=
    block_point_tendsto hT hx.1 (Eventually.of_forall fun n =>
      ⟨node_ge_first _ _ _ i, node_le_last hm hi _ _⟩)
  have hp (l : Fin (T*k)) : Tendsto (fun n => M n * cellProb f (z n) l) atTop (𝓝 (f x)) := by
    refine (mean_tendsto hD.cont ?_ (hpt l l.isLt.le) (hpt (l+1) l.isLt)).congr fun n => ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact node_strict (blocks_pos hT hn) hm _ (Nat.lt_succ_self _)
    · simp only [z, node_sub, cellProb, M]
      push_cast
      rw [add_sub_cancel_left, one_div, div_inv_eq_mul, mul_comm]
  have hp0 (l : Fin (T*k)) : Tendsto (fun n => cellProb f (z n) l) atTop (𝓝 0) := by
    have h1 := (hp l).mul (tendsto_inv_atTop_zero.comp hM)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hM.eventually_gt_atTop 0] with n hn
    simp only [Function.comp]; field_simp
  have h1 : Tendsto (fun n => ∑ l, t l ^ 2 * (M n * cellProb f (z n) l) -
      (∑ l, t l * cellProb f (z n) l) * ∑ l, t l * (M n * cellProb f (z n) l)) atTop
      (𝓝 (∑ l, t l ^ 2 * f x - (∑ l, t l * 0) * ∑ l, t l * f x)) :=
    (tendsto_finsetSum _ fun l _ => (hp l).const_mul _).sub
      ((tendsto_finsetSum _ fun l _ => (hp0 l).const_mul _).mul
        (tendsto_finsetSum _ fun l _ => (hp l).const_mul _))
  have e : ∑ l, t l ^ 2 * f x - (∑ l, t l * 0) * ∑ l, t l * f x = f x * ∑ l, t l ^ 2 := by
    rw [← Finset.sum_mul]; simp [mul_comm]
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hN := blocks_pos hT hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hM0 : 0 < M n := mul_pos (by exact_mod_cast hN) hm'
  simp only [mul_pow]
  rw [integral_const_mul, cellLin_sq hD (node_mono _ _ _) (node_nonneg _ _ _ _)
    (node_le_one (floor_lt hx hN) hm le_rfl), inv_pow, Real.sq_sqrt (by positivity)]
  change _ = (n:ℝ) * ((n / M n)⁻¹ * (∑ l, t l ^ 2 * cellProb f (z n) l -
    (∑ l, t l * cellProb f (z n) l)^2))
  have e1 : ∑ l, t l ^ 2 * (M n * cellProb f (z n) l) =
      M n * ∑ l, t l ^ 2 * cellProb f (z n) l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  have e2 : ∑ l, t l * (M n * cellProb f (z n) l) = M n * ∑ l, t l * cellProb f (z n) l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [e1, e2]
  field_simp

/-- The limit law: √b times m independent standard normal variables. -/
def limitVec (b : ℝ) (m : ℕ) (g : ℕ → ℝ) : EuclideanSpace ℝ (Fin m) :=
  √b • WithLp.toLp 2 fun l : Fin m => g l

theorem limitVec_measurable (b : ℝ) (m : ℕ) : Measurable (limitVec b m) := by
  have h1 : Measurable fun (g : ℕ → ℝ) (l : Fin m) => g l :=
    measurable_pi_iff.2 fun l => measurable_pi_apply _
  have h3 : Measurable fun g : ℕ → ℝ =>
      (WithLp.toLp 2 fun l : Fin m => g l : EuclideanSpace ℝ (Fin m)) :=
    (WithLp.measurable_toLp 2 _).comp h1
  exact h3.const_smul (√b)

theorem limitVec_charFun {b : ℝ} (hb : 0 ≤ b) (m : ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    charFun (gaussLaw.map (limitVec b m)) t =
      Complex.exp (-((b * ∑ l, t l ^ 2 : ℝ) : ℂ)/2) := by
  have h1 : Measurable fun (g : ℕ → ℝ) (l : Fin m) => g l :=
    measurable_pi_iff.2 fun l => measurable_pi_apply _
  have h2 : gaussLaw.map (fun g => (WithLp.toLp 2 fun l : Fin m => g l : EuclideanSpace ℝ (Fin m)))
      = stdGaussian (EuclideanSpace ℝ (Fin m)) := by
    rw [← map_pi_eq_stdGaussian, ← gaussLaw_fin, Measure.map_map (WithLp.measurable_toLp 2 _) h1]
    rfl
  have h3 : Measurable fun g : ℕ → ℝ =>
      (WithLp.toLp 2 fun l : Fin m => g l : EuclideanSpace ℝ (Fin m)) :=
    (WithLp.measurable_toLp 2 _).comp h1
  unfold limitVec
  rw [charFun_map_smul_comp h3.aemeasurable, h2, charFun_stdGaussian,
    ← Complex.ofReal_pow, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hb, EuclideanSpace.real_norm_sq_eq]

/-- **Joint limit of the counts.** -/
theorem cellVec_tendsto (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (hx : x ∈ Ico (0:ℝ) 1)
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (T*k)))}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin (T*k)))}
    (hμ : ∀ n, (μ n : Measure (EuclideanSpace ℝ (Fin (T*k)))) = (iidLaw (densLaw f) n).map
      (cellVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊))
    (hν : (ν : Measure (EuclideanSpace ℝ (Fin (T*k)))) = gaussLaw.map (limitVec (f x) (T*k))) :
    Tendsto μ atTop (𝓝 ν) := by
  have := hD.prob
  have hm : 0 < T*k := Nat.mul_pos hT hk
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  simp only [hμ, hν]
  rw [limitVec_charFun (hD.nonneg x)]
  let z (n : ℕ) : ℕ → ℝ := node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊
  let s (n : ℕ) : ℝ := (√((n:ℝ)/((blocks T n:ℝ)*(T*k:ℕ))))⁻¹
  have hz1 (n : ℕ) : z n (T*k) ≤ 1 := by
    rcases Nat.eq_zero_or_pos (blocks T n) with h | h
    · simp [z, node, h]
    · exact node_le_one (floor_lt hx h) hm le_rfl
  have hz0 (n : ℕ) : 0 ≤ z n 0 := node_nonneg _ _ _ _
  have hs : Tendsto s atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
    refine (cell_count_atTop hT hk).congr fun n => ?_
    push_cast; rw [mul_assoc]
  have hβ : Tendsto (fun n => s n * ∑ l, |t l|) atTop (𝓝 0) := by simpa using hs.mul_const _
  refine (charFun_row (μ := densLaw f) (Y := fun n u => s n * cellLin f (z n) (fun l => t l) u)
    (fun n => (cellLin_measurable f _ _).const_mul _) (fun n u => ?_) hβ (fun n => ?_)
    (cellLin_var_tendsto hD hT hk hx fun l => t l)).congr fun n => ?_
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s n)]
    exact mul_le_mul_of_nonneg_left (cellLin_bound hD (node_mono _ _ _) (hz0 n) (hz1 n) u)
      (by positivity)
  · rw [integral_const_mul, cellLin_mean hD (node_mono _ _ _) (hz0 n) (hz1 n), mul_zero]
  · rw [charFun_apply, integral_map (cellVec_measurable f n _ _ _).aemeasurable
      (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [cellVec_inner, s, z]
    rw [mul_comm]

end OracleCount.SharpRisk
