module

public import JumpRisk.Oracle.Law
public import SharpRisk.BlockLimit

/-! # Joint limit of the counts at a point of continuity

The normalized count errors of the cells of the block of x converge jointly in law to √(f x) times
independent standard normal variables. Continuity of f at x is enough. The count errors are those
of a uniform sample for transformed cells, so the algebra for continuous densities applies. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {M x : ℝ} {m n T k : ℕ}

namespace BDens
variable (h : BDens f M)
include h

/-- Means of f over intervals that shrink to x. -/
theorem mean_tendsto (hx : ContinuousAt f x) {l r : ℕ → ℝ} (hlr : ∀ᶠ n in atTop, l n < r n)
    (hl : Tendsto l atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 x)) :
    Tendsto (fun n => (prim f (r n) - prim f (l n)) / (r n - l n)) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hx (ε/2) (half_pos hε)
  filter_upwards [hlr, Metric.tendsto_nhds.mp hl δ hδ, Metric.tendsto_nhds.mp hr δ hδ]
    with n h1 h2 h3
  have hw := sub_pos.mpr h1
  rw [Real.dist_eq, abs_lt] at h2 h3
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := l n) (b := r n)
    (f := fun y => f y - f x) (C := ε/2) fun y hy => by
      rw [uIoc_of_le h1.le] at hy
      rw [← dist_eq_norm]
      refine (hd ?_).le
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
  rw [intervalIntegral.integral_sub (h.int _ _) intervalIntegrable_const, ← h.prim_sub,
    intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hw] at h4
  rw [Real.dist_eq, div_sub' hw.ne', abs_div, abs_of_pos hw, div_lt_iff₀ hw]
  nlinarith

/-- Limit of the scaled variance. -/
theorem var_tendsto (hx : ContinuousAt f x) (hT : 0 < T) (hk : 0 < k) (hx1 : x ∈ Ico (0:ℝ) 1)
    (t : Fin (T*k) → ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ) * ∫ u, ((√((n:ℝ)/((blocks T n:ℝ)*(T*k:ℕ))))⁻¹ *
      cellLin (fun _ => 1) (fun i => prim f (node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ i)) t u)
        ^ 2 ∂densLaw fun _ => 1) atTop (𝓝 (f x * ∑ l, t l ^ 2)) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hm' : (0:ℝ) < (T*k:ℕ) := by exact_mod_cast hm
  let K (n : ℕ) : ℝ := (blocks T n:ℝ)*(T*k:ℕ)
  let z (n : ℕ) : ℕ → ℝ := node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊
  let p (n l : ℕ) : ℝ := prim f (z n (l+1)) - prim f (z n l)
  have hK : Tendsto K atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (blocks_atTop hT)).atTop_mul_const hm'
  have hpt (i : ℕ) (hi : i ≤ T*k) : Tendsto (fun n => z n i) atTop (𝓝 x) :=
    block_point_tendsto hT hx1.1 (Eventually.of_forall fun n =>
      ⟨node_ge_first _ _ _ i, node_le_last hm hi _ _⟩)
  have hp (l : Fin (T*k)) : Tendsto (fun n => K n * p n l) atTop (𝓝 (f x)) := by
    refine (h.mean_tendsto hx ?_ (hpt l l.isLt.le) (hpt (l+1) l.isLt)).congr fun n => ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact node_strict (blocks_pos hT hn) hm _ (Nat.lt_succ_self _)
    · simp only [z, node_sub, p, K]
      push_cast
      rw [add_sub_cancel_left, one_div, div_inv_eq_mul, mul_comm]
  have hp0 (l : Fin (T*k)) : Tendsto (fun n => p n l) atTop (𝓝 0) := by
    have h1 := (hp l).mul (tendsto_inv_atTop_zero.comp hK)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hK.eventually_gt_atTop 0] with n hn
    simp only [Function.comp]; field_simp
  have h1 : Tendsto (fun n => ∑ l, t l ^ 2 * (K n * p n l) -
      (∑ l, t l * p n l) * ∑ l, t l * (K n * p n l)) atTop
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
  have hK0 : 0 < K n := mul_pos (by exact_mod_cast hN) hm'
  have hz (i : ℕ) (hi : i ≤ T*k) := h.prim_mem
    ⟨node_nonneg _ _ _ i, node_le_one (floor_lt hx1 hN) hm hi⟩
  simp only [mul_pow]
  rw [integral_const_mul,
    cellLin_sq (z := fun i => prim f (z n i)) uniDens (h.mono.comp (node_mono _ _ _))
      (hz 0 (Nat.zero_le _)).1 (hz _ le_rfl).2, inv_pow, Real.sq_sqrt (by positivity)]
  simp only [cellProb, prim_uni]
  change _ = (n:ℝ) * ((n / K n)⁻¹ * (∑ l, t l ^ 2 * p n l - (∑ l, t l * p n l)^2))
  have e1 : ∑ l, t l ^ 2 * (K n * p n l) = K n * ∑ l, t l ^ 2 * p n l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  have e2 : ∑ l, t l * (K n * p n l) = K n * ∑ l, t l * p n l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [e1, e2]
  field_simp

/-- **Joint limit of the counts.** -/
theorem counts_tendsto (hx : ContinuousAt f x) (hT : 0 < T) (hk : 0 < k) (hx1 : x ∈ Ico (0:ℝ) 1)
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (T*k)))}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin (T*k)))}
    (hμ : ∀ n, (μ n : Measure (EuclideanSpace ℝ (Fin (T*k)))) = (iidLaw (densLaw f) n).map
      (cellVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊))
    (hν : (ν : Measure (EuclideanSpace ℝ (Fin (T*k)))) = gaussLaw.map (limitVec (f x) (T*k))) :
    Tendsto μ atTop (𝓝 ν) := by
  have := uniDens.prob
  have hm : 0 < T*k := Nat.mul_pos hT hk
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  simp only [hμ, hν]
  rw [limitVec_charFun (h.nonneg x)]
  let z (n : ℕ) : ℕ → ℝ := fun i => prim f (node (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ i)
  let s (n : ℕ) : ℝ := (√((n:ℝ)/((blocks T n:ℝ)*(T*k:ℕ))))⁻¹
  have hzm (n : ℕ) : Monotone (z n) := h.mono.comp (node_mono _ _ _)
  have hz1 (n : ℕ) : z n (T*k) ≤ 1 := by
    refine (h.prim_mem ⟨node_nonneg _ _ _ _, ?_⟩).2
    rcases Nat.eq_zero_or_pos (blocks T n) with h | h
    · simp [node, h]
    · exact node_le_one (floor_lt hx1 h) hm le_rfl
  have hz0 (n : ℕ) : 0 ≤ z n 0 := prim_zero.symm.trans_le (h.mono (node_nonneg _ _ _ _))
  have hs : Tendsto s atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
    refine (cell_count_atTop hT hk).congr fun n => ?_
    push_cast; rw [mul_assoc]
  have hβ : Tendsto (fun n => s n * ∑ l, |t l|) atTop (𝓝 0) := by simpa using hs.mul_const _
  refine (charFun_row (μ := densLaw fun _ => 1)
    (Y := fun n u => s n * cellLin (fun _ => 1) (z n) (fun l => t l) u)
    (fun n => (cellLin_measurable _ _ _).const_mul _) (fun n u => ?_) hβ (fun n => ?_)
    (h.var_tendsto hx hT hk hx1 fun l => t l)).congr fun n => ?_
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s n)]
    exact mul_le_mul_of_nonneg_left (cellLin_bound uniDens (hzm n) (hz0 n) (hz1 n) u)
      (by positivity)
  · rw [integral_const_mul, cellLin_mean uniDens (hzm n) (hz0 n) (hz1 n), mul_zero]
  · have hu := h.unif n
    rw [charFun_apply, integral_map (cellVec_measurable f n _ _ _).aemeasurable (by fun_prop),
      ← hu.map_eq, integral_map hu.measurable.aemeasurable]
    · refine integral_congr_ae ((h.ae_massErr n).mono fun X hX => ?_)
      have e : ⟪cellVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ X, t⟫ =
          ∑ i, s n * cellLin (fun _ => 1) (z n) (fun l => t l) (prim f (X i)) := by
        rw [← Finset.mul_sum, cellLin_sum (fun _ => 1) (fun i => prim f (X i)), Finset.mul_sum,
          PiLp.inner_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [cellVec, RCLike.inner_apply, conj_trivial, hX, s, z]
        ring
      simp only [e]
      rw [mul_comm]
    · refine (Measurable.aestronglyMeasurable ?_)
      have := cellLin_measurable (fun _ => 1) (z n) (fun l => t l)
      fun_prop

end BDens
end OracleCount.JumpRisk
