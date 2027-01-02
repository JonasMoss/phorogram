module

public import SquareRisk.Block.Means
public import JumpRisk.Oracle.Counts

/-! # Joint limit of the counts at a point with a mean square slope

The statements and proofs are those of `RoughRisk.Block.Counts`, for `LDens f`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Block
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk

variable {f : ℝ → ℝ} {d x : ℝ} {m n T k : ℕ} (h : LDens f)
include h

/-- Limit of the scaled variance. -/
theorem slope_var (hd : SlopeAt f x d) (hT : 0 < T) (hk : 0 < k) (hx1 : x ∈ Ico (0:ℝ) 1)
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
  have hp (l : Fin (T*k)) : Tendsto (fun n => K n * p n l) atTop (𝓝 (f x)) := by
    refine (cell_means h hT hk hx1.1 hd (Nat.lt_succ_self l) l.isLt).congr fun n => ?_
    simp only [z, node_sub, p, K]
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
theorem slope_counts (hd : SlopeAt f x d) (hT : 0 < T) (hk : 0 < k) (hx1 : x ∈ Ico (0:ℝ) 1)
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
    (slope_var h hd hT hk hx1 fun l => t l)).congr fun n => ?_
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

end OracleCount.SquareRisk.Block
