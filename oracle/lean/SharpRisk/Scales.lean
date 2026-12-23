module

public import SharpRisk.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Scales and integrability on one block

* Arithmetic of the mesh points `node N m J i` and of the number of blocks `blocks T n`.
* `blockOpt` is nonnegative and integrable, and one bin on the block bounds its mean. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

variable {N m J n T k : ℕ} {f g : ℝ → ℝ}

/-! ### Mesh points -/

theorem node_first (N m J : ℕ) : node N m J 0 = (J:ℝ)/N := by simp [node]

theorem node_end (N J : ℕ) (hm : 0 < m) : node N m J m = ((J:ℝ)+1)/N := by
  have : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [node]
  have : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [node]; field_simp

theorem node_sub (N m J i j : ℕ) :
    node N m J j - node N m J i = ((j:ℝ) - i) / ((N:ℝ)*m) := by
  rw [node, node]; ring

theorem node_mono (N m J : ℕ) : Monotone (node N m J) := fun i j h => by
  have h1 : (i:ℝ) ≤ j := by exact_mod_cast h
  have h2 : 0 ≤ ((j:ℝ) - i) / ((N:ℝ)*m) := div_nonneg (by linarith) (by positivity)
  linarith [node_sub N m J i j]

theorem node_strict (hN : 0 < N) (hm : 0 < m) (J : ℕ) {i j : ℕ} (h : i < j) :
    node N m J i < node N m J j := by
  have h1 : (i:ℝ) < j := by exact_mod_cast h
  have h2 : 0 < ((j:ℝ) - i) / ((N:ℝ)*m) := div_pos (by linarith) (by positivity)
  linarith [node_sub N m J i j]

theorem node_nonneg (N m J i : ℕ) : 0 ≤ node N m J i := by rw [node]; positivity

theorem node_le_last {i : ℕ} (hm : 0 < m) (hi : i ≤ m) (N J : ℕ) :
    node N m J i ≤ ((J:ℝ)+1)/N := (node_mono N m J hi).trans_eq (node_end N J hm)

theorem node_ge_first (N m J i : ℕ) : (J:ℝ)/N ≤ node N m J i :=
  (node_first N m J).symm.trans_le (node_mono N m J (Nat.zero_le i))

theorem block_end_le (hJ : J < N) : ((J:ℝ)+1)/N ≤ 1 := by
  have h1 : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le J).trans_lt hJ
  rw [div_le_one h1]; exact_mod_cast hJ

theorem node_le_one {i : ℕ} (hJ : J < N) (hm : 0 < m) (hi : i ≤ m) : node N m J i ≤ 1 :=
  (node_le_last hm hi N J).trans (block_end_le hJ)

/-! ### The number of blocks -/

theorem blocks_pos (hT : 0 < T) (hn : 0 < n) : 0 < blocks T n := by
  have : (0:ℝ) < n := by exact_mod_cast hn
  have : (0:ℝ) < T := by exact_mod_cast hT
  exact Nat.ceil_pos.mpr (by positivity)

/-- The unit 1/(NT) is at most n^(-1/3). -/
theorem blocks_mul_ge (hT : 0 < T) (n : ℕ) : (n:ℝ)^(1/3:ℝ) ≤ (blocks T n:ℝ) * T := by
  have : (0:ℝ) < T := by exact_mod_cast hT
  exact (div_le_iff₀ this).mp (Nat.le_ceil _)

theorem cbrt_tendsto : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- N n^(-1/3) → 1/T. -/
theorem blocks_tendsto (T : ℕ) :
    Tendsto (fun n : ℕ => (blocks T n:ℝ) * (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 (1/T)) := by
  have h : (0:ℝ) ≤ 1/T := by positivity
  refine ((tendsto_nat_ceil_mul_div_atTop h).comp cbrt_tendsto).congr fun n => ?_
  rw [Function.comp, blocks, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv, one_div_mul_eq_div]

theorem blocks_atTop (hT : 0 < T) : Tendsto (blocks T) atTop atTop := by
  have h : (0:ℝ) < T := by exact_mod_cast hT
  exact tendsto_nat_ceil_atTop.comp (cbrt_tendsto.atTop_div_const h)

/-- N T n^(-1/3) → 1. -/
theorem blocks_mul_tendsto (hT : 0 < T) :
    Tendsto (fun n : ℕ => (blocks T n:ℝ) * T * (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 1) := by
  have h : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have := (blocks_tendsto T).mul_const (T:ℝ)
  rw [one_div_mul_cancel h] at this
  exact this.congr fun n => by ring

/-- n/(NT)³ → 1. -/
theorem blocks_cube_tendsto (hT : 0 < T) :
    Tendsto (fun n : ℕ => (n:ℝ) / ((blocks T n:ℝ) * T)^3) atTop (𝓝 1) := by
  have h := ((blocks_mul_tendsto hT).pow 3).inv₀ (by norm_num)
  rw [one_pow, inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : ((n:ℝ)^(-(1/3):ℝ))^3 = (n:ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, ← Real.rpow_neg_one]; norm_num
  rw [mul_pow, e, mul_inv, inv_inv, mul_comm, div_eq_mul_inv]

theorem units_atTop (hT : 0 < T) : Tendsto (fun n : ℕ => (blocks T n:ℝ) * T) atTop atTop :=
  tendsto_atTop_mono (blocks_mul_ge hT) cbrt_tendsto

/-- The expected number of points of a cell grows: n/(NTk) → ∞. -/
theorem cell_count_atTop (hT : 0 < T) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (n:ℝ) / ((blocks T n:ℝ) * T * k)) atTop atTop := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h := ((tendsto_pow_atTop two_ne_zero).comp (units_atTop hT)).atTop_div_const hk'
  refine (Tendsto.pos_mul_atTop one_pos (blocks_cube_tendsto hT) h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h1 : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT hn
  have h2 : (0:ℝ) < T := by exact_mod_cast hT
  simp only [Function.comp]
  field_simp

/-! ### The optimum on one block -/

/-- Only the costs of steps up to m matter for measurability. -/
theorem measurable_opt_of {α : Type*} [MeasurableSpace α] {c : α → ℕ → ℕ → ℝ} {m : ℕ}
    (h : ∀ i j, i < j → j ≤ m → Measurable fun x => c x i j) :
    Measurable fun x => opt (c x) m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp only [opt_zero]; exact measurable_const
    · simp only [opt]
      refine measurable_of_Iio fun v => ?_
      have e : (fun x => Finset.univ.inf' ⟨(0 : Fin (m+1)), Finset.mem_univ _⟩
          fun i : Fin (m+1) => opt (c x) i + c x i (m+1)) ⁻¹' Iio v =
          ⋃ i : Fin (m+1), {x | opt (c x) i + c x i (m+1) < v} := by
        ext x
        simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq]
        exact (Finset.inf'_lt_iff _).trans (by simp)
      rw [e]
      exact MeasurableSet.iUnion fun i => measurableSet_lt
        ((ih i i.isLt fun a b hab hb => h a b hab (hb.trans i.isLt.le)).add
          (h i (m+1) i.isLt le_rfl)) measurable_const

theorem measurable_massErr_left (f : ℝ → ℝ) (n : ℕ) (l r : ℝ) :
    Measurable fun X : Fin n → ℝ => massErr f X l r :=
  (measurable_sampleMass n l r).sub_const _

theorem binLossOf_nonneg {X : Fin n → ℝ} {l r : ℝ} (h : l ≤ r) : 0 ≤ binLossOf f X l r :=
  intervalIntegral.integral_nonneg_of_forall h fun _ => sq_nonneg _

theorem blockCost_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (N m J : ℕ) {i j : ℕ} (h : i ≤ j) :
    0 ≤ blockCost f X N m J i j :=
  mul_nonneg (Nat.cast_nonneg n) (binLossOf_nonneg (node_mono N m J h))

theorem blockOpt_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (N m J : ℕ) : 0 ≤ blockOpt f X N m J :=
  opt_nonneg (fun _ _ h => blockCost_nonneg f X N m J h.le) m

theorem measurable_blockOpt (hf : Continuous f) (n : ℕ) (hN : 0 < N) (hm : 0 < m) (J : ℕ) :
    Measurable fun X : Fin n → ℝ => blockOpt f X N m J := by
  refine measurable_opt_of fun i j hij _ => ?_
  simp only [blockCost, binLossOf_bias hf _ (node_strict hN hm J hij)]
  exact ((((measurable_massErr_left f n _ _).pow_const 2).div_const _).const_add _).const_mul _

/-- One bin on the block. -/
theorem blockOpt_le (X : Fin n → ℝ) (N J : ℕ) (hm : 0 < m) :
    blockOpt f X N m J ≤ n * binLossOf f X ((J:ℝ)/N) (((J:ℝ)+1)/N) := by
  have h := opt_le (blockCost f X N m J) hm
  rw [opt_zero, zero_add, blockCost, node_first, node_end N J hm] at h
  exact h

theorem integrable_binLossOf (hD : Dens f g) (hn : 0 < n) {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r)
    (hr : r ≤ 1) : Integrable (fun X => binLossOf f X l r) (iidLaw (densLaw f) n) := by
  have := hD.prob
  simp only [binLossOf_bias hD.cont _ hlr]
  exact (integrable_const _).add ((hD.mass_var hn hl hlr.le hr).1.div_const _)

theorem integrable_blockOpt (hD : Dens f g) (hn : 0 < n) (hm : 0 < m) (hJ : J < N) :
    Integrable (fun X => blockOpt f X N m J) (iidLaw (densLaw f) n) := by
  have hN := (Nat.zero_le J).trans_lt hJ
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  refine ((integrable_binLossOf hD hn (l := (J:ℝ)/N) (r := ((J:ℝ)+1)/N) (by positivity)
    (by gcongr; linarith) (block_end_le hJ)).const_mul (n:ℝ)).mono'
    (measurable_blockOpt hD.cont n hN hm J).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (blockOpt_nonneg f X N m J)]
  exact blockOpt_le X N J hm

/-- The mean of the optimum is at most the mean loss of one bin on the block. -/
theorem integral_blockOpt_le (hD : Dens f g) (hn : 0 < n) (hm : 0 < m) (hJ : J < N) :
    ∫ X, blockOpt f X N m J ∂iidLaw (densLaw f) n ≤
      n / (N:ℝ)^2 * (∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, g x ^ 2) +
        N * (prim f (((J:ℝ)+1)/N) - prim f ((J:ℝ)/N)) := by
  have := hD.prob
  have hN := (Nat.zero_le J).trans_lt hJ
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlr : (J:ℝ)/N < ((J:ℝ)+1)/N := by gcongr; linarith
  have hw : ((J:ℝ)+1)/N - (J:ℝ)/N = 1/N := by ring
  obtain ⟨h1, h2⟩ := hD.mass_var hn (l := (J:ℝ)/N) (r := ((J:ℝ)+1)/N) (by positivity) hlr.le
    (block_end_le hJ)
  set I := ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, g x ^ 2
  have h3 : Integrable (fun X => (n / (N:ℝ)^2 * I) + n * N *
      massErr f X ((J:ℝ)/N) (((J:ℝ)+1)/N) ^ 2) (iidLaw (densLaw f) n) :=
    (integrable_const _).add (h1.const_mul _)
  refine (integral_mono (integrable_blockOpt hD hn hm hJ) h3 fun X => ?_).trans ?_
  · refine (blockOpt_le X N J hm).trans ?_
    have h4 := mul_le_mul_of_nonneg_left (hD.loss_le (X := X) hlr) hn'.le
    rw [hw] at h4
    refine h4.trans_eq ?_
    field_simp
    rfl
  · rw [integral_add (integrable_const _) (h1.const_mul _), integral_const, integral_const_mul]
    simp only [probReal_univ, one_smul]
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ n * N)
    have h6 : (n:ℝ) * N * ((prim f (((J:ℝ)+1)/N) - prim f ((J:ℝ)/N)) / n) =
      N * (prim f (((J:ℝ)+1)/N) - prim f ((J:ℝ)/N)) := by field_simp
    linarith

end OracleCount.SharpRisk
