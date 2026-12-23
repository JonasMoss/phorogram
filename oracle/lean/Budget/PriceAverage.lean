module

public import Budget.PriceBlock
public import Budget.PriceScale
import Mathlib.Tactic

/-! # The mean of the block values with a price

The block limit and the average over the blocks, as in `SharpRisk.BlockLimit` and
`SharpRisk.Average`, with a price t per bin. The dominating function is one bin plus t. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

variable {N m n T k J : ℕ} {f g : ℝ → ℝ} {t x : ℝ}

theorem blockP_nonneg (ht : 0 ≤ t) (f : ℝ → ℝ) (X : Fin n → ℝ) (N m J : ℕ) :
    0 ≤ blockP t f X N m J :=
  opt_nonneg (fun _ _ h => add_nonneg (blockCost_nonneg f X N m J h.le) ht) m

theorem measurable_blockP (t : ℝ) (hf : Continuous f) (n : ℕ) (hN : 0 < N) (hm : 0 < m) (J : ℕ) :
    Measurable fun X : Fin n → ℝ => blockP t f X N m J := by
  refine measurable_opt_of fun i j hij _ => ?_
  simp only [blockCost, binLossOf_bias hf _ (node_strict hN hm J hij)]
  exact ((((((measurable_massErr_left f n _ _).pow_const 2).div_const _).const_add _).const_mul
    _).add_const t)

/-- One bin on the block. -/
theorem blockP_le (t : ℝ) (X : Fin n → ℝ) (N J : ℕ) (hm : 0 < m) :
    blockP t f X N m J ≤ blockOpt f X N 1 J + t := by
  have h1 : blockOpt f X N 1 J = blockCost f X N 1 J 0 1 := by
    obtain ⟨i, hi, he⟩ := opt_eq (blockCost f X N 1 J) one_pos
    obtain rfl : i = 0 := by omega
    rw [blockOpt, he, opt_zero, zero_add]
  have h := opt_le_one (fun i j => blockCost f X N m J i j + t) hm
  refine h.trans_eq ?_
  rw [h1]
  simp only [blockCost, node_first, node_end N J hm, node_end N J one_pos]

theorem integrable_blockP (ht : 0 ≤ t) (hD : Dens f g) (hn : 0 < n) (hm : 0 < m) (hJ : J < N) :
    Integrable (fun X => blockP t f X N m J) (iidLaw (densLaw f) n) := by
  have := hD.prob
  refine ((integrable_blockOpt hD hn one_pos hJ).add (integrable_const t)).mono'
    (measurable_blockP t hD.cont n ((Nat.zero_le J).trans_lt hJ) hm J).aestronglyMeasurable
    (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (blockP_nonneg ht f X N m J)]
  exact blockP_le t X N J hm

theorem integral_blockP_le (ht : 0 ≤ t) (hD : Dens f g) (hn : 0 < n) (hm : 0 < m) (hJ : J < N) :
    ∫ X, blockP t f X N m J ∂iidLaw (densLaw f) n ≤ oneBin f g N n J + t := by
  have := hD.prob
  have h1 := integrable_blockOpt hD hn one_pos hJ
  have h2 := integral_mono (integrable_blockP ht hD hn hm hJ) (h1.add (integrable_const t))
    fun X => blockP_le t X N J hm
  have h3 := integral_add h1 (integrable_const t)
  simp only [integral_const, probReal_univ, one_smul] at h3
  exact (h2.trans_eq h3).trans (add_le_add (integral_blockOpt_le hD hn one_pos hJ) le_rfl)

/-- The limit at a point of differentiability. -/
theorem blockP_limit_at (ht : 0 ≤ t) (hD : Dens f g) (hT : 0 < T) (hk : 0 < k)
    (hx : x ∈ Ico (0:ℝ) 1) {a : ℝ}
    (hd : HasDerivAt f a x) :
    Tendsto (fun n : ℕ => ∫ X, blockP t f X (blocks T n) (T*k) ⌊(blocks T n:ℝ) * x⌋₊
      ∂iidLaw (densLaw f) n) atTop (𝓝 (priceRisk t |a| (f x) (1/k) (T*k))) := by
  have := hD.prob
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hm' : (0:ℝ) < (T*k:ℕ) := by exact_mod_cast hm
  have hb := hD.nonneg x
  let J (n : ℕ) : ℕ := ⌊(blocks T n:ℝ) * x⌋₊
  let ξ (n : ℕ) : (Fin n → ℝ) → EuclideanSpace ℝ (Fin (T*k)) := cellVec f (blocks T n) (T*k) (J n)
  have hξ (n : ℕ) : Measurable (ξ n) := cellVec_measurable f n _ _ _
  have hL := limitVec_measurable (f x) (T*k)
  let μ (n : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin (T*k))) :=
    ⟨(iidLaw (densLaw f) n).map (ξ n), inferInstance⟩
  let ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin (T*k))) :=
    ⟨gaussLaw.map (limitVec (f x) (T*k)), inferInstance⟩
  have hμν : Tendsto μ atTop (𝓝 ν) := cellVec_tendsto hD hT hk hx (fun _ => rfl) rfl
  let Ψ (v : EuclideanSpace ℝ (Fin (T*k))) : ℝ :=
    SharpRisk.opt (fun i j => vecCost |a| (1/k) v i j + t) (T*k)
  let G (v : EuclideanSpace ℝ (Fin (T*k))) : ℝ := vecCost |a| (1/k) v 0 (T*k) + t
  have hΨ : Continuous Ψ :=
    opt_continuous (fun i j => (vecCost_continuous _ _ i j).add continuous_const) _
  have hG : Continuous G := (vecCost_continuous _ _ _ _).add continuous_const
  have hΨ0 (v) : 0 ≤ Ψ v := opt_nonneg (fun i j h =>
    add_nonneg (vecCost_nonneg _ (by positivity) v h) ht) _
  have hΨG (v) : Ψ v ≤ G v := opt_le_one _ hm
  let β : ℝ := |a|^2 * (((T*k:ℕ):ℝ) * (1/k))^3 / 12 + t
  let b (n : ℕ) : ℝ := (prim f (((J n:ℝ)+1)/blocks T n) - prim f ((J n:ℝ)/blocks T n)) /
    (((J n:ℝ)+1)/blocks T n - (J n:ℝ)/blocks T n)
  -- the dominating function at the sample
  have hGn (n : ℕ) (hn : 0 < n) : Integrable (fun X => G (ξ n X)) (iidLaw (densLaw f) n) ∧
      ∫ X, G (ξ n X) ∂iidLaw (densLaw f) n ≤ β + b n := by
    have hN := blocks_pos hT hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
    have hJ : J n < blocks T n := floor_lt hx hN
    have hlr : (J n:ℝ)/blocks T n < ((J n:ℝ)+1)/blocks T n := by gcongr; linarith
    obtain ⟨h1, h2⟩ := hD.mass_var hn (l := (J n:ℝ)/blocks T n) (r := ((J n:ℝ)+1)/blocks T n)
      (by positivity) hlr.le (block_end_le hJ)
    have e (X : Fin n → ℝ) : G (ξ n X) = β + n / (((J n:ℝ)+1)/blocks T n - (J n:ℝ)/blocks T n) *
        massErr f X ((J n:ℝ)/blocks T n) (((J n:ℝ)+1)/blocks T n) ^ 2 := by
      simp only [G, vecCost, ξ]
      rw [cellVec_sq f X hn hN hm (J n) hm le_rfl, node_first, node_end _ _ hm]
      simp only [β, Nat.cast_zero, sub_zero]
      ring
    simp only [e]
    refine ⟨(integrable_const _).add (h1.const_mul _), ?_⟩
    rw [integral_add (integrable_const _) (h1.const_mul _), integral_const, integral_const_mul]
    simp only [probReal_univ, one_smul]
    have hw := sub_pos.mpr hlr
    have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg hn'.le hw.le)
    refine add_le_add le_rfl (h3.trans_eq ?_)
    simp only [b]; field_simp
  have hbl : Tendsto b atTop (𝓝 (f x)) := by
    refine mean_tendsto hD.cont ?_
      (block_point_tendsto hT hx.1 (Eventually.of_forall fun n => ?_))
      (block_point_tendsto hT hx.1 (Eventually.of_forall fun n => ?_))
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hN' : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT hn
      gcongr; linarith
    · exact ⟨le_rfl, by gcongr; linarith⟩
    · exact ⟨by gcongr; linarith, le_rfl⟩
  -- the dominating function at the limit
  have hGg (γ : ℕ → ℝ) : G (limitVec (f x) (T*k) γ) = costP t |a| (f x) (1/k) γ 0 (T*k) :=
    congrArg (· + t) (vecCost_limit _ _ hb γ le_rfl)
  have hGν : Integrable G (ν : Measure _) := by
    change Integrable G (gaussLaw.map _)
    rw [integrable_map_measure hG.aestronglyMeasurable hL.aemeasurable]
    exact ((modelCost_integrable _ _ _ _ _).add (integrable_const t)).congr
      (ae_of_all _ fun γ => (hGg γ).symm)
  have hGi : ∫ v, G v ∂(ν : Measure _) = β + f x := by
    change ∫ v, G v ∂(gaussLaw.map _) = _
    rw [integral_map hL.aemeasurable hG.aestronglyMeasurable]
    simp only [hGg, costP]
    rw [integral_add (modelCost_integrable _ _ _ _ _) (integrable_const t)]
    simp only [modelCost]
    rw [integral_add (integrable_const _)
      (((gaussLaw_sum_sq_integrable _).const_mul _).div_const _),
      integral_div _ fun g : ℕ → ℝ => f x * (∑ l ∈ Finset.Ico 0 (T*k), g l)^2,
      integral_const_mul (f x), gaussLaw_sum_sq]
    simp only [integral_const, probReal_univ, one_smul, Nat.card_Ico, tsub_zero, Nat.cast_zero, β]
    rw [mul_div_cancel_right₀ _ hm'.ne']
    ring
  -- convergence of the comparison functional
  have hmain : Tendsto (fun n : ℕ => ∫ X, Ψ (ξ (n+1) X) ∂iidLaw (densLaw f) (n+1)) atTop
      (𝓝 (priceRisk t |a| (f x) (1/k) (T*k))) := by
    have h1 := weak_dominated (hμν.comp (tendsto_add_atTop_nat 1)) hΨ hG hΨ0 hΨG
      (fun n => (integrable_map_measure hG.aestronglyMeasurable (hξ (n+1)).aemeasurable).mpr
        (hGn (n+1) n.succ_pos).1) hGν (b := fun n => β + b (n+1))
      (fun n => (integral_map (hξ (n+1)).aemeasurable hG.aestronglyMeasurable).trans_le
        (hGn (n+1) n.succ_pos).2)
      (by rw [hGi]; exact (hbl.comp (tendsto_add_atTop_nat 1)).const_add β)
    have h2 : ∫ v, Ψ v ∂(ν : Measure _) = priceRisk t |a| (f x) (1/k) (T*k) := by
      change ∫ v, Ψ v ∂(gaussLaw.map _) = _
      rw [integral_map hL.aemeasurable hΨ.aestronglyMeasurable, priceRisk_def]
      exact integral_congr_ae (ae_of_all _ fun γ =>
        opt_congr fun i j _ hj =>
          congrArg (· + t) (vecCost_limit _ _ hb γ hj))
    rw [h2] at h1
    exact h1.congr fun n => integral_map (hξ (n+1)).aemeasurable hΨ.aestronglyMeasurable
  -- the bias error is uniform in the sample
  let S := (Finset.range (T*k+1) ×ˢ Finset.range (T*k+1)).filter fun p => p.1 < p.2
  let d (n : ℕ) : ℝ := ∑ p ∈ S, |(n:ℝ) * bias f (node (blocks T n) (T*k) (J n) p.1)
    (node (blocks T n) (T*k) (J n) p.2) - |a|^2 * (((p.2:ℝ) - p.1) * (1/k))^3 / 12|
  have hd0 : Tendsto d atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := S)]
    refine tendsto_finsetSum _ fun p hp => ?_
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have h1 := bias_limit hD.cont hT hk hx.1 hd hp.2 (Nat.lt_succ_iff.mp hp.1.2)
    rw [← sq_abs a] at h1
    have h2 := (h1.sub_const (|a|^2 * (((p.2:ℝ) - p.1) * (1/k))^3 / 12)).abs
    rwa [sub_self, abs_zero] at h2
  have hdiff (n : ℕ) (hn : 0 < n) :
      ‖∫ X, blockP t f X (blocks T n) (T*k) (J n) ∂iidLaw (densLaw f) n -
        ∫ X, Ψ (ξ n X) ∂iidLaw (densLaw f) n‖ ≤ d n := by
    have hN := blocks_pos hT hn
    have h1 : Integrable (fun X => Ψ (ξ n X)) (iidLaw (densLaw f) n) :=
      (hGn n hn).1.mono' (hΨ.measurable.comp (hξ n)).aestronglyMeasurable (ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (hΨ0 _)]; exact hΨG _)
    rw [← integral_sub (integrable_blockP ht hD hn hm (floor_lt hx hN)) h1]
    refine (norm_integral_le_of_norm_le_const (C := d n) (ae_of_all _ fun X => ?_)).trans_eq
      (by simp)
    refine (opt_lip_lt _ _ _).trans_eq (Finset.sum_congr rfl fun p hp => ?_)
    have hp := Finset.mem_filter.mp hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    rw [add_sub_add_right_eq_sub, blockCost_eq hD.cont X hn hN hm (J n) |a| (1/k) hp.2
      (Nat.lt_succ_iff.mp hp.1.2)]
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have h3 := (squeeze_zero_norm (fun n => hdiff (n+1) n.succ_pos)
    (hd0.comp (tendsto_add_atTop_nat 1))).add hmain
  rw [zero_add] at h3
  exact h3.congr fun n => sub_add_cancel _ _

/-- At almost every point the value of the block containing it converges. -/
theorem blockP_limit (ht : 0 ≤ t) (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) :
    ∀ᵐ x ∂unitVol, Tendsto (fun n : ℕ => ∫ X, blockP t f X (blocks T n) (T*k)
      ⌊(blocks T n:ℝ) * x⌋₊ ∂iidLaw (densLaw f) n) atTop
        (𝓝 (priceRisk t |g x| (f x) (1/k) (T*k))) := by
  filter_upwards [ae_hasDeriv hD] with x hx
  exact blockP_limit_at ht hD hT hk hx.1 hx.2.1

theorem unit_const (c : ℝ) : ∫ _, c ∂unitVol = c := by simp [unitVol]

/-- The average block risk converges. -/
theorem averageP_limit (ht : 0 ≤ t) (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (∑ J ∈ Finset.range (blocks T n), ∫ X, blockP t f X (blocks T n) (T*k) J
      ∂iidLaw (densLaw f) n) / blocks T n) atTop
        (𝓝 (∫ x in (0:ℝ)..1, priceRisk t |g x| (f x) (1/k) (T*k))) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  let V (n J : ℕ) : ℝ := ∫ X, blockP t f X (blocks T n) (T*k) J ∂iidLaw (densLaw f) n
  have hN (n : ℕ) : 0 < blocks T (n+1) := blocks_pos hT n.succ_pos
  have hf : Integrable f unitVol :=
    ((hD.cont.intervalIntegrable 0 1).1 : IntegrableOn f (Ioc 0 1) volume)
  have hg : Integrable (fun x => g x ^ 2) unitVol :=
    ((hD.sq 0 1).1 : IntegrableOn (fun x => g x ^ 2) (Ioc 0 1) volume)
  have hG : ∫ x, ((T:ℝ)^3 * g x ^ 2 + f x + t) ∂unitVol =
      (T:ℝ)^3 * (∫ x in (0:ℝ)..1, g x ^ 2) + 1 + t := by
    have h1 := hD.mass
    rw [intervalIntegral.integral_of_le zero_le_one] at h1
    rw [integral_add (f := fun x => (T:ℝ)^3 * g x ^ 2 + f x) ((hg.const_mul _).add hf)
      (integrable_const t), unit_const,
      integral_add (hg.const_mul _) hf, integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one]
    exact congrArg (· + t) (congrArg _ h1)
  have h := pratt (μ := unitVol) (φ := fun n x => V (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊)
    (G := fun n x => oneBin f g (blocks T (n+1)) (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊ + t)
    (φ' := fun x => priceRisk t |g x| (f x) (1/k) (T*k))
    (G' := fun x => (T:ℝ)^3 * g x ^ 2 + f x + t)
    (fun n => (step_measurable _ _).aestronglyMeasurable)
    (fun n => (step_integrable _ _).add (integrable_const t))
    (((hg.const_mul _).add hf).add (integrable_const t))
    (fun n => ae_of_all _ fun x => integral_nonneg fun X => blockP_nonneg ht _ _ _ _ _)
    (fun n => (ae_hasDeriv hD).mono fun x hx =>
      integral_blockP_le ht hD n.succ_pos hm (floor_lt hx.1 (hN n)))
    ((blockP_limit ht hD hT hk).mono fun x hx => hx.comp (tendsto_add_atTop_nat 1))
    ((ae_hasDeriv hD).mono fun x hx =>
      ((oneBin_tendsto hD hT hx.1 hx.2.2).add_const t).comp
        (tendsto_add_atTop_nat 1)) (by
      rw [hG]
      simp only [fun n => integral_add (step_integrable (oneBin f g (blocks T (n+1)) (n+1))
        (blocks T (n+1))) (integrable_const t), unit_const,
        fun n => oneBin_integral hD (hN n) (n+1)]
      exact ((((scale_cube_tendsto hT).mul_const _).add_const 1).add_const t).comp
        (tendsto_add_atTop_nat 1))
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (tendsto_add_atTop_iff_nat 1).mp (h.congr fun n => ?_)
  exact step_integral (V (n+1)) (hN n)

end OracleCount.Budget
