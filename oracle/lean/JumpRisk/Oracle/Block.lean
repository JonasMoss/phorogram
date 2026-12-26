module

public import JumpRisk.Oracle.Counts
public import JumpRisk.Oracle.Tangent

/-! # The limit of the risk of one block

`block_limit`: at a point of differentiability the mean optimum of the block converges to the risk
of the Gaussian model, for every bounded density. The proof is that of `SharpRisk.block_limit_at`,
which used continuity of f elsewhere only for integrability. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot hiding bias
open SharpRisk

variable {f : ℝ → ℝ} {M x : ℝ} {n N T k m J : ℕ}

namespace BDens
variable (h : BDens f M)
include h

theorem cost_eq (X : Fin n → ℝ) (hN : 0 < N) (hm : 0 < m) (J : ℕ) {i j : ℕ} (hij : i < j) :
    blockCost f X N m J i j = n * (bias f (node N m J i) (node N m J j) +
      massErr f X (node N m J i) (node N m J j) ^ 2 / (node N m J j - node N m J i)) := by
  rw [blockCost, h.binLoss X (node_strict hN hm J hij)]

theorem opt_measurable (n : ℕ) (hN : 0 < N) (hm : 0 < m) (J : ℕ) :
    Measurable fun X : Fin n → ℝ => blockOpt f X N m J := by
  refine measurable_opt_of fun i j hij _ => ?_
  simp only [h.cost_eq _ hN hm J hij]
  exact ((((measurable_massErr_left f n _ _).pow_const 2).div_const _).const_add _).const_mul _

theorem opt_integrable (hn : 0 < n) (hm : 0 < m) (hJ : J < N) :
    Integrable (fun X => blockOpt f X N m J) (iidLaw (densLaw f) n) := by
  have := h.prob
  have hN := (Nat.zero_le J).trans_lt hJ
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hlr : (J:ℝ)/N < ((J:ℝ)+1)/N := by gcongr; linarith
  have h1 : Integrable (fun X => binLossOf f X ((J:ℝ)/N) (((J:ℝ)+1)/N)) (iidLaw (densLaw f) n) := by
    simp only [h.binLoss _ hlr]
    exact (integrable_const _).add ((h.mass_var hn (by positivity) hlr.le
      (block_end_le hJ)).1.div_const _)
  refine (h1.const_mul (n:ℝ)).mono' (h.opt_measurable n hN hm J).aestronglyMeasurable
    (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (blockOpt_nonneg f X N m J)]
  exact blockOpt_le X N J hm

/-- **The limit at a point of differentiability.** -/
theorem block_limit (hT : 0 < T) (hk : 0 < k) (hx : x ∈ Ico (0:ℝ) 1) {a : ℝ}
    (hd : HasDerivAt f a x) :
    Tendsto (fun n : ℕ => ∫ X, blockOpt f X (blocks T n) (T*k) ⌊(blocks T n:ℝ) * x⌋₊
      ∂iidLaw (densLaw f) n) atTop (𝓝 (modelRisk |a| (f x) (1/k) (T*k))) := by
  have := h.prob
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hm' : (0:ℝ) < (T*k:ℕ) := by exact_mod_cast hm
  have hb := h.nonneg x
  let J (n : ℕ) : ℕ := ⌊(blocks T n:ℝ) * x⌋₊
  let ξ (n : ℕ) : (Fin n → ℝ) → EuclideanSpace ℝ (Fin (T*k)) := cellVec f (blocks T n) (T*k) (J n)
  have hξ (n : ℕ) : Measurable (ξ n) := cellVec_measurable f n _ _ _
  have hL := limitVec_measurable (f x) (T*k)
  let μ (n : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin (T*k))) :=
    ⟨(iidLaw (densLaw f) n).map (ξ n), inferInstance⟩
  let ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin (T*k))) :=
    ⟨gaussLaw.map (limitVec (f x) (T*k)), inferInstance⟩
  have hμν : Tendsto μ atTop (𝓝 ν) := h.counts_tendsto hd.continuousAt hT hk hx (fun _ => rfl) rfl
  let Ψ (v : EuclideanSpace ℝ (Fin (T*k))) : ℝ := opt (vecCost |a| (1/k) v) (T*k)
  let G (v : EuclideanSpace ℝ (Fin (T*k))) : ℝ := vecCost |a| (1/k) v 0 (T*k)
  have hΨ : Continuous Ψ := opt_continuous (fun i j => vecCost_continuous _ _ i j) _
  have hG : Continuous G := vecCost_continuous _ _ _ _
  have hΨ0 (v) : 0 ≤ Ψ v := opt_nonneg (fun i j h => vecCost_nonneg _ (by positivity) v h) _
  have hΨG (v) : Ψ v ≤ G v := opt_le_one _ hm
  let β : ℝ := |a|^2 * (((T*k:ℕ):ℝ) * (1/k))^3 / 12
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
    obtain ⟨h1, h2⟩ := h.mass_var hn (l := (J n:ℝ)/blocks T n) (r := ((J n:ℝ)+1)/blocks T n)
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
    refine h.mean_tendsto hd.continuousAt ?_
      (block_point_tendsto hT hx.1 (Eventually.of_forall fun n => ?_))
      (block_point_tendsto hT hx.1 (Eventually.of_forall fun n => ?_))
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hN' : (0:ℝ) < blocks T n := by exact_mod_cast blocks_pos hT hn
      gcongr; linarith
    · exact ⟨le_rfl, by gcongr; linarith⟩
    · exact ⟨by gcongr; linarith, le_rfl⟩
  -- the dominating function at the limit
  have hGg (γ : ℕ → ℝ) : G (limitVec (f x) (T*k) γ) = modelCost |a| (f x) (1/k) γ 0 (T*k) :=
    vecCost_limit _ _ hb γ le_rfl
  have hGν : Integrable G (ν : Measure _) := by
    change Integrable G (gaussLaw.map _)
    rw [integrable_map_measure hG.aestronglyMeasurable hL.aemeasurable]
    exact (modelCost_integrable _ _ _ _ _).congr (ae_of_all _ fun γ => (hGg γ).symm)
  have hGi : ∫ v, G v ∂(ν : Measure _) = β + f x := by
    change ∫ v, G v ∂(gaussLaw.map _) = _
    rw [integral_map hL.aemeasurable hG.aestronglyMeasurable]
    simp only [hGg, modelCost]
    rw [integral_add (integrable_const _)
      (((gaussLaw_sum_sq_integrable _).const_mul _).div_const _),
      integral_div _ fun g : ℕ → ℝ => f x * (∑ l ∈ Finset.Ico 0 (T*k), g l)^2,
      integral_const_mul (f x), gaussLaw_sum_sq]
    simp only [integral_const, probReal_univ, one_smul, Nat.card_Ico, tsub_zero, Nat.cast_zero, β]
    rw [mul_div_cancel_right₀ _ hm'.ne']
  -- convergence of the comparison functional
  have hmain : Tendsto (fun n : ℕ => ∫ X, Ψ (ξ (n+1) X) ∂iidLaw (densLaw f) (n+1)) atTop
      (𝓝 (modelRisk |a| (f x) (1/k) (T*k))) := by
    have h1 := weak_dominated (hμν.comp (tendsto_add_atTop_nat 1)) hΨ hG hΨ0 hΨG
      (fun n => (integrable_map_measure hG.aestronglyMeasurable (hξ (n+1)).aemeasurable).mpr
        (hGn (n+1) n.succ_pos).1) hGν (b := fun n => β + b (n+1))
      (fun n => (integral_map (hξ (n+1)).aemeasurable hG.aestronglyMeasurable).trans_le
        (hGn (n+1) n.succ_pos).2)
      (by rw [hGi]; exact (hbl.comp (tendsto_add_atTop_nat 1)).const_add β)
    have h2 : ∫ v, Ψ v ∂(ν : Measure _) = modelRisk |a| (f x) (1/k) (T*k) := by
      change ∫ v, Ψ v ∂(gaussLaw.map _) = _
      rw [integral_map hL.aemeasurable hΨ.aestronglyMeasurable, modelRisk]
      exact integral_congr_ae (ae_of_all _ fun γ =>
        opt_congr fun i j _ hj => vecCost_limit _ _ hb γ hj)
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
    have h1 := h.bias_limit hT hk hx.1 hd hp.2 (Nat.lt_succ_iff.mp hp.1.2)
    rw [← sq_abs a] at h1
    have h2 := (h1.sub_const (|a|^2 * (((p.2:ℝ) - p.1) * (1/k))^3 / 12)).abs
    rwa [sub_self, abs_zero] at h2
  have hdiff (n : ℕ) (hn : 0 < n) :
      ‖∫ X, blockOpt f X (blocks T n) (T*k) (J n) ∂iidLaw (densLaw f) n -
        ∫ X, Ψ (ξ n X) ∂iidLaw (densLaw f) n‖ ≤ d n := by
    have hN := blocks_pos hT hn
    have h1 : Integrable (fun X => Ψ (ξ n X)) (iidLaw (densLaw f) n) :=
      (hGn n hn).1.mono' (hΨ.measurable.comp (hξ n)).aestronglyMeasurable (ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (hΨ0 _)]; exact hΨG _)
    rw [← integral_sub (h.opt_integrable hn hm (floor_lt hx hN)) h1]
    refine (norm_integral_le_of_norm_le_const (C := d n) (ae_of_all _ fun X => ?_)).trans_eq
      (by simp)
    refine (opt_lip_lt _ _ _).trans_eq (Finset.sum_congr rfl fun p hp => ?_)
    have hp := Finset.mem_filter.mp hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    rw [h.cost_eq X hN hm (J n) hp.2, vecCost,
      cellVec_sq f X hn hN hm (J n) hp.2 (Nat.lt_succ_iff.mp hp.1.2)]
    congr 1; ring
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have h3 := (squeeze_zero_norm (fun n => hdiff (n+1) n.succ_pos)
    (hd0.comp (tendsto_add_atTop_nat 1))).add hmain
  rw [zero_add] at h3
  exact h3.congr fun n => sub_add_cancel _ _

end BDens
end OracleCount.JumpRisk
