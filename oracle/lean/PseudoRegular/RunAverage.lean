module

public import PseudoRegular.RunStability
import Mathlib.Tactic

/-! Block convergence with a price per maximal run. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

variable {N m n T k J : ℕ} {f g : ℝ → ℝ} {t x : ℝ}

set_option maxHeartbeats 310000 in
theorem blockU_limit_at (ht : 0 ≤ t) (hD : Dens f g) (hT : 0 < T) (hk : 0 < k)
    (hx : x ∈ Ico (0:ℝ) 1) {a : ℝ}
    (hd : HasDerivAt f a x) :
    Tendsto (fun n : ℕ => ∫ X, blockU t f X (blocks T n) (T*k) ⌊(blocks T n:ℝ) * x⌋₊
      ∂iidLaw (densLaw f) n) atTop (𝓝 (runRisk t |a| (f x) (1/k) (T*k))) := by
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
    SharpRisk.opt (fun i j => runEdge (vecCost |a| (1/k) v) i j + t) (T*k)
  let G (v : EuclideanSpace ℝ (Fin (T*k))) : ℝ := vecCost |a| (1/k) v 0 (T*k) + t
  have hΨ : Continuous Ψ :=
    by
      refine opt_continuous (fun i j => Continuous.add ?_ continuous_const) _
      by_cases h : i < j
      · refine runEdge_lift (c := vecCost |a| (1/k)) h Continuous (fun _ _ => Continuous.min) ?_
        intro w q _ _ _
        unfold stretch
        exact continuous_finsetSum _ fun _ _ => vecCost_continuous _ _ _ _
      simp only [runEdge,dite_eq_right h]
      exact continuous_const
  have hG : Continuous G := (vecCost_continuous _ _ _ _).add continuous_const
  have hΨ0 (v) : 0 ≤ Ψ v := opt_nonneg (fun i j h =>
    add_nonneg (edge_nonneg (fun _ _ h' => vecCost_nonneg _ (by positivity) v h') h) ht) _
  have hΨG (v) : Ψ v ≤ G v := (opt_le_one _ hm).trans (add_le_add (runEdge_single _ hm) le_rfl)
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
  have hGg (γ : ℕ → ℝ) : G (limitVec (f x) (T*k) γ) = Budget.costP t |a| (f x) (1/k) γ 0 (T*k) :=
    congrArg (· + t) (vecCost_limit _ _ hb γ le_rfl)
  have hGν : Integrable G (ν : Measure _) := by
    change Integrable G (gaussLaw.map _)
    rw [integrable_map_measure hG.aestronglyMeasurable hL.aemeasurable]
    exact ((modelCost_integrable _ _ _ _ _).add (integrable_const t)).congr
      (ae_of_all _ fun γ => (hGg γ).symm)
  have hGi : ∫ v, G v ∂(ν : Measure _) = β + f x := by
    change ∫ v, G v ∂(gaussLaw.map _) = _
    rw [integral_map hL.aemeasurable hG.aestronglyMeasurable]
    simp only [hGg, Budget.costP]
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
      (𝓝 (runRisk t |a| (f x) (1/k) (T*k))) := by
    have h1 := weak_dominated (hμν.comp (tendsto_add_atTop_nat 1)) hΨ hG hΨ0 hΨG
      (fun n => (integrable_map_measure hG.aestronglyMeasurable (hξ (n+1)).aemeasurable).mpr
        (hGn (n+1) n.succ_pos).1) hGν (b := fun n => β + b (n+1))
      (fun n => (integral_map (hξ (n+1)).aemeasurable hG.aestronglyMeasurable).trans_le
        (hGn (n+1) n.succ_pos).2)
      (by rw [hGi]; exact (hbl.comp (tendsto_add_atTop_nat 1)).const_add β)
    have h2 : ∫ v, Ψ v ∂(ν : Measure _) = runRisk t |a| (f x) (1/k) (T*k) := by
      change ∫ v, Ψ v ∂(gaussLaw.map _) = _
      rw [integral_map hL.aemeasurable hΨ.aestronglyMeasurable, runRisk_def]
      refine integral_congr_ae (ae_of_all _ fun γ => ?_)
      have h := runOpt_lip (c := vecCost |a| (1/k) (limitVec (f x) (T*k) γ))
        (d := modelCost |a| (f x) (1/k) γ) (m := T*k) ht (le_refl (0:ℝ))
        (fun i j _ hj => by rw [vecCost_limit _ _ hb γ hj,sub_self,abs_zero])
      rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at h
      exact h
    rw [h2] at h1
    exact h1.congr fun n => integral_map (hξ (n+1)).aemeasurable hΨ.aestronglyMeasurable
  -- the bias error is uniform in the sample
  let S := (Finset.range (T*k+1) ×ˢ Finset.range (T*k+1)).filter fun p => p.1 < p.2
  let E (n : ℕ) (p : ℕ × ℕ) : ℝ := |(n:ℝ) * bias f (node (blocks T n) (T*k) (J n) p.1)
    (node (blocks T n) (T*k) (J n) p.2) - |a|^2 * (((p.2:ℝ) - p.1) * (1/k))^3 / 12|
  let d (n : ℕ) := ∑ p ∈ S, E n p
  have hd0 : Tendsto d atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := S)]
    refine tendsto_finsetSum _ fun p hp => ?_
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have h1 := bias_limit hD.cont hT hk hx.1 hd hp.2 (Nat.lt_succ_iff.mp hp.1.2)
    rw [← sq_abs a] at h1
    have h2 := (h1.sub_const (|a|^2 * (((p.2:ℝ) - p.1) * (1/k))^3 / 12)).abs
    rwa [sub_self, abs_zero] at h2
  have hdiff (n : ℕ) (hn : 0 < n) :
      ‖∫ X, blockU t f X (blocks T n) (T*k) (J n) ∂iidLaw (densLaw f) n -
        ∫ X, Ψ (ξ n X) ∂iidLaw (densLaw f) n‖ ≤ ((T*k:ℕ):ℝ) * d n := by
    have hN := blocks_pos hT hn
    have h1 : Integrable (fun X => Ψ (ξ n X)) (iidLaw (densLaw f) n) :=
      (hGn n hn).1.mono' (hΨ.measurable.comp (hξ n)).aestronglyMeasurable (ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (hΨ0 _)]; exact hΨG _)
    rw [← integral_sub (integrable_blockU ht hD hn hm (floor_lt hx hN)) h1]
    refine (norm_integral_le_of_norm_le_const (C := ((T*k:ℕ):ℝ)*d n) (ae_of_all _ fun X => ?_)).trans_eq
      (by simp)
    rw [Real.norm_eq_abs]
    refine runOpt_lip (c := blockCost f X (blocks T n) (T*k) (J n))
      (d := vecCost |a| (1/k) (ξ n X)) ht (e := d n) (Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
    intro i j hij hj
    unfold ξ
    rw [blockCost_eq hD.cont X hn hN hm (J n) |a| (1/k) hij hj]
    have hp : (i,j) ∈ S := by simp [S]; omega
    change E n (i,j) ≤ d n
    have he : ∀ p ∈ S, 0 ≤ E n p := fun _ _ => abs_nonneg _
    exact Finset.single_le_sum he hp
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have h3 := (squeeze_zero_norm (fun n => hdiff (n+1) n.succ_pos)
    (by simpa using (hd0.comp (tendsto_add_atTop_nat 1)).const_mul ((T*k:ℕ):ℝ))).add hmain
  rw [zero_add] at h3
  exact h3.congr fun n => sub_add_cancel _ _

/-- At almost every point the value of the block containing it converges. -/
theorem blockU_limit (ht : 0 ≤ t) (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) :
    ∀ᵐ x ∂unitVol, Tendsto (fun n : ℕ => ∫ X, blockU t f X (blocks T n) (T*k)
      ⌊(blocks T n:ℝ) * x⌋₊ ∂iidLaw (densLaw f) n) atTop
        (𝓝 (runRisk t |g x| (f x) (1/k) (T*k))) := by
  filter_upwards [ae_hasDeriv hD] with x hx
  exact blockU_limit_at ht hD hT hk hx.1 hx.2.1

theorem unit_const (c : ℝ) : ∫ _, c ∂unitVol = c := by simp [unitVol]

/-- The average block risk converges. -/
theorem averageU_limit (ht : 0 ≤ t) (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (∑ J ∈ Finset.range (blocks T n), ∫ X, blockU t f X (blocks T n) (T*k) J
      ∂iidLaw (densLaw f) n) / blocks T n) atTop
        (𝓝 (∫ x in (0:ℝ)..1, runRisk t |g x| (f x) (1/k) (T*k))) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  let V (n J : ℕ) : ℝ := ∫ X, blockU t f X (blocks T n) (T*k) J ∂iidLaw (densLaw f) n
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
    (φ' := fun x => runRisk t |g x| (f x) (1/k) (T*k))
    (G' := fun x => (T:ℝ)^3 * g x ^ 2 + f x + t)
    (fun n => (step_measurable _ _).aestronglyMeasurable)
    (fun n => (step_integrable _ _).add (integrable_const t))
    (((hg.const_mul _).add hf).add (integrable_const t))
    (fun n => ae_of_all _ fun x => integral_nonneg fun X => blockU_nonneg ht _ _ _ _ _)
    (fun n => (ae_hasDeriv hD).mono fun x hx =>
      integral_blockU_le ht hD n.succ_pos hm (floor_lt hx.1 (hN n)))
    ((blockU_limit ht hD hT hk).mono fun x hx => hx.comp (tendsto_add_atTop_nat 1))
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

end OracleCount.PseudoRegular
