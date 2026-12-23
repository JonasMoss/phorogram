module

public import SharpRisk.Average
public import MenuLower.Cells

/-! # The limit of the block values

`bar_limit_at`: for a fixed set of allowed cells the mean block value tends to its Gaussian model.
There are finitely many sets of cells, so the least value over all sets, with a price μ for every
allowed cell, converges as well, and so does its average over the blocks. The proofs follow
SharpRisk/BlockLimit and SharpRisk/Average. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.MenuLower
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n N m T k J : ℕ} {x μ : ℝ}

/-- The limit in one block for a fixed set of allowed cells, at a point of differentiability. -/
theorem bar_limit_at (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (hx : x ∈ Ico (0:ℝ) 1) {a : ℝ}
    (hd : HasDerivAt f a x) {A : Finset ℕ} (hA : T*k ∈ A) :
    Tendsto (fun n : ℕ => ∫ X, barBlock f X (blocks T n) (T*k)
      ⌊(blocks T n:ℝ) * x⌋₊ A ∂iidLaw (densLaw f) n) atTop
        (𝓝 (barRisk A |a| (f x) (1/k) (T*k))) := by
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
  let Ψ (v : EuclideanSpace ℝ (Fin (T*k))) : ℝ := opt (barCost A (T*k) (vecCost |a| (1/k) v)) (T*k)
  let G (v : EuclideanSpace ℝ (Fin (T*k))) : ℝ := vecCost |a| (1/k) v 0 (T*k)
  have hΨ : Continuous Ψ := bar_continuous (fun i j => vecCost_continuous _ _ i j) A _
  have hG : Continuous G := vecCost_continuous _ _ _ _
  have hΨ0 (v) : 0 ≤ Ψ v := bar_nonneg hm (fun i j h => vecCost_nonneg _ (by positivity) v h) _
  have hΨG (v) : Ψ v ≤ G v := bar_le_one hm hA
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
      (𝓝 (barRisk A |a| (f x) (1/k) (T*k))) := by
    have h1 := weak_dominated (hμν.comp (tendsto_add_atTop_nat 1)) hΨ hG hΨ0 hΨG
      (fun n => (integrable_map_measure hG.aestronglyMeasurable (hξ (n+1)).aemeasurable).mpr
        (hGn (n+1) n.succ_pos).1) hGν (b := fun n => β + b (n+1))
      (fun n => (integral_map (hξ (n+1)).aemeasurable hG.aestronglyMeasurable).trans_le
        (hGn (n+1) n.succ_pos).2)
      (by rw [hGi]; exact (hbl.comp (tendsto_add_atTop_nat 1)).const_add β)
    have h2 : ∫ v, Ψ v ∂(ν : Measure _) = barRisk A |a| (f x) (1/k) (T*k) := by
      change ∫ v, Ψ v ∂(gaussLaw.map _) = _
      rw [integral_map hL.aemeasurable hΨ.aestronglyMeasurable, barRisk]
      exact integral_congr_ae (ae_of_all _ fun γ =>
        bar_congr fun i j _ hj => vecCost_limit _ _ hb γ hj)
    rw [h2] at h1
    exact h1.congr fun n => integral_map (hξ (n+1)).aemeasurable hΨ.aestronglyMeasurable
  -- the bias error is uniform in the sample
  let S := (Finset.range (T*k+1) ×ˢ Finset.range (T*k+1)).filter fun p => p.1 < p.2
  let u (n i j : ℕ) : ℝ := |(n:ℝ) * bias f (node (blocks T n) (T*k) (J n) i)
    (node (blocks T n) (T*k) (J n) j) - |a|^2 * (((j:ℝ) - i) * (1/k))^3 / 12|
  have hu {i j : ℕ} (hij : i < j) (hj : j ≤ T*k) : Tendsto (fun n => u n i j) atTop (𝓝 0) := by
    have h1 := bias_limit hD.cont hT hk hx.1 hd hij hj
    rw [← sq_abs a] at h1
    have h2 := (h1.sub_const (|a|^2 * (((j:ℝ) - i) * (1/k))^3 / 12)).abs
    rwa [sub_self, abs_zero] at h2
  let d (n : ℕ) : ℝ := ∑ p ∈ S, (u n p.1 p.2 + u n 0 (T*k))
  have hd0 : Tendsto d atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := S)]
    refine tendsto_finsetSum _ fun p hp => ?_
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simpa using (hu hp.2 (Nat.lt_succ_iff.mp hp.1.2)).add (hu hm le_rfl)
  have hdiff (n : ℕ) (hn : 0 < n) :
      ‖∫ X, barBlock f X (blocks T n) (T*k) (J n) A ∂iidLaw (densLaw f) n -
        ∫ X, Ψ (ξ n X) ∂iidLaw (densLaw f) n‖ ≤ d n := by
    have hN := blocks_pos hT hn
    have h1 : Integrable (fun X => Ψ (ξ n X)) (iidLaw (densLaw f) n) :=
      (hGn n hn).1.mono' (hΨ.measurable.comp (hξ n)).aestronglyMeasurable (ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (hΨ0 _)]; exact hΨG _)
    rw [← integral_sub (barBlock_int hD hn hm (floor_lt hx hN) hA) h1]
    refine (norm_integral_le_of_norm_le_const (C := d n) (ae_of_all _ fun X => ?_)).trans_eq
      (by simp)
    refine (bar_lip _ _ A _).trans_eq (Finset.sum_congr rfl fun p hp => ?_)
    have hp := Finset.mem_filter.mp hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    rw [blockCost_eq hD.cont X hn hN hm (J n) |a| (1/k) hp.2 (Nat.lt_succ_iff.mp hp.1.2),
      blockCost_eq hD.cont X hn hN hm (J n) |a| (1/k) hm le_rfl]
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have h3 := (squeeze_zero_norm (fun n => hdiff (n+1) n.succ_pos)
    (hd0.comp (tendsto_add_atTop_nat 1))).add hmain
  rw [zero_add] at h3
  exact h3.congr fun n => sub_add_cancel _ _

/-- The mean block value is at most the mean loss of one bin on the block. -/
theorem barBlock_mean_le (hD : Dens f g) (hn : 0 < n) (hm : 0 < m) (hJ : J < N)
    {A : Finset ℕ} (hA : m ∈ A) :
    ∫ X, barBlock f X N m J A ∂iidLaw (densLaw f) n ≤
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
  refine (integral_mono (barBlock_int hD hn hm hJ hA) h3 fun X => ?_).trans ?_
  · refine (barBlock_le X N J hm hA).trans ?_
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

/-! ### The least value with a price per cell -/

theorem cells_nonempty (m : ℕ) : (Finset.range m).powerset.Nonempty := ⟨∅, by simp⟩

/-- Least mean value of block J over all sets of cells, with the price μ for each cell. -/
def blockPrice (f : ℝ → ℝ) (T k : ℕ) (μ : ℝ) (n J : ℕ) : ℝ :=
  (Finset.range (T*k)).powerset.inf' (cells_nonempty _) fun A =>
    ∫ X, barBlock f X (blocks T n) (T*k) J (baseCells T k ∪ A) ∂iidLaw (densLaw f) n + μ * A.card

/-- The same in the Gaussian model with slope a and density b. -/
def modelPrice (T k : ℕ) (μ a b : ℝ) : ℝ :=
  (Finset.range (T*k)).powerset.inf' (cells_nonempty _) fun A =>
    barRisk (baseCells T k ∪ A) a b (1/k) (T*k) + μ * A.card

theorem last_mem (T k : ℕ) (A : Finset ℕ) : T*k ∈ baseCells T k ∪ A := by simp [baseCells]

theorem blockPrice_nonneg (f : ℝ → ℝ) (hT : 0 < T) (hk : 0 < k) (hμ : 0 ≤ μ) (n J : ℕ) :
    0 ≤ blockPrice f T k μ n J :=
  Finset.le_inf' _ _ fun _ _ => add_nonneg
    (integral_nonneg fun X => barBlock_nonneg f X _ J (Nat.mul_pos hT hk) _) (by positivity)

theorem blockPrice_le (hD : Dens f g) (hn : 0 < n) (hT : 0 < T) (hk : 0 < k)
    (hJ : J < blocks T n) : blockPrice f T k μ n J ≤ oneBin f g (blocks T n) n J := by
  refine (Finset.inf'_le _ (b := ∅) (by simp)).trans ?_
  rw [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
  exact barBlock_mean_le hD hn (Nat.mul_pos hT hk) hJ (last_mem T k ∅)

/-- At almost every point the priced value of the block containing it converges. -/
theorem blockPrice_limit (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (μ : ℝ) :
    ∀ᵐ x ∂unitVol, Tendsto (fun n : ℕ => blockPrice f T k μ n ⌊(blocks T n:ℝ) * x⌋₊) atTop
      (𝓝 (modelPrice T k μ |g x| (f x))) := by
  filter_upwards [ae_hasDeriv hD] with x hx
  unfold blockPrice modelPrice
  exact Tendsto.finset_inf'_nhds_apply _ fun A _ =>
    (bar_limit_at hD hT hk hx.1 hx.2.1 (last_mem T k A)).add_const _

/-- The average over the blocks of the least priced value converges. The menu does not occur. -/
theorem price_limit (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (hμ : 0 ≤ μ) :
    Tendsto (fun n : ℕ =>
      (∑ J ∈ Finset.range (blocks T n), blockPrice f T k μ n J) / blocks T n) atTop
        (𝓝 (∫ x in (0:ℝ)..1, modelPrice T k μ |g x| (f x))) := by
  let V (n J : ℕ) : ℝ := blockPrice f T k μ n J
  have hN (n : ℕ) : 0 < blocks T (n+1) := blocks_pos hT n.succ_pos
  have hf : Integrable f unitVol :=
    ((hD.cont.intervalIntegrable 0 1).1 : IntegrableOn f (Ioc 0 1) volume)
  have hg : Integrable (fun x => g x ^ 2) unitVol :=
    ((hD.sq 0 1).1 : IntegrableOn (fun x => g x ^ 2) (Ioc 0 1) volume)
  have hG : ∫ x, ((T:ℝ)^3 * g x ^ 2 + f x) ∂unitVol = (T:ℝ)^3 * (∫ x in (0:ℝ)..1, g x ^ 2) + 1 := by
    have h1 := hD.mass
    rw [intervalIntegral.integral_of_le zero_le_one] at h1
    rw [integral_add (hg.const_mul _) hf, integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one]
    exact congrArg _ h1
  have h := pratt (μ := unitVol) (φ := fun n x => V (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊)
    (G := fun n x => oneBin f g (blocks T (n+1)) (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊)
    (φ' := fun x => modelPrice T k μ |g x| (f x)) (G' := fun x => (T:ℝ)^3 * g x ^ 2 + f x)
    (fun n => (step_measurable _ _).aestronglyMeasurable) (fun n => step_integrable _ _)
    ((hg.const_mul _).add hf)
    (fun n => ae_of_all _ fun x => blockPrice_nonneg f hT hk hμ _ _)
    (fun n => (ae_hasDeriv hD).mono fun x hx =>
      blockPrice_le hD n.succ_pos hT hk (floor_lt hx.1 (hN n)))
    ((blockPrice_limit hD hT hk μ).mono fun x hx => hx.comp (tendsto_add_atTop_nat 1))
    ((ae_hasDeriv hD).mono fun x hx =>
      (oneBin_tendsto hD hT hx.1 hx.2.2).comp (tendsto_add_atTop_nat 1)) (by
      rw [hG]
      simp only [fun n => oneBin_integral hD (hN n) (n+1)]
      exact (((scale_cube_tendsto hT).mul_const _).add_const 1).comp (tendsto_add_atTop_nat 1))
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (tendsto_add_atTop_iff_nat 1).mp (h.congr fun n => ?_)
  exact step_integral (V (n+1)) (hN n)

end OracleCount.MenuLower
