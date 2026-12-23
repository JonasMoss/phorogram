module

public import GridGeneral.CellCost

/-! # The limit of the best cost of m cells of width D

* `NearBlock`: a block of m cells that stays near x. It need not contain x.
* `NearBlock.counts`: the normalized counts of the cells converge in law.
* `NearBlock.risk`: the mean optimum converges to the risk of the Gaussian model.
* `cell_limit`: the same for the block that contains x, Lemma A2(a) of the note. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n m : ℕ} {x a δ : ℝ} {D : ℕ → ℝ}

/-! ### The limit -/

/-- A block of m cells that stays within K cells of x. All conditions hold for large n. -/
structure NearBlock (x K : ℝ) (m : ℕ) (z D : ℕ → ℝ) : Prop where
  K_nonneg : 0 ≤ K
  pos : ∀ᶠ n in atTop, 0 < D n
  left : ∀ᶠ n in atTop, 0 ≤ z n
  right : ∀ᶠ n in atTop, pt (z n) (D n) m ≤ 1
  near : ∀ᶠ n in atTop, ∀ y ∈ Icc (z n) (pt (z n) (D n) m), |y - x| ≤ K * D n

section near
variable {z : ℕ → ℝ} {K : ℝ}

/-- Mesh points of the block tend to x. -/
theorem NearBlock.point (hb : NearBlock x K m z D) (hw : Tendsto D atTop (𝓝 0)) {i : ℕ}
    (hi : i ≤ m) : Tendsto (fun n => pt (z n) (D n) i) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (by simpa using hw.const_mul K)
  filter_upwards [hb.pos, hb.near] with n h1 h2
  exact h2 _ ⟨(pt_zero _ _).symm.trans_le (pt_mono _ h1.le (Nat.zero_le i)), pt_mono _ h1.le hi⟩

/-- The deterministic part of the cost converges. -/
theorem NearBlock.bias (hb : NearBlock x K m z D) (hf : Continuous f) (hd : HasDerivAt f a x)
    (h : Tendsto (fun n : ℕ => (n:ℝ) * D n ^ 3) atTop (𝓝 (δ^3))) {i j : ℕ} (hij : i < j)
    (hj : j ≤ m) :
    Tendsto (fun n : ℕ => (n:ℝ) * SharpRisk.bias f (pt (z n) (D n) i) (pt (z n) (D n) j) -
      a^2 * (((j:ℝ)-i) * δ)^3 / 12) atTop (𝓝 0) := by
  have h1 := (bias_pt hf hd hb.K_nonneg hb.pos h hij (by
    filter_upwards [hb.pos, hb.near] with n h1 h2 y hy
    exact h2 y ⟨(pt_zero _ _).symm.trans_le ((pt_mono _ h1.le (Nat.zero_le i)).trans hy.1),
      hy.2.trans (pt_mono _ h1.le hj)⟩)).sub_const (a^2 * (((j:ℝ)-i) * δ)^3 / 12)
  rwa [sub_self] at h1

/-- The normalized counts of the block converge in law. -/
theorem NearBlock.counts (hb : NearBlock x K m z D) (hD : Dens f g) (hδ : 0 < δ)
    (h : Tendsto (fun n : ℕ => (n:ℝ) * D n ^ 3) atTop (𝓝 (δ^3)))
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    (hμ : ∀ n, (μ n : Measure (EuclideanSpace ℝ (Fin m))) =
      (iidLaw (densLaw f) n).map (famVec f (fun l : Fin m => pt (z n) (D n) l) (D n)))
    (hν : (ν : Measure (EuclideanSpace ℝ (Fin m))) = gaussLaw.map (limitVec (f x) m)) :
    Tendsto μ atTop (𝓝 ν) := by
  have hw := width_tendsto hb.pos h
  refine famVec_tendsto hD (x := fun _ => x) (e := fun l : Fin m => (l:ℕ)) Fin.val_injective ?_
    (fun l => hb.point hw l.isLt.le) hw (mass_tendsto hδ hb.pos h) hμ (hν.trans ?_)
  · filter_upwards [hb.pos, hb.left, hb.right] with n h1 h2 h3 using cells_pt h1 h2 h3
  · congr 1

/-- The mean of the cost of one bin, written with the normalized counts. -/
theorem one_bin_mean (hD : Dens f g) (hn : 0 < n) (hm : 0 < m) {z D : ℝ} (hD0 : 0 < D)
    (hz : 0 ≤ z) (h1 : pt z D m ≤ 1) (a δ : ℝ) :
    Integrable (fun X => vecCost a δ (famVec f (fun l : Fin m => pt z D l) D X) 0 m)
      (iidLaw (densLaw f) n) ∧
    ∫ X, vecCost a δ (famVec f (fun l : Fin m => pt z D l) D X) 0 m ∂iidLaw (densLaw f) n ≤
      a^2 * (m*δ)^3 / 12 + (prim f (pt z D m) - prim f z) / (pt z D m - z) := by
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlt : z < pt z D m := by simpa only [pt_zero] using pt_strict z hD0 hm
  obtain ⟨h2, h3⟩ := hD.mass_var hn hz hlt.le h1
  have e (X : Fin n → ℝ) : vecCost a δ (famVec f (fun l : Fin m => pt z D l) D X) 0 m =
      a^2 * (m*δ)^3 / 12 + n / (pt z D m - z) * massErr f X z (pt z D m) ^ 2 := by
    rw [vecCost, famVec_sq f X hn z hD0 hm le_rfl, pt_zero, Nat.cast_zero, sub_zero]
    ring
  simp only [e]
  refine ⟨(integrable_const _).add (h2.const_mul _), ?_⟩
  rw [integral_add (integrable_const _) (h2.const_mul _), integral_const, integral_const_mul]
  simp only [probReal_univ, one_smul]
  have hw := sub_pos.mpr hlt
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left h3 (div_nonneg hn'.le hw.le)).trans_eq ?_)
  field_simp

/-- **The best cost of a block near x.** -/
theorem NearBlock.risk (hb : NearBlock x K m z D) (hD : Dens f g) (hm : 0 < m) (hδ : 0 < δ)
    (hd : HasDerivAt f a x) (h : Tendsto (fun n : ℕ => (n:ℝ) * D n ^ 3) atTop (𝓝 (δ^3))) :
    Tendsto (fun n : ℕ => ∫ X, opt (cellCost f X (z n) (D n)) m ∂iidLaw (densLaw f) n) atTop
      (𝓝 (modelRisk |a| (f x) δ m)) := by
  have := hD.prob
  have hf0 := hD.nonneg x
  have hw := width_tendsto hb.pos h
  let ξ (n : ℕ) : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m) :=
    famVec f (fun l : Fin m => pt (z n) (D n) l) (D n)
  have hξ (n : ℕ) : Measurable (ξ n) := famVec_measurable f _ _
  have hL := limitVec_measurable (f x) m
  let μ (n : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)) :=
    ⟨(iidLaw (densLaw f) n).map (ξ n), inferInstance⟩
  let ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)) :=
    ⟨gaussLaw.map (limitVec (f x) m), inferInstance⟩
  have hμν : Tendsto μ atTop (𝓝 ν) := hb.counts hD hδ h (fun _ => rfl) rfl
  let Ψ (v : EuclideanSpace ℝ (Fin m)) : ℝ := opt (vecCost |a| δ v) m
  let G (v : EuclideanSpace ℝ (Fin m)) : ℝ := vecCost |a| δ v 0 m
  have hΨ : Continuous Ψ := opt_continuous (fun i j => vecCost_continuous _ _ i j) _
  have hG : Continuous G := vecCost_continuous _ _ _ _
  have hΨ0 (v) : 0 ≤ Ψ v := opt_nonneg (fun i j h => vecCost_nonneg _ hδ.le v h) _
  have hΨG (v) : Ψ v ≤ G v := opt_le_one _ hm
  let β : ℝ := |a|^2 * (m*δ)^3 / 12
  let b (n : ℕ) : ℝ := (prim f (pt (z n) (D n) m) - prim f (pt (z n) (D n) 0)) /
    (pt (z n) (D n) m - pt (z n) (D n) 0)
  have hbl : Tendsto b atTop (𝓝 (f x)) :=
    mean_tendsto hD.cont (hb.pos.mono fun n h1 => pt_strict _ h1 hm) (hb.point hw (Nat.zero_le m))
      (hb.point hw le_rfl)
  -- the dominating function at the limit
  have hGg (γ : ℕ → ℝ) : G (limitVec (f x) m γ) = modelCost |a| (f x) δ γ 0 m :=
    vecCost_limit _ _ hf0 γ le_rfl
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
      integral_div _ fun g : ℕ → ℝ => f x * (∑ l ∈ Finset.Ico 0 m, g l)^2,
      integral_const_mul (f x), gaussLaw_sum_sq]
    have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp [β, hm']
  -- from some N on the block lies in [0,1]
  obtain ⟨N, hN⟩ :=
    ((eventually_gt_atTop 0).and (hb.pos.and (hb.left.and hb.right))).exists_forall_of_atTop
  have hN' (n : ℕ) := hN (n + (N+1)) (by omega)
  have hGn (n : ℕ) := one_bin_mean hD (hN' n).1 hm (hN' n).2.1 (hN' n).2.2.1 (hN' n).2.2.2 |a| δ
  have hs := tendsto_add_atTop_nat (N+1)
  -- convergence of the comparison functional
  have hmain : Tendsto (fun n : ℕ => ∫ X, Ψ (ξ (n+(N+1)) X) ∂iidLaw (densLaw f) (n+(N+1))) atTop
      (𝓝 (modelRisk |a| (f x) δ m)) := by
    have h1 := weak_dominated (hμν.comp hs) hΨ hG hΨ0 hΨG
      (fun n => (integrable_map_measure hG.aestronglyMeasurable (hξ _).aemeasurable).mpr
        (hGn n).1) hGν (b := fun n => β + b (n+(N+1)))
      (fun n => (integral_map (hξ _).aemeasurable hG.aestronglyMeasurable).trans_le (by
        simpa only [b, pt_zero] using (hGn n).2))
      (by rw [hGi]; exact (hbl.comp hs).const_add β)
    have h2 : ∫ v, Ψ v ∂(ν : Measure _) = modelRisk |a| (f x) δ m := by
      change ∫ v, Ψ v ∂(gaussLaw.map _) = _
      rw [integral_map hL.aemeasurable hΨ.aestronglyMeasurable, modelRisk]
      exact integral_congr_ae (ae_of_all _ fun γ =>
        opt_congr fun i j _ hj => vecCost_limit _ _ hf0 γ hj)
    rw [h2] at h1
    exact h1.congr fun n => integral_map (hξ _).aemeasurable hΨ.aestronglyMeasurable
  -- the bias error is uniform in the sample
  let S := (Finset.range (m+1) ×ˢ Finset.range (m+1)).filter fun p => p.1 < p.2
  let d (n : ℕ) : ℝ := ∑ p ∈ S, |(n:ℝ) * SharpRisk.bias f (pt (z n) (D n) p.1)
    (pt (z n) (D n) p.2) - |a|^2 * (((p.2:ℝ) - p.1) * δ)^3 / 12|
  have hd0 : Tendsto d atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := S)]
    refine tendsto_finsetSum _ fun p hp => ?_
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have h1 := (hb.bias hD.cont hd h hp.2 (Nat.lt_succ_iff.mp hp.1.2)).abs
    rwa [← sq_abs a, abs_zero] at h1
  have hdiff (n : ℕ) : ‖∫ X, opt (cellCost f X (z (n+(N+1))) (D (n+(N+1)))) m
      ∂iidLaw (densLaw f) (n+(N+1)) - ∫ X, Ψ (ξ (n+(N+1)) X) ∂iidLaw (densLaw f) (n+(N+1))‖ ≤
      d (n+(N+1)) := by
    obtain ⟨b1, b2, b3, b4⟩ := hN' n
    have h1 : Integrable (fun X => Ψ (ξ (n+(N+1)) X)) (iidLaw (densLaw f) (n+(N+1))) :=
      (hGn n).1.mono' (hΨ.measurable.comp (hξ _)).aestronglyMeasurable (ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (hΨ0 _)]; exact hΨG _)
    rw [← integral_sub (cellOpt_integrable hD b1 b2 b3 hm b4) h1]
    refine (norm_integral_le_of_norm_le_const (C := d (n+(N+1))) (ae_of_all _ fun X => ?_)).trans_eq
      (by simp)
    refine (opt_lip_lt _ _ _).trans_eq (Finset.sum_congr rfl fun p hp => ?_)
    have hp := Finset.mem_filter.mp hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    rw [cellCost_eq hD.cont X b1 _ b2 |a| δ hp.2 (Nat.lt_succ_iff.mp hp.1.2)]
  refine (tendsto_add_atTop_iff_nat (N+1)).mp ?_
  have h3 := (squeeze_zero_norm hdiff (hd0.comp hs)).add hmain
  rw [zero_add] at h3
  exact h3.congr fun n => sub_add_cancel _ _

end near

/-! ### The block that contains a point -/

/-- x lies in its block of width w. -/
theorem floor_block {w : ℝ} (hw : 0 < w) (hx : 0 ≤ x) :
    ⌊x / w⌋₊ * w ≤ x ∧ x < ⌊x / w⌋₊ * w + w := by
  have h1 := Nat.floor_le (div_nonneg hx hw.le)
  have h2 := Nat.lt_floor_add_one (x / w)
  rw [le_div_iff₀ hw] at h1
  rw [div_lt_iff₀ hw] at h2
  exact ⟨h1, by linarith⟩

theorem nearBlock_floor (hm : 0 < m) (hx : x ∈ Ico (0:ℝ) 1) (hD0 : ∀ᶠ n in atTop, 0 < D n)
    (hw : Tendsto D atTop (𝓝 0)) :
    NearBlock x m m (fun n => ⌊x / (m * D n)⌋₊ * (m * D n)) D := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hmw : Tendsto (fun n => (m:ℝ) * D n) atTop (𝓝 0) := by simpa using hw.const_mul (m:ℝ)
  refine ⟨hm'.le, hD0, ?_, ?_, ?_⟩
  · filter_upwards [hD0] with n hn; positivity
  · filter_upwards [hD0, hmw.eventually_lt_const (sub_pos.2 hx.2)] with n hn h1
    have := (floor_block (mul_pos hm' hn) hx.1).1
    unfold pt; linarith
  · filter_upwards [hD0] with n hn y hy
    have h1 := floor_block (mul_pos hm' hn) hx.1
    unfold pt at hy
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2, h1.1, h1.2]

/-- Lemma A2(a): the block at x, for a general cell width D. -/
theorem cell_limit (hD : Dens f g) (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) {x a : ℝ}
    (hx : x ∈ Ico (0:ℝ) 1) (hd : HasDerivAt f a x) {D : ℕ → ℝ} (hD0 : ∀ᶠ n in atTop, 0 < D n)
    (h : Tendsto (fun n : ℕ => (n:ℝ) * D n ^ 3) atTop (𝓝 (δ^3))) :
    Tendsto (fun n : ℕ => ∫ X, opt (cellCost f X (⌊x / (m * D n)⌋₊ * (m * D n)) (D n)) m
      ∂iidLaw (densLaw f) n) atTop (𝓝 (modelRisk |a| (f x) δ m)) :=
  (nearBlock_floor hm hx hD0 (width_tendsto hD0 h)).risk hD hm hδ hd h

end OracleCount.GridGeneral
