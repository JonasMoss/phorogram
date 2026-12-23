module

public import SharpRisk.BlockCounts

/-! # The limit of the risk of one block

`block_limit`: at almost every x the mean optimum of the block of x converges to the risk of the
Gaussian model with slope |f' x| and density f x (Lemma 12 of the note). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

variable {N m n T k : ℕ} {f g : ℝ → ℝ} {x : ℝ}

/-! ### Only the costs of forward steps matter -/

theorem opt_congr {c c' : ℕ → ℕ → ℝ} {m : ℕ} (h : ∀ i j, i < j → j ≤ m → c i j = c' i j) :
    opt c m = opt c' m :=
  le_antisymm (opt_mono fun i j a b => (h i j a b).le) (opt_mono fun i j a b => (h i j a b).ge)

/-- `opt_lip` with the sum over forward steps only. -/
theorem opt_lip_lt (c c' : ℕ → ℕ → ℝ) (m : ℕ) :
    |opt c m - opt c' m| ≤ ∑ p ∈ (Finset.range (m+1) ×ˢ Finset.range (m+1)).filter
      (fun p => p.1 < p.2), |c p.1 p.2 - c' p.1 p.2| := by
  have h := opt_lip (fun i j => if i < j then c i j else 0)
    (fun i j => if i < j then c' i j else 0) m
  rw [opt_congr (c' := c) fun i j a _ => ite_eq_left a,
    opt_congr (c' := c') fun i j a _ => ite_eq_left a] at h
  refine h.trans_eq ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

/-! ### The cost as a function of the normalized counts -/

/-- Extension of a vector by zero. -/
def vecExt (ξ : EuclideanSpace ℝ (Fin m)) (l : ℕ) : ℝ := if h : l < m then ξ ⟨l, h⟩ else 0

theorem vecExt_continuous (l : ℕ) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin m) => vecExt ξ l := by
  unfold vecExt
  split_ifs <;> fun_prop

/-- Cost with normalized counts ξ. -/
def vecCost (a δ : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) (i j : ℕ) : ℝ :=
  a^2 * (((j:ℝ) - i) * δ)^3 / 12 + (∑ l ∈ Finset.Ico i j, vecExt ξ l)^2 / ((j:ℝ) - i)

theorem vecCost_continuous (a δ : ℝ) (i j : ℕ) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin m) => vecCost a δ ξ i j := by
  have := fun l => vecExt_continuous (m := m) l
  unfold vecCost; fun_prop

theorem vecCost_nonneg (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (ξ : EuclideanSpace ℝ (Fin m)) {i j : ℕ}
    (h : i < j) : 0 ≤ vecCost a δ ξ i j := by
  have : (0:ℝ) ≤ (j:ℝ) - i := sub_nonneg.2 (Nat.cast_le.2 h.le)
  unfold vecCost; positivity

/-- At the limit vector the costs are those of the model. -/
theorem vecCost_limit (a δ : ℝ) {b : ℝ} (hb : 0 ≤ b) (g : ℕ → ℝ) {i j : ℕ} (hj : j ≤ m) :
    vecCost a δ (limitVec b m g) i j = modelCost a b δ g i j := by
  have h : ∑ l ∈ Finset.Ico i j, vecExt (limitVec b m g) l = √b * ∑ l ∈ Finset.Ico i j, g l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have : l < m := (Finset.mem_Ico.mp hl).2.trans_le hj
    simp [vecExt, this, limitVec]
  rw [vecCost, modelCost, h, mul_pow (√b), Real.sq_sqrt hb]

theorem massErr_add (f : ℝ → ℝ) (X : Fin n → ℝ) {l r u : ℝ} (h1 : l ≤ u) (h2 : u ≤ r) :
    massErr f X l u + massErr f X u r = massErr f X l r := by
  unfold massErr; rw [← sampleMass_split X h1 h2]; ring

theorem massErr_sum (f : ℝ → ℝ) (X : Fin n → ℝ) {z : ℕ → ℝ} (hz : Monotone z) {i j : ℕ}
    (h : i < j) : ∑ l ∈ Finset.Ico i j, massErr f X (z l) (z (l+1)) = massErr f X (z i) (z j) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [Finset.sum_Ico_succ_top ((Nat.le_succ i).trans h), ih,
      massErr_add f X (hz ((Nat.le_succ i).trans h)) (hz (Nat.le_succ j))]

theorem vecExt_cellVec (f : ℝ → ℝ) (X : Fin n → ℝ) (N J : ℕ) {i j : ℕ} (h : i < j) (hj : j ≤ m) :
    ∑ l ∈ Finset.Ico i j, vecExt (cellVec f N m J X) l =
      (√((n:ℝ)/((N:ℝ)*m)))⁻¹ * (n * massErr f X (node N m J i) (node N m J j)) := by
  rw [← massErr_sum f X (node_mono N m J) h, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have : l < m := (Finset.mem_Ico.mp hl).2.trans_le hj
  simp [vecExt, this, cellVec]

/-- The variance part of the cost in terms of the normalized counts. -/
theorem cellVec_sq (f : ℝ → ℝ) (X : Fin n → ℝ) (hn : 0 < n) (hN : 0 < N) (hm : 0 < m) (J : ℕ)
    {i j : ℕ} (h : i < j) (hj : j ≤ m) :
    (∑ l ∈ Finset.Ico i j, vecExt (cellVec f N m J X) l)^2 / ((j:ℝ) - i) =
      n * (massErr f X (node N m J i) (node N m J j) ^ 2 / (node N m J j - node N m J i)) := by
  have h1 : (0:ℝ) < (j:ℝ) - i := sub_pos.2 (Nat.cast_lt.2 h)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [vecExt_cellVec f X N J h hj, node_sub, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem blockCost_eq (hf : Continuous f) (X : Fin n → ℝ) (hn : 0 < n) (hN : 0 < N) (hm : 0 < m)
    (J : ℕ) (a δ : ℝ) {i j : ℕ} (h : i < j) (hj : j ≤ m) :
    blockCost f X N m J i j - vecCost a δ (cellVec f N m J X) i j =
      n * bias f (node N m J i) (node N m J j) - a^2 * (((j:ℝ) - i) * δ)^3 / 12 := by
  rw [blockCost, binLossOf_bias hf X (node_strict hN hm J h), vecCost,
    cellVec_sq f X hn hN hm J h hj]
  ring

/-! ### The limit -/

/-- Lemma 12 at a point of differentiability. -/
theorem block_limit_at (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (hx : x ∈ Ico (0:ℝ) 1) {a : ℝ}
    (hd : HasDerivAt f a x) :
    Tendsto (fun n : ℕ => ∫ X, blockOpt f X (blocks T n) (T*k) ⌊(blocks T n:ℝ) * x⌋₊
      ∂iidLaw (densLaw f) n) atTop (𝓝 (modelRisk |a| (f x) (1/k) (T*k))) := by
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
    have h1 := bias_limit hD.cont hT hk hx.1 hd hp.2 (Nat.lt_succ_iff.mp hp.1.2)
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
    rw [← integral_sub (integrable_blockOpt hD hn hm (floor_lt hx hN)) h1]
    refine (norm_integral_le_of_norm_le_const (C := d n) (ae_of_all _ fun X => ?_)).trans_eq
      (by simp)
    refine (opt_lip_lt _ _ _).trans_eq (Finset.sum_congr rfl fun p hp => ?_)
    have hp := Finset.mem_filter.mp hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    rw [blockCost_eq hD.cont X hn hN hm (J n) |a| (1/k) hp.2 (Nat.lt_succ_iff.mp hp.1.2)]
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have h3 := (squeeze_zero_norm (fun n => hdiff (n+1) n.succ_pos)
    (hd0.comp (tendsto_add_atTop_nat 1))).add hmain
  rw [zero_add] at h3
  exact h3.congr fun n => sub_add_cancel _ _

/-- An integral function has the integrand as derivative almost everywhere on [0,1). -/
theorem ae_hasDeriv (hD : Dens f g) :
    ∀ᵐ x ∂unitVol, x ∈ Ico (0:ℝ) 1 ∧ HasDerivAt f (g x) x ∧
      HasDerivAt (fun y => ∫ u in (0:ℝ)..y, g u ^ 2) (g x ^ 2) x := by
  have h0 : (0:ℝ) ∈ uIcc (0:ℝ) 1 := left_mem_uIcc
  unfold unitVol
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (Measure.ae_ne volume 1),
    ae_restrict_of_ae (hD.int 0 1).ae_hasDerivAt_integral,
    ae_restrict_of_ae (hD.sq 0 1).ae_hasDerivAt_integral] with x hx hne h1 h2
  have hx' : x ∈ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hx
  refine ⟨⟨hx.1.le, hx.2.lt_of_ne hne⟩, ?_, h2 hx' 0 h0⟩
  have e : f = fun y => f 0 + ∫ u in (0:ℝ)..y, g u := by ext y; rw [← hD.ftc 0 y]; ring
  have h3 := (h1 hx' 0 h0).const_add (f 0)
  rwa [← e] at h3

/-- At almost every point the risk of the block containing it converges. -/
theorem block_limit {f g : ℝ → ℝ} (hD : Dens f g) {T k : ℕ} (hT : 0 < T) (hk : 0 < k) :
    ∀ᵐ x ∂unitVol, Tendsto (fun n : ℕ => ∫ X, blockOpt f X (blocks T n) (T*k)
      ⌊(blocks T n:ℝ) * x⌋₊ ∂iidLaw (densLaw f) n) atTop
        (𝓝 (modelRisk |g x| (f x) (1/k) (T*k))) := by
  filter_upwards [ae_hasDeriv hD] with x hx
  exact block_limit_at hD hT hk hx.1 hx.2.1

end OracleCount.SharpRisk
