module

public import SharpCount.TwoBlocksPoint
public import SharpCount.TwoBlocksLaw

/-! # Mean gain of the block of a point, and of the blocks of two points

The mean gain of the block of x tends to the model gain with slope |f' x| and density f x. For
x ≠ y the mean of the product of the two gains tends to the product of the limits. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {n N m T k J : ℕ} {f g : ℝ → ℝ} {x y a a₁ a₂ η : ℝ}

/-! ### Uniform bound and measurability -/

theorem prim_diff_le (hD : Dens f g) {S l r : ℝ} (hS : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ S) (hl : 0 ≤ l)
    (hlr : l ≤ r) (hr : r ≤ 1) : prim f r - prim f l ≤ S * (r-l) := by
  rw [prim_sub hD.cont]
  have h := intervalIntegral.integral_mono_on hlr (hD.cont.intervalIntegrable l r)
    (intervalIntegrable_const (μ := volume) (c := S)) fun x hx =>
      hS x ⟨hl.trans hx.1, hx.2.trans hr⟩
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h

theorem blockGain_bound (hD : Dens f g) {S : ℝ} (hS : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ S) (hT : 0 < T)
    (hm : 0 < m) (hJ : J < blocks T n) (ha : 0 < a) (hη : η ≠ 0) (X : Fin n → ℝ) :
    |blockGain a η f X (blocks T n) m J| ≤ (steps m).card * (m * (S*T*(1/a))) := by
  have hN : (0:ℝ) < blocks T n := by exact_mod_cast (Nat.zero_le J).trans_lt hJ
  have hS0 : 0 ≤ S := (hD.nonneg 0).trans (hS 0 ⟨le_rfl, zero_le_one⟩)
  refine gain_bound hη (c := blockCost f X _ m J) (r := blockTube a f X _ m J)
    fun i j _ hj => ?_
  unfold blockTube
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (S*T*(1/a))
    fun l hl => ?_).trans ?_)
  · have hlm : l + 1 ≤ m := (Finset.mem_Ico.mp hl).2.trans_le hj
    set z := node (blocks T n) m J
    have h1 : z l ≤ z (l+1) := node_mono _ _ _ (Nat.le_succ l)
    have h2 := prim_diff_le hD hS (node_nonneg _ _ _ l) h1 (node_le_one hJ hm hlm)
    have h3 : z (l+1) - z l ≤ 1/blocks T n := by
      have b1 : z (l+1) ≤ ((J:ℝ)+1)/blocks T n := node_le_last hm hlm _ _
      have b2 : (J:ℝ)/blocks T n ≤ z l := node_ge_first _ _ _ l
      have b3 : ((J:ℝ)+1)/blocks T n = (J:ℝ)/blocks T n + 1/blocks T n := by ring
      linarith
    have h4 : 0 ≤ prim f (z (l+1)) - prim f (z l) := sub_nonneg.mpr (hD.mono h1)
    have h5 : (n:ℝ)^(1/3:ℝ) * (prim f (z (l+1)) - prim f (z l)) ≤ S*T := by
      calc _ ≤ ((blocks T n:ℝ)*T) * (S * (1/blocks T n)) := by
            refine mul_le_mul (blocks_mul_ge hT n) (h2.trans ?_) h4 (by positivity)
            exact mul_le_mul_of_nonneg_left h3 hS0
        _ = _ := by field_simp
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) h4), abs_of_nonneg (tri_pos' ha _)]
    exact mul_le_mul h5 (tri_top ha _) (tri_pos' ha _) (by positivity)
  · rw [nsmul_eq_mul, Nat.card_Ico]
    have : ((j-i:ℕ):ℝ) ≤ m := by exact_mod_cast (Nat.sub_le j i).trans hj
    gcongr

theorem blockGain_measurable (hf : Continuous f) (a η : ℝ) (n : ℕ) (hN : 0 < N) (hm : 0 < m)
    (J : ℕ) : Measurable fun X : Fin n → ℝ => blockGain a η f X N m J := by
  refine Measurable.div_const (Measurable.sub (measurable_opt_of fun i j hij _ => ?_)
    (measurable_blockOpt hf n hN hm J)) η
  have h1 : Measurable fun X : Fin n → ℝ => blockCost f X N m J i j := by
    simp only [blockCost, binLossOf_bias hf _ (node_strict hN hm J hij)]
    exact ((((measurable_massErr_left f n _ _).pow_const 2).div_const _).const_add _).const_mul _
  refine h1.add (Measurable.const_mul (Finset.measurable_fun_sum _ fun l _ => ?_) η)
  refine ((tri_cts a).measurable.comp (Measurable.const_mul ?_ _)).const_mul _
  exact (measurable_sampleMass n _ _).sub
    (((measurable_sampleMass n _ _).div_const _).const_mul _)

/-! ### Mean size of the normalized counts -/

theorem vecSum_mean (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (hn : 0 < n)
    (hx : x ∈ Ico (0:ℝ) 1) {S : ℝ} (hS : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ S) :
    Integrable (fun X => vecSum (cellVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ X))
      (iidLaw (densLaw f) n) ∧
    ∫ X, vecSum (cellVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ X) ∂iidLaw (densLaw f) n ≤
      (T*k:ℕ) * (1+S) := by
  have := hD.prob
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hN := blocks_pos hT hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set J := ⌊(blocks T n:ℝ)*x⌋₊
  have hJ : J < blocks T n := floor_lt hx hN
  let z := node (blocks T n) (T*k) J
  let G (l : Fin (T*k)) (X : Fin n → ℝ) : ℝ :=
    1 + n * (massErr f X (z l) (z (l+1)) ^ 2 / (z (l+1) - z l))
  have hz (l : Fin (T*k)) : z l < z (l+1) := node_strict hN hm J (Nat.lt_succ_self _)
  have hv (l : Fin (T*k)) := hD.mass_var hn (l := z l) (r := z (l+1)) (node_nonneg _ _ _ _)
    (hz l).le (node_le_one hJ hm l.isLt)
  have hGi (l) : Integrable (G l) (iidLaw (densLaw f) n) :=
    (integrable_const _).add (((hv l).1.div_const _).const_mul _)
  have hGe (l) : ∫ X, G l X ∂iidLaw (densLaw f) n ≤ 1 + S := by
    unfold G
    rw [integral_add (integrable_const _) (((hv l).1.div_const _).const_mul _),
      integral_const_mul, integral_div]
    simp only [integral_const, probReal_univ, one_smul]
    have h1 := prim_diff_le hD hS (node_nonneg _ _ _ _) (hz l).le (node_le_one hJ hm l.isLt)
    have h2 := sub_pos.mpr (hz l)
    have h3 : (∫ X, massErr f X (z l) (z (l+1)) ^ 2 ∂iidLaw (densLaw f) n) ≤
        S * (z (l+1) - z l) / n := (hv l).2.trans (by gcongr)
    have h4 : (n:ℝ) * ((∫ X, massErr f X (z l) (z (l+1)) ^ 2 ∂iidLaw (densLaw f) n) /
        (z (l+1) - z l)) ≤ S := by
      calc _ ≤ (n:ℝ) * (S * (z (l+1) - z l) / n / (z (l+1) - z l)) := by gcongr
        _ = S := by field_simp
    linarith
  have hle (l : Fin (T*k)) (X : Fin n → ℝ) :
      |cellVec f (blocks T n) (T*k) J X l| ≤ G l X := by
    have h1 := cellVec_sq f X hn hN hm J (Nat.lt_succ_self (l:ℕ)) l.isLt
    rw [Nat.succ_eq_add_one, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty,
      zero_add] at h1
    push_cast at h1
    rw [add_sub_cancel_left, div_one] at h1
    have h2 : vecExt (cellVec f (blocks T n) (T*k) J X) l = cellVec f (blocks T n) (T*k) J X l := by
      simp [vecExt]
    rw [h2] at h1
    simp only [G, z]
    rw [← h1, ← sq_abs]
    nlinarith [sq_nonneg (|cellVec f (blocks T n) (T*k) J X l| - 1)]
  have hci (l : Fin (T*k)) :
      Integrable (fun X => |cellVec f (blocks T n) (T*k) J X l|) (iidLaw (densLaw f) n) := by
    have h1 : Continuous fun v : EuclideanSpace ℝ (Fin (T*k)) => |v l| := by fun_prop
    refine (hGi l).mono' (h1.measurable.comp
      (cellVec_measurable f n _ _ _)).aestronglyMeasurable (ae_of_all _ fun X => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_abs _).trans_le (hle l X)
  refine ⟨integrable_finsetSum _ fun l _ => hci l, ?_⟩
  unfold vecSum
  rw [integral_finsetSum _ fun l _ => hci l]
  refine (Finset.sum_le_card_nsmul _ _ (1+S) fun l _ =>
    (integral_mono (hci l) (hGi l) (hle l)).trans (hGe l)).trans_eq ?_
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

/-! ### Approximation by the model gain -/

/-- Model gain at the normalized counts of the block of x. -/
def nearGain (a a₁ η : ℝ) (f : ℝ → ℝ) (T k : ℕ) (x : ℝ) (X : Fin n → ℝ) : ℝ :=
  vecGain a a₁ (f x) (1/k) η (cellVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ X)

theorem nearGain_measurable (a a₁ η : ℝ) (f : ℝ → ℝ) (T k : ℕ) (x : ℝ) (n : ℕ) :
    Measurable (nearGain (n := n) a a₁ η f T k x) :=
  (vecGain_continuous _ _ _ _ _).measurable.comp (cellVec_measurable f n _ _ _)

theorem gain_point (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (ha : 0 < a) (hη : η ≠ 0)
    (hx : x ∈ Ico (0:ℝ) 1) (hd : HasDerivAt f a₁ x) :
    ∃ D : ℕ → ℝ, Tendsto D atTop (𝓝 0) ∧ ∀ n, 0 < n →
      ∫ X, |blockGain a η f X (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ -
        nearGain a a₁ η f T k x X| ∂iidLaw (densLaw f) n ≤ D n := by
  have := hD.prob
  have hm : 0 < T*k := Nat.mul_pos hT hk
  let S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2
  have hS : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ S := fun x hx => dens_sup hD hx
  let B (p : ℕ × ℕ) (n : ℕ) : ℝ := |(n:ℝ) * bias f (pnode T k x n p.1) (pnode T k x n p.2) -
    a₁^2 * (((p.2:ℝ) - p.1) * (1/k))^3 / 12|
  let d₀ (n : ℕ) : ℝ := ∑ p ∈ steps (T*k), (2/|η| * B p n + tubeErr₀ a a₁ f T k x p.1 p.2 n)
  let d₁ (n : ℕ) : ℝ := ∑ p ∈ steps (T*k), tubeErr₁ a f T k x p.1 p.2 n
  have h0 : Tendsto d₀ atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := steps (T*k))]
    refine tendsto_finsetSum _ fun p hp => ?_
    obtain ⟨h1, h2⟩ := mem_steps.mp hp
    have h3 := ((bias_limit hD.cont hT hk hx.1 hd h1 h2).sub_const
      (a₁^2 * (((p.2:ℝ) - p.1) * (1/k))^3 / 12)).abs
    rw [sub_self, abs_zero] at h3
    have h4 := (h3.const_mul (2/|η|)).add
      (tubeErr₀_tendsto (i := p.1) hD.cont hT hk hx.1 hd a h2)
    rw [mul_zero, add_zero] at h4
    exact h4
  have h1 : Tendsto d₁ atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := steps (T*k))]
    exact tendsto_finsetSum _ fun p _ => tubeErr₁_tendsto hT hk a f x p.1 p.2
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hd1 (n : ℕ) : 0 ≤ d₁ n := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun l _ => by
    have := hD.nonneg x
    positivity
  refine ⟨fun n => d₀ n + d₁ n * ((T*k:ℕ)*(1+S)), by simpa using h0.add (h1.mul_const _),
    fun n hn => ?_⟩
  obtain ⟨hZi, hZe⟩ := vecSum_mean hD hT hk hn hx hS
  have hpt (X : Fin n → ℝ) : |blockGain a η f X (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ -
      nearGain a a₁ η f T k x X| ≤ d₀ n + d₁ n *
        vecSum (cellVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ X) := by
    refine (gain_near hη (blockCost f X _ _ _) (blockTube a f X _ _ _) _ _ _).trans ?_
    simp only [d₀, d₁]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨h1, h2⟩ := mem_steps.mp hp
    rw [blockCost_eq hD.cont X hn (blocks_pos hT hn) hm _ a₁ (1/k) h1 h2, add_assoc]
    exact add_le_add le_rfl (tube_near hT hk hn ha (hD.nonneg x) X h2)
  refine (integral_mono_of_nonneg (ae_of_all _ fun X => abs_nonneg _)
    ((integrable_const (d₀ n)).add (hZi.const_mul (d₁ n))) (ae_of_all _ hpt)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (hZi.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hZe (hd1 n))

/-! ### Limits of the means -/

/-- Weak convergence for a bounded continuous function and laws of random vectors. -/
theorem weak_bounded {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E} (h : Tendsto μ atTop (𝓝 ν))
    {φ : E → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ v, |φ v| ≤ C) :
    Tendsto (fun n => ∫ v, φ v ∂(μ n : Measure E)) atTop (𝓝 (∫ v, φ v ∂(ν : Measure E))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (BoundedContinuousFunction.ofNormedAddCommGroup φ hφ C hC)

theorem gain_limit (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (ha : 0 < a) (hη : η ≠ 0)
    (hx : x ∈ Ico (0:ℝ) 1) (hd : HasDerivAt f a₁ x) :
    Tendsto (fun n : ℕ => ∫ X, blockGain a η f X (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊
      ∂iidLaw (densLaw f) n) atTop (𝓝 (gainRisk a |a₁| (f x) (1/k) η (T*k))) := by
  have := hD.prob
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hb := hD.nonneg x
  have hδ : (0:ℝ) ≤ 1/k := by positivity
  let ξ (n : ℕ) : (Fin n → ℝ) → EuclideanSpace ℝ (Fin (T*k)) :=
    cellVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊
  have hξ (n : ℕ) : Measurable (ξ n) := cellVec_measurable f n _ _ _
  have hL := limitVec_measurable (f x) (T*k)
  have h1 := weak_bounded (cellVec_tendsto hD hT hk hx
    (μ := fun n => ⟨(iidLaw (densLaw f) n).map (ξ n), inferInstance⟩)
    (ν := ⟨gaussLaw.map (limitVec (f x) (T*k)), inferInstance⟩) (fun _ => rfl) rfl)
    (vecGain_continuous a a₁ (f x) (1/k) η) (vecGain_bound ha hb hδ hη)
  change Tendsto (fun n => ∫ v, vecGain a a₁ (f x) (1/k) η v ∂(iidLaw (densLaw f) n).map (ξ n))
    atTop (𝓝 (∫ v, vecGain a a₁ (f x) (1/k) η v ∂gaussLaw.map (limitVec (f x) (T*k)))) at h1
  rw [vecGain_mean ha hb hδ hη, ← gainRisk_abs ha hb hδ hη] at h1
  simp only [fun n => integral_map (hξ n).aemeasurable
    (vecGain_continuous a a₁ (f x) (1/k) η).aestronglyMeasurable] at h1
  obtain ⟨D, hD0, hDn⟩ := gain_point hD hT hk ha hη hx hd
  have h2 : Tendsto (fun n : ℕ => (∫ X, blockGain a η f X (blocks T n) (T*k)
      ⌊(blocks T n:ℝ)*x⌋₊ ∂iidLaw (densLaw f) n) -
        ∫ X, nearGain a a₁ η f T k x X ∂iidLaw (densLaw f) n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hD0
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hN := blocks_pos hT hn
    have i1 : Integrable (fun X => blockGain a η f X (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊)
        (iidLaw (densLaw f) n) :=
      Integrable.of_bound (blockGain_measurable hD.cont a η n hN hm _).aestronglyMeasurable _
        (ae_of_all _ (blockGain_bound hD (fun x hx => dens_sup hD hx) hT hm (floor_lt hx hN)
          ha hη))
    have i2 : Integrable (nearGain a a₁ η f T k x) (iidLaw (densLaw f) n) :=
      Integrable.of_bound (nearGain_measurable a a₁ η f T k x n).aestronglyMeasurable _
        (ae_of_all _ fun X => vecGain_bound ha hb hδ hη _)
    rw [← integral_sub i1 i2]
    exact (norm_integral_le_integral_norm _).trans (hDn n hn)
  have h3 := h2.add h1
  rw [zero_add] at h3
  exact h3.congr fun n => sub_add_cancel _ _

theorem pair_limit (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (ha : 0 < a) (hη : η ≠ 0)
    (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) (hxy : x ≠ y) (hdx : HasDerivAt f a₁ x)
    (hdy : HasDerivAt f a₂ y) :
    Tendsto (fun n : ℕ => ∫ X, blockGain a η f X (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ *
      blockGain a η f X (blocks T n) (T*k) ⌊(blocks T n:ℝ)*y⌋₊ ∂iidLaw (densLaw f) n) atTop
        (𝓝 (gainRisk a |a₁| (f x) (1/k) η (T*k) * gainRisk a |a₂| (f y) (1/k) η (T*k))) := by
  have := hD.prob
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hδ : (0:ℝ) ≤ 1/k := by positivity
  let E := EuclideanSpace ℝ (Fin (T*k))
  let ξ (n : ℕ) : (Fin n → ℝ) → WithLp 2 (E × E) :=
    pairVec f (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊ ⌊(blocks T n:ℝ)*y⌋₊
  have hξ (n : ℕ) : Measurable (ξ n) := pairVec_measurable f n _ _ _ _
  let φ (v : WithLp 2 (E × E)) : ℝ := vecGain a a₁ (f x) (1/k) η (WithLp.ofLp v).1 *
    vecGain a a₂ (f y) (1/k) η (WithLp.ofLp v).2
  have hφ : Continuous φ := by
    have h1 := vecGain_continuous (m := T*k) a a₁ (f x) (1/k) η
    have h2 := vecGain_continuous (m := T*k) a a₂ (f y) (1/k) η
    exact (h1.comp (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E E))).mul
      (h2.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E E)))
  set Cx := ((steps (T*k)).card : ℝ) * (f x * (1/k) * ((T*k:ℕ) * (1/a)))
  set Cy := ((steps (T*k)).card : ℝ) * (f y * (1/k) * ((T*k:ℕ) * (1/a)))
  have hbx : ∀ v : E, |vecGain a a₁ (f x) (1/k) η v| ≤ Cx := vecGain_bound ha (hD.nonneg x) hδ hη
  have hby : ∀ v : E, |vecGain a a₂ (f y) (1/k) η v| ≤ Cy := vecGain_bound ha (hD.nonneg y) hδ hη
  have hCx : 0 ≤ Cx := (abs_nonneg _).trans (hbx 0)
  have hCy : 0 ≤ Cy := (abs_nonneg _).trans (hby 0)
  let P : Measure (WithLp 2 (E × E)) := ((gaussLaw.map (limitVec (f x) (T*k))).prod
    (gaussLaw.map (limitVec (f y) (T*k)))).map (WithLp.toLp 2)
  have hto : Measurable (WithLp.toLp 2 : E × E → WithLp 2 (E × E)) := WithLp.measurable_toLp 2 _
  have h1 := weak_bounded (pair_tendsto hD hT hk hx hy hxy
    (μ := fun n => ⟨(iidLaw (densLaw f) n).map (ξ n), inferInstance⟩)
    (ν := ⟨P, inferInstance⟩) (fun _ => rfl) rfl) hφ (C := Cx * Cy) (fun v => by
      rw [abs_mul]; exact mul_le_mul (hbx _) (hby _) (abs_nonneg _) hCx)
  change Tendsto (fun n => ∫ v, φ v ∂(iidLaw (densLaw f) n).map (ξ n)) atTop
    (𝓝 (∫ v, φ v ∂P)) at h1
  have hP : ∫ v, φ v ∂P =
      gainRisk a |a₁| (f x) (1/k) η (T*k) * gainRisk a |a₂| (f y) (1/k) η (T*k) := by
    rw [integral_map hto.aemeasurable hφ.aestronglyMeasurable,
      gainRisk_abs ha (hD.nonneg x) hδ hη, gainRisk_abs ha (hD.nonneg y) hδ hη,
      ← vecGain_mean ha (hD.nonneg x) hδ hη, ← vecGain_mean ha (hD.nonneg y) hδ hη]
    exact integral_prod_mul _ _
  rw [hP] at h1
  simp only [fun n => integral_map (hξ n).aemeasurable hφ.aestronglyMeasurable] at h1
  obtain ⟨D, hD0, hDn⟩ := gain_point hD hT hk ha hη hx hdx
  obtain ⟨D', hD0', hDn'⟩ := gain_point hD hT hk ha hη hy hdy
  let S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2
  set C := ((steps (T*k)).card : ℝ) * ((T*k:ℕ) * (S*T*(1/a)))
  have h2 : Tendsto (fun n : ℕ => (∫ X, blockGain a η f X (blocks T n) (T*k)
      ⌊(blocks T n:ℝ)*x⌋₊ * blockGain a η f X (blocks T n) (T*k) ⌊(blocks T n:ℝ)*y⌋₊
        ∂iidLaw (densLaw f) n) - ∫ X, nearGain a a₁ η f T k x X * nearGain a a₂ η f T k y X
          ∂iidLaw (densLaw f) n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => C * D n + Cx * D' n) ?_
      (by simpa using (hD0.const_mul C).add (hD0'.const_mul Cx))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hN := blocks_pos hT hn
    let A (x : ℝ) (X : Fin n → ℝ) : ℝ := blockGain a η f X (blocks T n) (T*k) ⌊(blocks T n:ℝ)*x⌋₊
    have bA {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (X) : |A x X| ≤ C :=
      blockGain_bound hD (fun x hx => dens_sup hD hx) hT hm (floor_lt hx hN) ha hη X
    have mA (x : ℝ) : Measurable (A x) := blockGain_measurable hD.cont a η n hN hm _
    have mG (x a₁ : ℝ) : Measurable (nearGain (n := n) a a₁ η f T k x) :=
      nearGain_measurable a a₁ η f T k x n
    have bx (X : Fin n → ℝ) : |nearGain a a₁ η f T k x X| ≤ Cx := hbx _
    have hy' (X : Fin n → ℝ) : |nearGain a a₂ η f T k y X| ≤ Cy := hby _
    have hC : 0 ≤ C := (abs_nonneg _).trans (bA hx fun _ => 0)
    have lA {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : MemLp (A x) 2 (iidLaw (densLaw f) n) :=
      MemLp.of_bound (mA x).aestronglyMeasurable C (ae_of_all _ (bA hx))
    have lx : MemLp (nearGain a a₁ η f T k x) 2 (iidLaw (densLaw f) n) :=
      MemLp.of_bound (mG x a₁).aestronglyMeasurable Cx (ae_of_all _ bx)
    have ly : MemLp (nearGain a a₂ η f T k y) 2 (iidLaw (densLaw f) n) :=
      MemLp.of_bound (mG y a₂).aestronglyMeasurable Cy (ae_of_all _ hy')
    have i1 : Integrable (fun X => |A x X - nearGain a a₁ η f T k x X|) (iidLaw (densLaw f) n) :=
      (((lA hx).sub lx).integrable one_le_two).abs
    have i2 : Integrable (fun X => |A y X - nearGain a a₂ η f T k y X|) (iidLaw (densLaw f) n) :=
      (((lA hy).sub ly).integrable one_le_two).abs
    change ‖(∫ X, A x X * A y X ∂iidLaw (densLaw f) n) - _‖ ≤ _
    have i3 : Integrable (fun X => A x X * A y X) (iidLaw (densLaw f) n) :=
      (lA hx).integrable_mul (lA hy)
    have i4 : Integrable (fun X => nearGain a a₁ η f T k x X * nearGain a a₂ η f T k y X)
      (iidLaw (densLaw f) n) := lx.integrable_mul ly
    rw [← integral_sub i3 i4]
    refine (norm_integral_le_of_norm_le ((i1.const_mul C).add (i2.const_mul Cx))
      (ae_of_all _ fun X => ?_)).trans ?_
    · have e : A x X * A y X - nearGain a a₁ η f T k x X * nearGain a a₂ η f T k y X =
          A y X * (A x X - nearGain a a₁ η f T k x X) +
            nearGain a a₁ η f T k x X * (A y X - nearGain a a₂ η f T k y X) := by ring
      simp only [Pi.add_apply]
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (bA hy X) (norm_nonneg _)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (bx X) (norm_nonneg _)
    · simp only [Pi.add_apply]
      rw [integral_add (i1.const_mul C) (i2.const_mul Cx), integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hDn n hn) hC)
        (mul_le_mul_of_nonneg_left (hDn' n hn) hCx)
  have h3 := h2.add h1
  rw [zero_add] at h3
  exact h3.congr fun n => sub_add_cancel _ _

end OracleCount.SharpCount
