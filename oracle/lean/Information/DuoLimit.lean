module

public import Information.DuoModel
public import Information.Deterministic
import Mathlib.Tactic

@[expose] public section

/-! # The empirical risk of the better of two shifted grids

At almost every point the mean cost of the better grid on the block of that point
converges to the Gaussian cost `duoRisk`. The number of bins minimizes the mean and is
chosen before the sample. The average over blocks follows as in `Deterministic`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.Information
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {T κ n J : ℕ} {x : ℝ}

/-- Mean cost of the better of two grids with κ+1 bins in block J, in units of n times loss. -/
def duoCost (f : ℝ → ℝ) (n N J κ : ℕ) : ℝ :=
  ∫ X, duo (blockCost f X N (2*(κ+1)) J) κ ∂iidLaw (densLaw f) n

def duoBlock (f : ℝ → ℝ) (T n J : ℕ) : ℝ :=
  if h : 0 < T then
    (Finset.range (T^2)).inf' (Finset.nonempty_range_iff.mpr (by positivity))
      (duoCost f n (blocks T n) J)
  else 0

theorem duoBlock_attained (f : ℝ → ℝ) {T : ℕ} (hT : 0 < T) (n J : ℕ) :
    ∃ κ : ℕ, duoBlock f T n J = duoCost f n (blocks T n) J κ := by
  rw [duoBlock, dite_eq_left hT]
  obtain ⟨κ, _, h⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.range (T^2)) (Finset.nonempty_range_iff.mpr (by positivity))
    (duoCost f n (blocks T n) J)
  exact ⟨κ, h⟩

theorem duoCost_nonneg (f : ℝ → ℝ) (n N J κ : ℕ) : 0 ≤ duoCost f n N J κ :=
  integral_nonneg fun X => duo_nonneg (fun _ _ h => blockCost_nonneg f X N _ J h.le) κ

theorem duoBlock_nonneg (f : ℝ → ℝ) (hT : 0 < T) (n J : ℕ) : 0 ≤ duoBlock f T n J := by
  obtain ⟨κ, h⟩ := duoBlock_attained f hT n J
  rw [h]; exact duoCost_nonneg _ _ _ _ _

theorem cost_int (hD : Dens f g) (hn : 0 < n) {N m : ℕ} (hJ : J < N) {i j : ℕ} (h : i < j)
    (hj : j ≤ m) : Integrable (fun X => blockCost f X N m J i j) (iidLaw (densLaw f) n) := by
  have hm : 0 < m := by omega
  have hN : 0 < N := by omega
  exact (integrable_binLossOf hD hn (node_nonneg _ _ _ _) (node_strict hN hm J h)
    (node_le_one hJ hm hj)).const_mul _

theorem gridA_int (hD : Dens f g) (hn : 0 < n) {N : ℕ} (hJ : J < N) (κ : ℕ) :
    Integrable (fun X => gridA (blockCost f X N (2*(κ+1)) J) κ) (iidLaw (densLaw f) n) :=
  integrable_finsetSum _ fun i hi => by
    have := Finset.mem_range.mp hi
    exact cost_int hD hn hJ (by omega) (by omega)

theorem gridC_int (hD : Dens f g) (hn : 0 < n) {N : ℕ} (hJ : J < N) (κ : ℕ) :
    Integrable (fun X => gridC (blockCost f X N (2*(κ+1)) J) κ) (iidLaw (densLaw f) n) :=
  ((cost_int hD hn hJ (by omega) (by omega)).add (integrable_finsetSum _ fun i hi => by
    have := Finset.mem_range.mp hi
    exact cost_int hD hn hJ (by omega) (by omega))).add
      (cost_int hD hn hJ (by omega) (by omega))

theorem duo_int (hD : Dens f g) (hn : 0 < n) {N : ℕ} (hJ : J < N) (κ : ℕ) :
    Integrable (fun X => duo (blockCost f X N (2*(κ+1)) J) κ) (iidLaw (densLaw f) n) :=
  (gridA_int hD hn hJ κ).inf (gridC_int hD hn hJ κ)

theorem cost_coarse (f : ℝ → ℝ) (X : Fin n → ℝ) {q : ℕ} (hq : 0 < q) (N m J i j : ℕ) :
    blockCost f X N m J i j = blockCost f X N (q*m) J (q*i) (q*j) := by
  simp only [blockCost, node_refine hq]

theorem duoBlock_le (hD : Dens f g) (hT : 0 < T) (hn : 0 < n) (hJ : J < blocks T n) :
    duoBlock f T n J ≤ oneBin f g (blocks T n) n J := by
  rw [duoBlock, dite_eq_left hT]
  refine (Finset.inf'_le _ (Finset.mem_range.mpr (by positivity : 0 < T^2))).trans ?_
  refine (integral_mono (duo_int hD hn hJ 0) (gridA_int hD hn hJ 0)
    fun X => duo_le _ _).trans ?_
  refine le_trans (le_of_eq ?_) (integral_blockOpt_le hD hn Nat.one_pos hJ)
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  have h := cost_coarse f X two_pos (blocks T n) 1 J 0 1
  simp only [gridA, blockOpt, opt, zero_add, Finset.range_one, Finset.sum_singleton, mul_zero]
  simpa [opt_zero] using h.symm

/-! ### The limit at a point -/

theorem duo_lip (c c' : ℕ → ℕ → ℝ) (κ : ℕ) :
    |duo c κ - duo c' κ| ≤ |gridA c κ - gridA c' κ| + |gridC c κ - gridC c' κ| :=
  (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

theorem gridA_sub (c c' : ℕ → ℕ → ℝ) (κ : ℕ) :
    gridA c κ - gridA c' κ = gridA (fun i j => c i j - c' i j) κ := by
  simp [gridA]

theorem gridC_sub (c c' : ℕ → ℕ → ℝ) (κ : ℕ) :
    gridC c κ - gridC c' κ = gridC (fun i j => c i j - c' i j) κ := by
  simp only [gridC, Finset.sum_sub_distrib]; ring

theorem gridA_congr {c c' : ℕ → ℕ → ℝ} (h : ∀ i j, i < j → j ≤ 2*(κ+1) → c i j = c' i j) :
    gridA c κ = gridA c' κ :=
  Finset.sum_congr rfl fun i hi => by
    have := Finset.mem_range.mp hi
    exact h _ _ (by omega) (by omega)

theorem gridC_congr {c c' : ℕ → ℕ → ℝ} (h : ∀ i j, i < j → j ≤ 2*(κ+1) → c i j = c' i j) :
    gridC c κ = gridC c' κ := by
  unfold gridC
  rw [h 0 1 (by omega) (by omega), h (2*κ+1) (2*κ+2) (by omega) (by omega)]
  congr 2
  exact Finset.sum_congr rfl fun i hi => by
    have := Finset.mem_range.mp hi
    exact h _ _ (by omega) (by omega)

theorem duo_congr {c c' : ℕ → ℕ → ℝ} (h : ∀ i j, i < j → j ≤ 2*(κ+1) → c i j = c' i j) :
    duo c κ = duo c' κ := by rw [duo, duo, gridA_congr h, gridC_congr h]

theorem gridA_tendsto {c : ℕ → ℕ → ℕ → ℝ} {c' : ℕ → ℕ → ℝ}
    (h : ∀ i j, i < j → j ≤ 2*(κ+1) → Tendsto (fun n => c n i j) atTop (𝓝 (c' i j))) :
    Tendsto (fun n => gridA (c n) κ) atTop (𝓝 (gridA c' κ)) :=
  tendsto_finsetSum _ fun i hi => by
    have := Finset.mem_range.mp hi
    exact h _ _ (by omega) (by omega)

theorem gridC_tendsto {c : ℕ → ℕ → ℕ → ℝ} {c' : ℕ → ℕ → ℝ}
    (h : ∀ i j, i < j → j ≤ 2*(κ+1) → Tendsto (fun n => c n i j) atTop (𝓝 (c' i j))) :
    Tendsto (fun n => gridC (c n) κ) atTop (𝓝 (gridC c' κ)) :=
  ((h _ _ (by omega) (by omega)).add (tendsto_finsetSum _ fun i hi => by
    have := Finset.mem_range.mp hi
    exact h _ _ (by omega) (by omega))).add (h _ _ (by omega) (by omega))

theorem duo_continuous {E : Type*} [TopologicalSpace E] {c : E → ℕ → ℕ → ℝ}
    (h : ∀ i j, Continuous fun v => c v i j) (κ : ℕ) : Continuous fun v => duo (c v) κ := by
  unfold duo gridA gridC; fun_prop

/-- The mean cost of the first grid converges. -/
theorem gridA_limit (hD : Dens f g) (hT : 0 < T) (hx : x ∈ Ico (0:ℝ) 1) {a : ℝ}
    (hd : HasDerivAt f a x) (κ : ℕ) :
    Tendsto (fun n => ∫ X, gridA (blockCost f X (blocks T n) (2*(κ+1)) ⌊(blocks T n:ℝ)*x⌋₊) κ
      ∂iidLaw (densLaw f) n) atTop
      (𝓝 (∫ γ, gridA (modelCost a (f x) ((T:ℝ)/(2*(κ+1))) γ) κ ∂gaussLaw)) := by
  have h := equalCost_limit hD hT (Nat.succ_pos κ) hx hd
  have e : ∫ γ, gridA (modelCost a (f x) ((T:ℝ)/(2*(κ+1))) γ) κ ∂gaussLaw =
      T * (a^2 * ((T:ℝ)/(κ+1:ℕ))^2/12 + f x * (κ+1:ℕ) / T) := by
    simp only [gridA_model]
    rw [integral_add (integrable_const _) ((noiseA_int κ).const_mul (f x)),
      integral_const_mul (f x), noiseA_mean]
    have : (T:ℝ) ≠ 0 := by positivity
    simp
    field_simp
  rw [e]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hJ := floor_lt hx (blocks_pos hT hn)
  unfold equalCost gridA
  rw [integral_finsetSum _ fun i hi => ?_]
  · refine Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun X => ?_)
    exact cost_coarse f X two_pos _ _ _ _ _
  · have := Finset.mem_range.mp hi
    exact cost_int hD hn hJ (by omega) (by omega)

/-- The limit of the mean cost of the better grid. -/
theorem duoCost_limit (hD : Dens f g) (hT : 0 < T) (hx : x ∈ Ico (0:ℝ) 1) {a : ℝ}
    (hd : HasDerivAt f a x) (κ : ℕ) :
    Tendsto (fun n => duoCost f n (blocks T n) ⌊(blocks T n:ℝ)*x⌋₊ κ) atTop
      (𝓝 (duoRisk a (f x) T κ)) := by
  have := hD.prob
  have hk : 0 < 2*(κ+1) := by omega
  let k := 2*(κ+1)
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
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
  let vc (v : EuclideanSpace ℝ (Fin (T*k))) (i j : ℕ) : ℝ := vecCost a (1/k) v (T*i) (T*j)
  let Ψ (v : EuclideanSpace ℝ (Fin (T*k))) : ℝ := duo (vc v) κ
  let G (v : EuclideanSpace ℝ (Fin (T*k))) : ℝ := gridA (vc v) κ
  have hvc (i j : ℕ) : Continuous fun v => vc v i j := vecCost_continuous _ _ _ _
  have hΨ : Continuous Ψ := duo_continuous hvc κ
  have hG : Continuous G := continuous_finsetSum _ fun _ _ => hvc _ _
  have hv0 (v) (i j : ℕ) (h : i < j) : 0 ≤ vc v i j :=
    vecCost_nonneg _ (by positivity) v (Nat.mul_lt_mul_of_pos_left h hT)
  have hΨ0 (v) : 0 ≤ Ψ v := duo_nonneg (hv0 v) κ
  have hΨG (v) : Ψ v ≤ G v := duo_le _ κ
  -- the costs differ from those of the normalized counts by a bias error
  let d (n i j : ℕ) : ℝ := (n:ℝ) * bias f (node (blocks T n) (T*k) (J n) (T*i))
    (node (blocks T n) (T*k) (J n) (T*j)) - a^2 * ((((T*j:ℕ):ℝ) - (T*i:ℕ)) * (1/k))^3 / 12
  have hd0 (i j : ℕ) (hij : i < j) (hj : j ≤ k) : Tendsto (fun n => d n i j) atTop (𝓝 0) := by
    have h1 := (bias_limit hD.cont hT hk hx.1 hd (Nat.mul_lt_mul_of_pos_left hij hT)
      (Nat.mul_le_mul_left T hj)).sub_const (a^2 * ((((T*j:ℕ):ℝ) - (T*i:ℕ)) * (1/k))^3 / 12)
    rwa [sub_self] at h1
  have hc (n : ℕ) (hn : 0 < n) (X : Fin n → ℝ) (i j : ℕ) (hij : i < j) (hj : j ≤ k) :
      blockCost f X (blocks T n) k (J n) i j - vc (ξ n X) i j = d n i j := by
    rw [cost_coarse f X hT]
    exact blockCost_eq hD.cont X hn (blocks_pos hT hn) hm (J n) a (1/k)
      (Nat.mul_lt_mul_of_pos_left hij hT) (Nat.mul_le_mul_left T hj)
  have hA (n : ℕ) (hn : 0 < n) (X : Fin n → ℝ) :
      gridA (blockCost f X (blocks T n) k (J n)) κ - G (ξ n X) = gridA (d n) κ := by
    rw [gridA_sub]; exact gridA_congr (hc n hn X)
  have hC (n : ℕ) (hn : 0 < n) (X : Fin n → ℝ) :
      gridC (blockCost f X (blocks T n) k (J n)) κ - gridC (vc (ξ n X)) κ = gridC (d n) κ := by
    rw [gridC_sub]; exact gridC_congr (hc n hn X)
  have hA0 : Tendsto (fun n => gridA (d n) κ) atTop (𝓝 0) := by
    have h := gridA_tendsto (κ := κ) (c := d) (c' := fun _ _ => 0) hd0
    simpa [gridA] using h
  have hC0 : Tendsto (fun n => gridC (d n) κ) atTop (𝓝 0) := by
    have h := gridC_tendsto (κ := κ) (c := d) (c' := fun _ _ => 0) hd0
    simpa [gridC] using h
  -- the model
  have hmod (γ : ℕ → ℝ) (i j : ℕ) (hij : i < j) (hj : j ≤ k) :
      vc (limitVec (f x) (T*k) γ) i j =
        modelCost a (f x) ((T:ℝ)/(2*(κ+1))) (groupSum T γ) i j := by
    have h := vecCost_limit a (1/k) hb γ (Nat.mul_le_mul_left T hj) (i := T*i)
    refine h.trans ?_
    rw [modelCost_group a (f x) (1/k) hT γ i j hij]
    congr 1
    simp only [k]; push_cast; ring
  have hgr {F : (ℕ → ℝ) → ℝ} (hF : Measurable F) :
      ∫ γ, F (groupSum T γ) ∂gaussLaw = ∫ γ, F γ ∂gaussLaw := by
    conv_rhs => rw [← gaussLaw_group hT]
    rw [integral_map (groupSum_measurable T).aemeasurable hF.aestronglyMeasurable]
  have hmc := modelCost_measurable a (f x) ((T:ℝ)/(2*(κ+1)))
  have hGi (n : ℕ) (hn : 0 < n) : Integrable (fun X => G (ξ n X)) (iidLaw (densLaw f) n) := by
    refine ((gridA_int hD hn (floor_lt hx (blocks_pos hT hn)) κ).sub
      (integrable_const (gridA (d n) κ))).congr (ae_of_all _ fun X => ?_)
    change gridA (blockCost f X (blocks T n) k (J n)) κ - gridA (d n) κ = G (ξ n X)
    rw [← hA n hn X]; ring
  have hGν : Integrable G (ν : Measure _) := by
    change Integrable G (gaussLaw.map _)
    rw [integrable_map_measure hG.aestronglyMeasurable hL.aemeasurable]
    have h : Integrable (fun γ => gridA (modelCost a (f x) ((T:ℝ)/(2*(κ+1))) γ) κ) gaussLaw :=
      integrable_finsetSum _ fun _ _ => modelCost_integrable _ _ _ _ _
    rw [← gaussLaw_group hT] at h
    exact (h.comp_measurable (groupSum_measurable T)).congr
      (ae_of_all _ fun γ => (gridA_congr (hmod γ)).symm)
  have hGe : ∫ v, G v ∂(ν : Measure _) =
      ∫ γ, gridA (modelCost a (f x) ((T:ℝ)/(2*(κ+1))) γ) κ ∂gaussLaw := by
    change ∫ v, G v ∂(gaussLaw.map _) = _
    rw [integral_map hL.aemeasurable hG.aestronglyMeasurable,
      ← hgr (F := fun γ => gridA (modelCost a (f x) ((T:ℝ)/(2*(κ+1))) γ) κ)
        (Finset.measurable_sum _ fun _ _ => hmc _ _)]
    exact integral_congr_ae (ae_of_all _ fun γ => gridA_congr (hmod γ))
  have hΨe : ∫ v, Ψ v ∂(ν : Measure _) = duoRisk a (f x) T κ := by
    change ∫ v, Ψ v ∂(gaussLaw.map _) = _
    rw [integral_map hL.aemeasurable hΨ.aestronglyMeasurable, duoRisk,
      ← hgr (F := fun γ => duo (modelCost a (f x) ((T:ℝ)/(2*(κ+1))) γ) κ)
        (by unfold duo gridA gridC; fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun γ => duo_congr (hmod γ))
  have hGlim : Tendsto (fun n => ∫ X, G (ξ (n+1) X) ∂iidLaw (densLaw f) (n+1)) atTop
      (𝓝 (∫ v, G v ∂(ν : Measure _))) := by
    rw [hGe]
    have h := ((gridA_limit hD hT hx hd κ).sub hA0).comp (tendsto_add_atTop_nat 1)
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    have hi := gridA_int hD n.succ_pos (floor_lt hx (blocks_pos hT n.succ_pos)) κ
    have h1 : ∫ X, G (ξ (n+1) X) ∂iidLaw (densLaw f) (n+1) =
        ∫ X, (gridA (blockCost f X (blocks T (n+1)) k (J (n+1))) κ - gridA (d (n+1)) κ)
          ∂iidLaw (densLaw f) (n+1) :=
      integral_congr_ae (ae_of_all _ fun X => by
        simp only [← hA (n+1) n.succ_pos X]; ring)
    rw [h1, integral_sub hi (integrable_const _)]
    simp
  have hmain := weak_dominated (hμν.comp (tendsto_add_atTop_nat 1)) hΨ hG hΨ0 hΨG
    (fun n => (integrable_map_measure hG.aestronglyMeasurable (hξ (n+1)).aemeasurable).mpr
      (hGi (n+1) n.succ_pos)) hGν
    (fun n => (integral_map (hξ (n+1)).aemeasurable hG.aestronglyMeasurable).le) hGlim
  rw [hΨe] at hmain
  have hmain' := hmain.congr fun n => integral_map (hξ (n+1)).aemeasurable hΨ.aestronglyMeasurable
  have herr : Tendsto (fun n => |gridA (d n) κ| + |gridC (d n) κ|) atTop (𝓝 0) := by
    simpa using hA0.abs.add hC0.abs
  have hdiff (n : ℕ) (hn : 0 < n) :
      ‖duoCost f n (blocks T n) (J n) κ - ∫ X, Ψ (ξ n X) ∂iidLaw (densLaw f) n‖ ≤
        |gridA (d n) κ| + |gridC (d n) κ| := by
    have h1 : Integrable (fun X => Ψ (ξ n X)) (iidLaw (densLaw f) n) :=
      (hGi n hn).mono' (hΨ.measurable.comp (hξ n)).aestronglyMeasurable (ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (hΨ0 _)]; exact hΨG _)
    rw [duoCost, ← integral_sub (duo_int hD hn (floor_lt hx (blocks_pos hT hn)) κ) h1]
    refine (norm_integral_le_of_norm_le_const (C := |gridA (d n) κ| + |gridC (d n) κ|)
      (ae_of_all _ fun X => ?_)).trans_eq (by simp)
    have h := duo_lip (blockCost f X (blocks T n) k (J n)) (vc (ξ n X)) κ
    rw [hC n hn X] at h
    rw [show gridA (blockCost f X (blocks T n) k (J n)) κ - gridA (vc (ξ n X)) κ =
      gridA (d n) κ from hA n hn X] at h
    exact h
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have h3 := (squeeze_zero_norm (fun n => hdiff (n+1) n.succ_pos)
    (herr.comp (tendsto_add_atTop_nat 1))).add hmain'
  rw [zero_add] at h3
  exact h3.congr fun n => sub_add_cancel _ _

theorem duoBlock_limit (hD : Dens f g) (hT : 0 < T)
    (hx : x ∈ Ico (0:ℝ) 1) {a : ℝ} (hd : HasDerivAt f a x) :
    Tendsto (fun n => duoBlock f T n ⌊(blocks T n:ℝ)*x⌋₊) atTop
      (𝓝 (duoModel a (f x) T)) := by
  simp only [duoBlock, duoModel, dite_eq_left hT]
  simpa only [one_mul] using finite_min_limit (c := 1) _ one_pos fun κ _ => by
    simpa only [one_mul] using duoCost_limit hD hT hx hd κ

/-- Average over the blocks. -/
theorem duo_average (hD : Dens f g) (hT : 0 < T) :
    Tendsto (fun n => (∑ J ∈ Finset.range (blocks T n), duoBlock f T n J) / blocks T n) atTop
      (𝓝 (∫ x, duoModel (g x) (f x) T ∂unitVol)) := by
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
  have h := pratt (μ := unitVol)
    (φ := fun n x => duoBlock f T (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊)
    (G := fun n x => oneBin f g (blocks T (n+1)) (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊)
    (φ' := fun x => duoModel (g x) (f x) T) (G' := fun x => (T:ℝ)^3 * g x ^ 2 + f x)
    (fun n => (step_measurable _ _).aestronglyMeasurable) (fun n => step_integrable _ _)
    ((hg.const_mul _).add hf)
    (fun n => ae_of_all _ fun _ => duoBlock_nonneg f hT _ _)
    (fun n => (ae_hasDeriv hD).mono fun x hx =>
      duoBlock_le hD hT n.succ_pos (floor_lt hx.1 (hN n)))
    ((ae_hasDeriv hD).mono fun x hx =>
      (duoBlock_limit hD hT hx.1 hx.2.1).comp (tendsto_add_atTop_nat 1))
    ((ae_hasDeriv hD).mono fun x hx =>
      (oneBin_tendsto hD hT hx.1 hx.2.2).comp (tendsto_add_atTop_nat 1)) (by
      rw [hG]
      simp only [fun n => oneBin_integral hD (hN n) (n+1)]
      exact (((scale_cube_tendsto hT).mul_const _).add_const 1).comp (tendsto_add_atTop_nat 1))
  refine (tendsto_add_atTop_iff_nat 1).mp (h.congr fun n => ?_)
  exact step_integral (duoBlock f T (n+1)) (hN n)

/-- The limit of the total mean cost at a fixed block length T. -/
theorem duo_limit (hD : Dens f g) (hT : 0 < T) :
    Tendsto (fun n => (∑ J ∈ Finset.range (blocks T n), duoBlock f T n J) / (n:ℝ)^(1/3:ℝ))
      atTop (𝓝 ((∫ x, duoModel (g x) (f x) T ∂unitVol) / T)) := by
  have h := (blocks_ratio T).mul (duo_average hD hT)
  rw [one_div_mul_eq_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (blocks T n : ℝ) ≠ 0 := by exact_mod_cast (blocks_pos hT hn).ne'
  field_simp

end OracleCount.Information
