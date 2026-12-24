module

public import Information.DuoLimit
public import Information.DuoMenu
import Mathlib.Tactic

@[expose] public section

/-! # Finite families of partitions of a block, and their limiting cost

A route is a chain of mesh cells from u to v, recorded by its additive cost as a function
of the costs of the cells. `routeCost_limit`: the mean cost of the best of finitely many routes
converges to that of the Gaussian model. This generalizes `DuoLimit` from two routes. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.Information
open GeneralPilot SharpRisk

abbrev CostFun := (ℕ → ℕ → ℝ) → ℝ

inductive Route (u : ℕ) : ℕ → CostFun → Prop
  | nil : Route u u (fun _ => 0)
  | snoc {v w : ℕ} {F : CostFun} : Route u v F → v < w → Route u w (fun c => F c + c v w)

namespace Route
variable {u v w : ℕ} {F G : CostFun}

theorem le (h : Route u v F) : u ≤ v := by
  induction h with
  | nil => exact le_rfl
  | snoc _ h ih => omega

theorem single (h : u < v) : Route u v (fun c => c u v) := by
  have := (Route.nil (u := u)).snoc h
  simpa using this

theorem append (h : Route u v F) (h' : Route v w G) : Route u w (fun c => F c + G c) := by
  induction h' with
  | nil => simpa using h
  | snoc _ hh ih => simpa only [add_assoc] using ih.snoc hh

theorem nonneg (h : Route u v F) {c : ℕ → ℕ → ℝ} (hc : ∀ i j, i < j → 0 ≤ c i j) : 0 ≤ F c := by
  induction h with
  | nil => exact le_rfl
  | snoc _ hh ih => exact add_nonneg ih (hc _ _ hh)

theorem congr (h : Route u v F) {c c' : ℕ → ℕ → ℝ}
    (hc : ∀ i j, i < j → j ≤ v → c i j = c' i j) : F c = F c' := by
  induction h with
  | nil => rfl
  | snoc _ hh ih =>
    dsimp only
    rw [ih fun i j a b => hc i j a (by omega), hc _ _ hh le_rfl]

theorem sub (h : Route u v F) (c c' : ℕ → ℕ → ℝ) :
    F c - F c' = F (fun i j => c i j - c' i j) := by
  induction h with
  | nil => simp
  | snoc _ hh ih => dsimp only; rw [← ih]; ring

theorem zero (h : Route u v F) : F (fun _ _ => 0) = 0 := by
  have := h.sub (fun _ _ => 0) (fun _ _ => 0)
  simpa using this.symm

theorem tendsto (h : Route u v F) {c : ℕ → ℕ → ℕ → ℝ} {c' : ℕ → ℕ → ℝ}
    (hc : ∀ i j, i < j → j ≤ v → Tendsto (fun n => c n i j) atTop (𝓝 (c' i j))) :
    Tendsto (fun n => F (c n)) atTop (𝓝 (F c')) := by
  induction h with
  | nil => exact tendsto_const_nhds
  | snoc _ hh ih => exact (ih fun i j a b => hc i j a (by omega)).add (hc _ _ hh le_rfl)

theorem integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (h : Route u v F)
    {c : Ω → ℕ → ℕ → ℝ} (hc : ∀ i j, i < j → j ≤ v → Integrable (fun ω => c ω i j) μ) :
    Integrable (fun ω => F (c ω)) μ ∧
      ∫ ω, F (c ω) ∂μ = F (fun i j => ∫ ω, c ω i j ∂μ) := by
  induction h with
  | nil => exact ⟨integrable_zero _ _ _, by simp⟩
  | snoc _ hh ih =>
    obtain ⟨i1,e1⟩ := ih fun i j a b => hc i j a (by omega)
    exact ⟨i1.fun_add (hc _ _ hh le_rfl), by rw [integral_add i1 (hc _ _ hh le_rfl), e1]⟩

theorem continuous {E : Type*} [TopologicalSpace E] (h : Route u v F) {c : E → ℕ → ℕ → ℝ}
    (hc : ∀ i j, Continuous fun x => c x i j) : Continuous fun x => F (c x) := by
  induction h with
  | nil => exact continuous_const
  | snoc _ hh ih => exact ih.add (hc _ _)

theorem measurable {E : Type*} [MeasurableSpace E] (h : Route u v F) {c : E → ℕ → ℕ → ℝ}
    (hc : ∀ i j, Measurable fun x => c x i j) : Measurable fun x => F (c x) := by
  induction h with
  | nil => exact measurable_const
  | snoc _ hh ih => exact ih.add (hc _ _)

theorem patch (h : Route u v F) (f : ℝ → ℝ) (n : ℕ) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (J : ℕ) :
    ∃ C, Patch (fun _ => True) (node N M J u) (node N M J v) C ∧
      ∀ X : Fin n → ℝ, n * lossOf f X C = F (blockCost f X N M J) := by
  induction h with
  | nil => exact ⟨∅, patch_empty _, fun _ => by simp [lossOf]⟩
  | snoc hr hh ih =>
    obtain ⟨C,hC,hc⟩ := ih
    have hlt := node_strict hN hM J hh
    have hs := Patch.singleton (allowed := fun _ => True) hlt trivial trivial
    refine ⟨_,hC.append hs (node_mono N M J hr.le) hlt.le,fun X => ?_⟩
    rw [hC.lossOf_append hs, mul_add, hc, lossOf, Finset.sum_singleton]
    rfl

end Route

/-- Cost of the best of ν+1 candidates. -/
def bestCost {ν : ℕ} (F : Fin (ν+1) → CostFun) (c : ℕ → ℕ → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => F i c

section best
variable {ν k : ℕ} {F : Fin (ν+1) → CostFun}

theorem bestCost_le (F : Fin (ν+1) → CostFun) (c : ℕ → ℕ → ℝ) (i : Fin (ν+1)) :
    bestCost F c ≤ F i c := Finset.inf'_le _ (Finset.mem_univ i)

theorem bestCost_nonneg (hF : ∀ i, Route 0 k (F i)) {c : ℕ → ℕ → ℝ}
    (hc : ∀ i j, i < j → 0 ≤ c i j) : 0 ≤ bestCost F c :=
  Finset.le_inf' _ _ fun i _ => (hF i).nonneg hc

theorem bestCost_congr (hF : ∀ i, Route 0 k (F i)) {c c' : ℕ → ℕ → ℝ}
    (hc : ∀ i j, i < j → j ≤ k → c i j = c' i j) : bestCost F c = bestCost F c' :=
  Finset.inf'_congr _ rfl fun i _ => (hF i).congr hc

theorem bestCost_lip (F : Fin (ν+1) → CostFun) (c c' : ℕ → ℕ → ℝ) :
    |bestCost F c - bestCost F c'| ≤ ∑ i, |F i c - F i c'| := by
  have key (c c' : ℕ → ℕ → ℝ) : bestCost F c - bestCost F c' ≤ ∑ i, |F i c - F i c'| := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (ν+1)))
      (fun i => F i c')
    have h1 := bestCost_le F c i
    have h2 := Finset.single_le_sum (f := fun i => |F i c - F i c'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h3 := le_abs_self (F i c - F i c')
    unfold bestCost at *
    linarith
  refine abs_sub_le_iff.mpr ⟨key c c', ?_⟩
  simpa only [abs_sub_comm] using key c' c

theorem bestCost_continuous {E : Type*} [TopologicalSpace E] (hF : ∀ i, Route 0 k (F i))
    {c : E → ℕ → ℕ → ℝ} (hc : ∀ i j, Continuous fun x => c x i j) :
    Continuous fun x => bestCost F (c x) :=
  Continuous.finset_inf'_apply _ fun i _ => (hF i).continuous hc

theorem bestCost_measurable {E : Type*} [MeasurableSpace E] (hF : ∀ i, Route 0 k (F i))
    {c : E → ℕ → ℕ → ℝ} (hc : ∀ i j, Measurable fun x => c x i j) :
    Measurable fun x => bestCost F (c x) := by
  have hm : Measurable c := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => hc i j
  exact (bestCost_continuous (E := ℕ → ℕ → ℝ) (c := fun c => c) hF
    (fun i j => by fun_prop)).measurable.comp hm

theorem bestCost_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hF : ∀ i, Route 0 k (F i)) {c : Ω → ℕ → ℕ → ℝ}
    (hc : ∀ i j, i < j → j ≤ k → Integrable (fun ω => c ω i j) μ) :
    Integrable (fun ω => bestCost F (c ω)) μ := by
  have : (fun ω => bestCost F (c ω)) =
      Finset.univ.inf' Finset.univ_nonempty fun i ω => F i (c ω) := by
    ext ω; simp [bestCost, Finset.inf'_apply]
  rw [this]
  exact Finset.inf'_induction (p := fun h => Integrable h μ) _ _ (fun _ h1 _ h2 => h1.inf h2)
    fun i _ => ((hF i).integrable hc).1

end best

/-! ### The limit -/
variable {f g : ℝ → ℝ} {T k n J ν : ℕ} {x : ℝ} {F : Fin (ν+1) → CostFun}

theorem expected_cell (hD : Dens f g) (hT : 0 < T) (hk : 0 < k)
    (hx : x ∈ Ico (0:ℝ) 1) {a : ℝ} (hd : HasDerivAt f a x) {i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    Tendsto (fun n => ∫ X, blockCost f X (blocks T n) k ⌊(blocks T n:ℝ)*x⌋₊ i j
      ∂iidLaw (densLaw f) n) atTop (𝓝 (a^2 * (((j:ℝ)-i)*((T:ℝ)/k))^3 / 12 + f x)) := by
  let J (n : ℕ) := ⌊(blocks T n:ℝ)*x⌋₊
  let z (i n : ℕ) := node (blocks T n) k (J n) i
  have hb := bias_limit hD.cont hT hk hx.1 hd (Nat.mul_lt_mul_of_pos_left hij hT)
    (Nat.mul_le_mul_left T hj)
  simp only [node_refine hT, Nat.cast_mul] at hb
  rw [show ((T:ℝ) * (j:ℝ) - T*i) * (1/k) = ((j:ℝ)-i)*((T:ℝ)/k) by ring] at hb
  have hz (j : ℕ) (hj : j ≤ k) : Tendsto (z j) atTop (𝓝 x) :=
    block_point_tendsto hT hx.1 (Eventually.of_forall fun n =>
      ⟨node_ge_first _ _ _ _, node_le_last hk hj _ _⟩)
  have hl := hz i (by omega)
  have hr := hz j hj
  have hv := mean_tendsto hD.cont (l := z i) (r := z j) (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact node_strict (blocks_pos hT hn) hk _ hij) hl hr
  have hpc := (prim_cont hD.cont).tendsto x
  have hp := (hpc.comp hr).sub (hpc.comp hl)
  rw [sub_self] at hp
  have hs := hb.add (hv.mul (hp.const_sub 1))
  rw [sub_zero, mul_one] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hN := blocks_pos hT hn
  have hJ := floor_lt hx hN
  exact (expected_bin hD hn (node_nonneg _ k _ i)
    (node_strict hN hk _ hij) (node_le_one hJ hk hj)).symm

theorem modelCost_mean (a b δ : ℝ) {i j : ℕ} (h : i < j) :
    ∫ γ, modelCost a b δ γ i j ∂gaussLaw = a^2 * (((j:ℝ)-i)*δ)^3 / 12 + b := by
  unfold modelCost
  have hi := (gaussLaw_sum_sq_integrable (Finset.Ico i j))
  have hh : (0:ℝ) < (j:ℝ)-i := sub_pos.mpr (Nat.cast_lt.mpr h)
  rw [integral_add (integrable_const _) ((hi.const_mul b).div_const _),
    integral_div ((j:ℝ)-i) (fun g : ℕ → ℝ => b * (∑ l ∈ Finset.Ico i j, g l)^2),
    integral_const_mul b, gaussLaw_sum_sq, Nat.card_Ico, Nat.cast_sub h.le, integral_const,
    probReal_univ, one_smul]
  field_simp

/-- Mean cost of the best route on block J, in units of n times loss. -/
def routeCost (f : ℝ → ℝ) (n N J k : ℕ) (F : Fin (ν+1) → CostFun) : ℝ :=
  ∫ X, bestCost F (blockCost f X N k J) ∂iidLaw (densLaw f) n

def routeRisk (a b : ℝ) (T k : ℕ) (F : Fin (ν+1) → CostFun) : ℝ :=
  ∫ γ, bestCost F (modelCost a b ((T:ℝ)/k) γ) ∂gaussLaw

theorem route_mean_limit (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (hx : x ∈ Ico (0:ℝ) 1) {a : ℝ}
    (hd : HasDerivAt f a x) {G : CostFun} (hG : Route 0 k G) :
    Tendsto (fun n => ∫ X, G (blockCost f X (blocks T n) k ⌊(blocks T n:ℝ)*x⌋₊)
      ∂iidLaw (densLaw f) n) atTop
      (𝓝 (∫ γ, G (modelCost a (f x) ((T:ℝ)/k) γ) ∂gaussLaw)) := by
  rw [(hG.integrable fun i j _ _ => modelCost_integrable _ _ _ _ _).2]
  have h := hG.tendsto (c := fun n i j => ∫ X, blockCost f X (blocks T n) k
    ⌊(blocks T n:ℝ)*x⌋₊ i j ∂iidLaw (densLaw f) n)
    (c' := fun i j => ∫ γ, modelCost a (f x) ((T:ℝ)/k) γ i j ∂gaussLaw) fun i j hij hj => by
      rw [modelCost_mean _ _ _ hij]; exact expected_cell hD hT hk hx hd hij hj
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hJ := floor_lt hx (blocks_pos hT hn)
  exact (hG.integrable fun i j hij hj => cost_int hD hn hJ hij hj).2.symm

/-- The limit of the mean cost of the best route. -/
theorem routeCost_limit (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) (hx : x ∈ Ico (0:ℝ) 1) {a : ℝ}
    (hd : HasDerivAt f a x) (hF : ∀ i, Route 0 k (F i)) :
    Tendsto (fun n => routeCost f n (blocks T n) ⌊(blocks T n:ℝ)*x⌋₊ k F) atTop
      (𝓝 (routeRisk a (f x) T k F)) := by
  have := hD.prob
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
  let Ψ (v : EuclideanSpace ℝ (Fin (T*k))) : ℝ := bestCost F (vc v)
  let G (v : EuclideanSpace ℝ (Fin (T*k))) : ℝ := F 0 (vc v)
  have hvc (i j : ℕ) : Continuous fun v => vc v i j := vecCost_continuous _ _ _ _
  have hΨ : Continuous Ψ := bestCost_continuous hF hvc
  have hG : Continuous G := (hF 0).continuous hvc
  have hv0 (v) (i j : ℕ) (h : i < j) : 0 ≤ vc v i j :=
    vecCost_nonneg _ (by positivity) v (Nat.mul_lt_mul_of_pos_left h hT)
  have hΨ0 (v) : 0 ≤ Ψ v := bestCost_nonneg hF (hv0 v)
  have hΨG (v) : Ψ v ≤ G v := bestCost_le _ _ 0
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
  have hA (n : ℕ) (hn : 0 < n) (X : Fin n → ℝ) (l) :
      F l (blockCost f X (blocks T n) k (J n)) - F l (vc (ξ n X)) = F l (d n) := by
    rw [(hF l).sub]; exact (hF l).congr (hc n hn X)
  have hA0 (l) : Tendsto (fun n => F l (d n)) atTop (𝓝 0) := by
    have h := (hF l).tendsto (c := d) (c' := fun _ _ => 0) hd0
    rwa [(hF l).zero] at h
  have hmod (γ : ℕ → ℝ) (i j : ℕ) (hij : i < j) (hj : j ≤ k) :
      vc (limitVec (f x) (T*k) γ) i j =
        modelCost a (f x) ((T:ℝ)/k) (groupSum T γ) i j := by
    have h := vecCost_limit a (1/k) hb γ (Nat.mul_le_mul_left T hj) (i := T*i)
    refine h.trans ?_
    rw [modelCost_group a (f x) (1/k) hT γ i j hij]
    congr 1
    ring
  have hgr {F : (ℕ → ℝ) → ℝ} (hF : Measurable F) :
      ∫ γ, F (groupSum T γ) ∂gaussLaw = ∫ γ, F γ ∂gaussLaw := by
    conv_rhs => rw [← gaussLaw_group hT]
    rw [integral_map (groupSum_measurable T).aemeasurable hF.aestronglyMeasurable]
  have hmc := modelCost_measurable a (f x) ((T:ℝ)/k)
  have hbi (n : ℕ) (hn : 0 < n) (i j : ℕ) (hij : i < j) (hj : j ≤ k) :=
    cost_int hD hn (floor_lt hx (blocks_pos hT hn)) hij hj
  have hGi (n : ℕ) (hn : 0 < n) : Integrable (fun X => G (ξ n X)) (iidLaw (densLaw f) n) := by
    refine (((hF 0).integrable (hbi n hn)).1.sub
      (integrable_const (F 0 (d n)))).congr (ae_of_all _ fun X => ?_)
    change F 0 (blockCost f X (blocks T n) k (J n)) - F 0 (d n) = G (ξ n X)
    rw [← hA n hn X]; ring
  have hGν : Integrable G (ν : Measure _) := by
    change Integrable G (gaussLaw.map _)
    rw [integrable_map_measure hG.aestronglyMeasurable hL.aemeasurable]
    have h := ((hF 0).integrable (μ := gaussLaw) (c := modelCost a (f x) ((T:ℝ)/k))
      fun i j _ _ => modelCost_integrable _ _ _ _ _).1
    rw [← gaussLaw_group hT] at h
    exact (h.comp_measurable (groupSum_measurable T)).congr
      (ae_of_all _ fun γ => ((hF 0).congr (hmod γ)).symm)
  have hGe : ∫ v, G v ∂(ν : Measure _) = ∫ γ, F 0 (modelCost a (f x) ((T:ℝ)/k) γ) ∂gaussLaw := by
    change ∫ v, G v ∂(gaussLaw.map _) = _
    rw [integral_map hL.aemeasurable hG.aestronglyMeasurable,
      ← hgr (F := fun γ => F 0 (modelCost a (f x) ((T:ℝ)/k) γ)) ((hF 0).measurable hmc)]
    exact integral_congr_ae (ae_of_all _ fun γ => (hF 0).congr (hmod γ))
  have hΨe : ∫ v, Ψ v ∂(ν : Measure _) = routeRisk a (f x) T k F := by
    change ∫ v, Ψ v ∂(gaussLaw.map _) = _
    rw [integral_map hL.aemeasurable hΨ.aestronglyMeasurable, routeRisk,
      ← hgr (F := fun γ => bestCost F (modelCost a (f x) ((T:ℝ)/k) γ))
        (bestCost_measurable hF hmc)]
    exact integral_congr_ae (ae_of_all _ fun γ => bestCost_congr hF (hmod γ))
  have hGlim : Tendsto (fun n => ∫ X, G (ξ (n+1) X) ∂iidLaw (densLaw f) (n+1)) atTop
      (𝓝 (∫ v, G v ∂(ν : Measure _))) := by
    rw [hGe]
    have h := ((route_mean_limit hD hT hk hx hd (hF 0)).sub (hA0 0)).comp (tendsto_add_atTop_nat 1)
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    have hi := ((hF 0).integrable (hbi (n+1) n.succ_pos)).1
    have h1 : ∫ X, G (ξ (n+1) X) ∂iidLaw (densLaw f) (n+1) =
        ∫ X, (F 0 (blockCost f X (blocks T (n+1)) k (J (n+1))) - F 0 (d (n+1)))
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
  have herr : Tendsto (fun n => ∑ l, |F l (d n)|) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin _)) fun l _ => (hA0 l).abs
    simpa using this
  have hdiff (n : ℕ) (hn : 0 < n) :
      ‖routeCost f n (blocks T n) (J n) k F - ∫ X, Ψ (ξ n X) ∂iidLaw (densLaw f) n‖ ≤
        ∑ l, |F l (d n)| := by
    have h1 : Integrable (fun X => Ψ (ξ n X)) (iidLaw (densLaw f) n) :=
      (hGi n hn).mono' (hΨ.measurable.comp (hξ n)).aestronglyMeasurable (ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (hΨ0 _)]; exact hΨG _)
    rw [routeCost, ← integral_sub (bestCost_integrable hF (hbi n hn)) h1]
    refine (norm_integral_le_of_norm_le_const (C := ∑ l, |F l (d n)|)
      (ae_of_all _ fun X => ?_)).trans_eq (by simp)
    have h := bestCost_lip F (blockCost f X (blocks T n) k (J n)) (vc (ξ n X))
    simp only [hA n hn X] at h
    exact h
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have h3 := (squeeze_zero_norm (fun n => hdiff (n+1) n.succ_pos)
    (herr.comp (tendsto_add_atTop_nat 1))).add hmain'
  rw [zero_add] at h3
  exact h3.congr fun n => sub_add_cancel _ _

theorem routeCost_nonneg (f : ℝ → ℝ) (n N J : ℕ) (hF : ∀ i, Route 0 k (F i)) :
    0 ≤ routeCost f n N J k F :=
  integral_nonneg fun X => bestCost_nonneg hF fun _ _ h => blockCost_nonneg f X N _ J h.le

theorem routeRisk_nonneg (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (hF : ∀ i, Route 0 k (F i)) :
    0 ≤ routeRisk a b T k F :=
  integral_nonneg fun γ => bestCost_nonneg hF fun _ _ h => modelCost_nonneg hb (by positivity) γ h

/-- The menu of one block. -/
theorem route_menu (f : ℝ → ℝ) (n : ℕ) {N : ℕ} (hN : 0 < N) (hk : 0 < k) (J : ℕ)
    (hF : ∀ i, Route 0 k (F i)) :
    ∃ L : Finset Bins,
      (∀ C ∈ L, Patch (fun _ => True) ((J:ℝ)/N) (((J:ℝ)+1)/N) C) ∧
      L.card ≤ ν+1 ∧
      ∀ X : Fin n → ℝ, ∃ C ∈ L, n * lossOf f X C = bestCost F (blockCost f X N k J) := by
  classical
  choose C hC hc using fun i => (hF i).patch f n hN hk J
  refine ⟨Finset.univ.image C, ?_, Finset.card_image_le.trans_eq (by simp), fun X => ?_⟩
  · intro B hB
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hB
    have := hC i
    rwa [node_first, node_end N J hk] at this
  · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (ν+1)))
      (fun i => F i (blockCost f X N k J))
    exact ⟨C i, Finset.mem_image_of_mem _ (Finset.mem_univ i), (hc i X).trans hi.symm⟩

end OracleCount.Information
