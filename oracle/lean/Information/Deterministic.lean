module

public import Information.Model
public import SharpRisk.UpperBound
public import SharpRisk.MassVar

@[expose] public section

/-! Deterministic block designs. In each block minimize the expected scaled loss
among k equal cells for 1 ≤ k ≤ T². The minimum is outside the sample integral.
The proof follows the domination argument of SharpRisk.average_limit. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.Information
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {T k n J : ℕ} {x : ℝ}

/-- Expected total cost of k equal bins in block J, in units of n times loss. -/
def equalCost (f : ℝ → ℝ) (n N J k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, ∫ X, blockCost f X N k J i (i+1) ∂iidLaw (densLaw f) n

def detBlock (f : ℝ → ℝ) (T n J : ℕ) : ℝ :=
  if h : 0 < T then
    (Finset.range (T^2)).inf' (Finset.nonempty_range_iff.mpr (by positivity))
      (fun j => equalCost f n (blocks T n) J (j+1))
  else 0

theorem detBlock_attained (f : ℝ → ℝ) {T : ℕ} (hT : 0 < T) (n J : ℕ) :
    ∃ k : ℕ, 0 < k ∧ k ≤ T^2 ∧ detBlock f T n J = equalCost f n (blocks T n) J k := by
  rw [detBlock, dite_eq_left hT]
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.range (T^2)) (Finset.nonempty_range_iff.mpr (by positivity))
    (fun j => equalCost f n (blocks T n) J (j+1))
  exact ⟨j+1, Nat.succ_pos _, Finset.mem_range.mp hj, h⟩

theorem detBlock_nonneg (f : ℝ → ℝ) (hT : 0 < T) (n J : ℕ) :
    0 ≤ detBlock f T n J := by
  obtain ⟨k, _, _, hk⟩ := detBlock_attained f hT n J
  rw [hk]
  exact Finset.sum_nonneg fun i _ =>
    integral_nonneg fun X => blockCost_nonneg _ _ _ _ _ (Nat.le_succ i)

theorem detBlock_le (hD : Dens f g) (hT : 0 < T) (hn : 0 < n) (hJ : J < blocks T n) :
    detBlock f T n J ≤ oneBin f g (blocks T n) n J := by
  rw [detBlock, dite_eq_left hT]
  refine (Finset.inf'_le _ (Finset.mem_range.mpr (by positivity : 0 < T^2))).trans ?_
  have hc : equalCost f n (blocks T n) J 1 =
      ∫ X, blockOpt f X (blocks T n) 1 J ∂iidLaw (densLaw f) n := by
    simp [equalCost, blockOpt, opt]
  rw [hc]
  exact integral_blockOpt_le hD hn Nat.one_pos hJ

/-- The binomial correction is essential here, as the upper bound alone
does not give convergence of each expected bin loss. -/
theorem expected_bin (hD : Dens f g) (hn : 0 < n) {l r : ℝ}
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    (∫ X, (n:ℝ) * binLossOf f X l r ∂iidLaw (densLaw f) n) =
    n * bias f l r + ((prim f r - prim f l) / (r-l)) * (1-(prim f r - prim f l)) := by
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw := sub_pos.mpr hlr
  have hi := (hD.mass_var hn hl hlr.le hr).1
  simp_rw [binLossOf_bias hD.cont _ hlr]
  rw [integral_const_mul, integral_add (integrable_const _) (hi.div_const _), integral_const,
    integral_div, mass_var_eq hD hn hl hlr.le hr, probReal_univ, one_smul]
  field_simp

private theorem node_refine (hT : 0 < T) (N J k i : ℕ) :
    node N (T*k) J (T*i) = node N k J i := by
  have : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  simp only [node, Nat.cast_mul]
  rw [show (N : ℝ) * (T * (k:ℝ)) = T * ((N:ℝ)*k) by ring, mul_div_mul_left _ _ this]

/-- Convergence at an arbitrary differentiability point for a prescribed
single bin of an equal subdivision of its block. -/
theorem expected_cell_limit (hD : Dens f g) (hT : 0 < T) (hk : 0 < k)
    (hx : x ∈ Ico (0:ℝ) 1) {a : ℝ} (hd : HasDerivAt f a x) {i : ℕ} (hi : i < k) :
    Tendsto (fun n => ∫ X, blockCost f X (blocks T n) k ⌊(blocks T n:ℝ)*x⌋₊ i (i+1)
      ∂iidLaw (densLaw f) n) atTop (𝓝 (a^2 * ((T:ℝ)/k)^3 / 12 + f x)) := by
  let J (n : ℕ) := ⌊(blocks T n:ℝ)*x⌋₊
  let z (i n : ℕ) := node (blocks T n) k (J n) i
  have hb := bias_limit hD.cont hT hk hx.1 hd (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self i) hT)
    (Nat.mul_le_mul_left T (show i+1 ≤ k from hi))
  simp only [node_refine hT, Nat.cast_mul, Nat.cast_succ] at hb
  rw [show ((T:ℝ) * (i+1:ℝ) - T*i) * (1/k) = (T:ℝ)/k by ring] at hb
  have hz (j : ℕ) (hj : j ≤ k) : Tendsto (z j) atTop (𝓝 x) :=
    block_point_tendsto hT hx.1 (Eventually.of_forall fun n =>
      ⟨node_ge_first _ _ _ _, node_le_last hk hj _ _⟩)
  have hl := hz i hi.le
  have hr := hz (i+1) hi
  have hv := mean_tendsto hD.cont (l := z i) (r := z (i+1)) (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact node_strict (blocks_pos hT hn) hk _ (Nat.lt_succ_self i)) hl hr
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
    (node_strict hN hk _ (Nat.lt_succ_self i)) (node_le_one hJ hk hi)).symm

theorem equalCost_limit (hD : Dens f g) (hT : 0 < T) (hk : 0 < k)
    (hx : x ∈ Ico (0:ℝ) 1) {a : ℝ} (hd : HasDerivAt f a x) :
    Tendsto (fun n => equalCost f n (blocks T n) ⌊(blocks T n:ℝ)*x⌋₊ k) atTop
      (𝓝 (T * (a^2 * ((T:ℝ)/k)^2/12 + f x * k / T))) := by
  have hs := tendsto_finsetSum (Finset.range k) (fun i hi =>
    expected_cell_limit hD hT hk hx hd (Finset.mem_range.mp hi))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  unfold equalCost
  convert hs using 2
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  field_simp

private theorem finite_min_limit {s : Finset ℕ} (hs : s.Nonempty)
    {u : ℕ → ℕ → ℝ} {v : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ j ∈ s, Tendsto (fun n => u n j) atTop (𝓝 (c*v j))) :
    Tendsto (fun n => s.inf' hs (u n)) atTop (𝓝 (c * s.inf' hs v)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have ht : ∀ᶠ n in atTop, ∀ j ∈ s, a < u n j := by
      refine (eventually_all_finset s).mpr fun j hj => (h j hj).eventually (lt_mem_nhds ?_)
      exact ha.trans_le (mul_le_mul_of_nonneg_left (Finset.inf'_le v hj) hc.le)
    filter_upwards [ht] with n hn
    obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_inf' hs (u n)
    exact (hn j hj).trans_eq he.symm
  intro a ha
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_inf' hs v
  rw [he] at ha
  filter_upwards [(h j hj).eventually (gt_mem_nhds ha)] with n hn
  exact (Finset.inf'_le (u n) hj).trans_lt hn

theorem detBlock_limit (hD : Dens f g) (hT : 0 < T)
    (hx : x ∈ Ico (0:ℝ) 1) {a : ℝ} (hd : HasDerivAt f a x) :
    Tendsto (fun n => detBlock f T n ⌊(blocks T n:ℝ)*x⌋₊) atTop
      (𝓝 ((T:ℝ) * modelFixed a (f x) T)) := by
  simp only [detBlock, modelFixed, dite_eq_left hT]
  refine finite_min_limit _ (by positivity) ?_
  intro j _
  simpa only [Nat.cast_add, Nat.cast_one] using
    equalCost_limit hD hT (show 0 < j+1 from Nat.succ_pos _) hx hd

/-- Average over the blocks first, before rescaling from block count to n^(1/3). -/
theorem deterministic_average (hD : Dens f g) (hT : 0 < T) :
    Tendsto (fun n => (∑ J ∈ Finset.range (blocks T n), detBlock f T n J) / blocks T n) atTop
      (𝓝 ((T:ℝ) * ∫ x, modelFixed (g x) (f x) T ∂unitVol)) := by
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
    (φ := fun n x => detBlock f T (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊)
    (G := fun n x => oneBin f g (blocks T (n+1)) (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊)
    (φ' := fun x => (T:ℝ) * modelFixed (g x) (f x) T) (G' := fun x => (T:ℝ)^3 * g x ^ 2 + f x)
    (fun n => (step_measurable _ _).aestronglyMeasurable) (fun n => step_integrable _ _)
    ((hg.const_mul _).add hf)
    (fun n => ae_of_all _ fun _ => detBlock_nonneg f hT _ _)
    (fun n => (ae_hasDeriv hD).mono fun x hx =>
      detBlock_le hD hT n.succ_pos (floor_lt hx.1 (hN n)))
    ((ae_hasDeriv hD).mono fun x hx =>
      (detBlock_limit hD hT hx.1 hx.2.1).comp (tendsto_add_atTop_nat 1))
    ((ae_hasDeriv hD).mono fun x hx =>
      (oneBin_tendsto hD hT hx.1 hx.2.2).comp (tendsto_add_atTop_nat 1)) (by
      rw [hG]
      simp only [fun n => oneBin_integral hD (hN n) (n+1)]
      exact (((scale_cube_tendsto hT).mul_const _).add_const 1).comp (tendsto_add_atTop_nat 1))
  rw [integral_const_mul] at h
  refine (tendsto_add_atTop_iff_nat 1).mp (h.congr fun n => ?_)
  exact step_integral (detBlock f T (n+1)) (hN n)

/-- The deterministic risk limit at fixed natural block length T. -/
theorem deterministic_limit (hD : Dens f g) {T : ℕ} (hT : 0 < T) :
    Tendsto (fun n => (∑ J ∈ Finset.range (blocks T n), detBlock f T n J) / (n:ℝ)^(1/3:ℝ))
      atTop (𝓝 (∫ x, modelFixed (g x) (f x) T ∂unitVol)) := by
  have h := (blocks_ratio T).mul (deterministic_average hD hT)
  have hT' : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [← mul_assoc, one_div_mul_cancel hT', one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (blocks T n : ℝ) ≠ 0 := by exact_mod_cast (blocks_pos hT hn).ne'
  field_simp

end OracleCount.Information
