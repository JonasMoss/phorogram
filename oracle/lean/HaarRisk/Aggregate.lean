module
public import HaarRisk.Cell
public import HaarRisk.PairMenu
public import HaarRisk.Optimize
public import HaarRisk.PairLimit
public import Information.Mix
import Mathlib.Tactic

/-! Integrate the joint cell limit over the density. The macroblock
argument follows Information.Deterministic, with an oracle choice of the
subdivision count made before sampling and the cut chosen after sampling. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk.Adaptive
open Information GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {T k n J : ℕ} {x : ℝ}

def bestBlock (f : ℝ → ℝ) (T n J : ℕ) : ℝ :=
  if h : 0 < T then
    (Finset.range (T^2)).inf' (Finset.nonempty_range_iff.mpr (by positivity))
      (fun j => pairCost f n (blocks T n) J (j+1))
  else 0

theorem bestBlock_attained (f : ℝ → ℝ) {T : ℕ} (hT : 0 < T) (n J : ℕ) :
    ∃ k : ℕ, 0 < k ∧ k ≤ T^2 ∧ bestBlock f T n J = pairCost f n (blocks T n) J k := by
  rw [bestBlock, dite_eq_left hT]
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.range (T^2)) (Finset.nonempty_range_iff.mpr (by positivity))
    (fun j => pairCost f n (blocks T n) J (j+1))
  exact ⟨j+1, Nat.succ_pos _, Finset.mem_range.mp hj, h⟩


theorem bestBlock_nonneg (f : ℝ → ℝ) (hT : 0 < T) (n J : ℕ) :
    0 ≤ bestBlock f T n J := by
  obtain ⟨k, _, _, hk⟩ := bestBlock_attained f hT n J
  rw [hk]
  refine Finset.sum_nonneg fun i _ => integral_nonneg fun X => ?_
  have hw := node_mono (blocks T n) k J (Nat.le_succ i)
  unfold pairBlock blockLoss cutLoss
  dsimp only
  apply mul_nonneg (Nat.cast_nonneg _)
  apply le_min (OracleCount.binLossOf_nonneg hw)
  apply le_min <;> apply add_nonneg <;> apply OracleCount.binLossOf_nonneg <;> linarith

theorem bestBlock_le (hD : Dens f g) (hT : 0 < T) (hn : 0 < n) (hJ : J < blocks T n) :
    bestBlock f T n J ≤ oneBin f g (blocks T n) n J := by
  rw [bestBlock, dite_eq_left hT]
  refine (Finset.inf'_le _ (Finset.mem_range.mpr (by positivity : 0 < T^2))).trans ?_
  apply le_trans _ (integral_blockOpt_le hD hn Nat.one_pos hJ)
  simp [pairCost,blockOpt,opt]
  have hN := blocks_pos hT hn
  refine integral_mono (pairBlock_integrable hD hn hN one_pos hJ one_pos)
    ((integrable_binLossOf hD hn (node_nonneg _ _ _ _) (node_strict hN one_pos J one_pos)
      (node_le_one hJ one_pos le_rfl)).const_mul _) ?_
  exact fun X => mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)

theorem pairCost_limit (hD : Dens f g) (hT : 0 < T) (hk : 0 < k)
    (hx : x ∈ Ico (0:ℝ) 1) {a : ℝ} (hd : HasDerivAt f a x) :
    Tendsto (fun n => pairCost f n (blocks T n) ⌊(blocks T n:ℝ)*x⌋₊ k) atTop
      (𝓝 (T * cost a (f x) ((T:ℝ)/k))) := by
  have hs := tendsto_finsetSum (Finset.range k) (fun i hi =>
    cell_limit_of_pair hD hT hk hx hd (Finset.mem_range.mp hi)
      (fun hb hl hr ht hw hH => pair_limit hD hb hl hr ht hw hH))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)] at hs
  exact hs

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

theorem bestBlock_limit (hD : Dens f g) (hT : 0 < T)
    (hx : x ∈ Ico (0:ℝ) 1) {a : ℝ} (hd : HasDerivAt f a x) :
    Tendsto (fun n => bestBlock f T n ⌊(blocks T n:ℝ)*x⌋₊) atTop
      (𝓝 ((T:ℝ) * model a (f x) T)) := by
  simp only [bestBlock, model, dite_eq_left hT]
  refine finite_min_limit _ (by positivity) ?_
  intro j _
  simpa only [Nat.cast_add, Nat.cast_one] using
    pairCost_limit hD hT (show 0 < j+1 from Nat.succ_pos _) hx hd

/-- Average over the blocks first, before rescaling from block count to n^(1/3). -/
theorem pair_average (hD : Dens f g) (hT : 0 < T) :
    Tendsto (fun n => (∑ J ∈ Finset.range (blocks T n), bestBlock f T n J) / blocks T n) atTop
      (𝓝 ((T:ℝ) * ∫ x, model (g x) (f x) T ∂unitVol)) := by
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
    (φ := fun n x => bestBlock f T (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊)
    (G := fun n x => oneBin f g (blocks T (n+1)) (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊)
    (φ' := fun x => (T:ℝ) * model (g x) (f x) T) (G' := fun x => (T:ℝ)^3 * g x ^ 2 + f x)
    (fun n => (step_measurable _ _).aestronglyMeasurable) (fun n => step_integrable _ _)
    ((hg.const_mul _).add hf)
    (fun n => ae_of_all _ fun _ => bestBlock_nonneg f hT _ _)
    (fun n => (ae_hasDeriv hD).mono fun x hx =>
      bestBlock_le hD hT n.succ_pos (floor_lt hx.1 (hN n)))
    ((ae_hasDeriv hD).mono fun x hx =>
      (bestBlock_limit hD hT hx.1 hx.2.1).comp (tendsto_add_atTop_nat 1))
    ((ae_hasDeriv hD).mono fun x hx =>
      (oneBin_tendsto hD hT hx.1 hx.2.2).comp (tendsto_add_atTop_nat 1)) (by
      rw [hG]
      simp only [fun n => oneBin_integral hD (hN n) (n+1)]
      exact (((scale_cube_tendsto hT).mul_const _).add_const 1).comp (tendsto_add_atTop_nat 1))
  rw [integral_const_mul] at h
  refine (tendsto_add_atTop_iff_nat 1).mp (h.congr fun n => ?_)
  exact step_integral (bestBlock f T (n+1)) (hN n)

/-- The adaptive risk limit at fixed natural block length T. -/
theorem pair_total_limit (hD : Dens f g) {T : ℕ} (hT : 0 < T) :
    Tendsto (fun n => (∑ J ∈ Finset.range (blocks T n), bestBlock f T n J) / (n:ℝ)^(1/3:ℝ))
      atTop (𝓝 (∫ x, model (g x) (f x) T ∂unitVol)) := by
  have h := (blocks_ratio T).mul (pair_average hD hT)
  have hT' : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [← mul_assoc, one_div_mul_cancel hT', one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (blocks T n : ℝ) ≠ 0 := by exact_mod_cast (blocks_pos hT hn).ne'
  field_simp


/-- The actual three-action risk beats the geometry floor. Each macroblock
has a deterministic number of base cells. Each cell has just three possible fits.
The sum of integrated cell costs divided by widthScale is scaled expected ISE. -/
theorem layout_separation (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ (T : ℕ) (b : ℕ → ℕ → ℕ) (L : ℝ), 0 < T ∧
      (∀ n j, 0 < b n j ∧ b n j ≤ T^2) ∧ L < haarK * Information.J f ∧
      Tendsto (fun n => (∑ j ∈ Finset.range (blocks T n),
        pairCost (ext f) n (blocks T n) j (b n j)) / widthScale n) atTop (𝓝 L) := by
  obtain ⟨T,hT,h⟩ := model_lt_haar hf hne
  choose b hb hcap he using fun n j => bestBlock_attained (ext f) hT n j
  refine ⟨T,b,_,hT,fun n j => ⟨hb n j,hcap n j⟩,h,?_⟩
  have lim := pair_total_limit hf.dens hT
  simp_rw [he] at lim
  exact lim

/-- Finite-rate separation using only the three actions in each base cell.
The grid of base cells is allowed to depend on the density. -/
theorem adaptive_separation (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ rate R : ℝ, 0 < rate ∧ R < haarK * Information.J f ∧
      ∀ᶠ n in atTop, menuBound f n (widthScale n * rate) R := by
  obtain ⟨T,b,L,hT,hb,h,lim⟩ := layout_separation hf hne
  obtain ⟨R,hR,hR'⟩ := exists_between h
  let rate := (T:ℝ) * Real.log 3 + 1
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 3)
  refine ⟨rate,R,by unfold rate; positivity,hR',?_⟩
  filter_upwards [pair_menu hf.dens hT (show (T:ℝ)*Real.log 3 < rate by unfold rate; linarith),
    lim.eventually_lt_const hR] with n hn hm
  exact unextend hf (hn (b n) (fun j _ => hb n j)) hm.le

end OracleCount.HaarRisk.Adaptive
