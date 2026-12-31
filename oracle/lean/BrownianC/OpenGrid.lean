module

public import BrownianC.Defs
import PseudoRegular.GridEmbed
import PseudoRegular.GridRecover
import Mathlib.Tactic

/-! # The optimum with free ends is a limit of finite Gaussian problems

This gives measurability, and shows that the mean is the same for every Brownian motion. The proof
is the one of `PseudoRegular.BinGridLimit`, with another cost. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianC
open AlmostSure SharpRisk PseudoRegular

/-! ### Unit coordinates -/

/-- `openCost` for a partition of [0,1) that is stretched to [0,T), with the rescaled path. -/
def unitCost (T : ℝ) (w : ℝ → ℝ) (e : ℝ × ℝ) : ℝ :=
  ((e.2 - e.1) * T)^3 / 12 + if e.1 = 0 ∨ e.2 = 1 then 0 else (w e.2 - w e.1)^2 / (e.2 - e.1)

def unitOpt (T : ℝ) (w : ℝ → ℝ) : ℝ :=
  ⨅ B : {B : Bins // FreePartition B}, ∑ e ∈ B.1, unitCost T w e

variable {T : ℝ} {m : ℕ}

theorem openCost_rescale (hT : 0 < T) (w : ℝ → ℝ) (e : ℝ × ℝ) :
    openCost T w (thinAffine T 0 e) = unitCost T (pathRescale T w) e := by
  have h1 : (T * e.1 = 0 ∨ T * e.2 = T) ↔ (e.1 = 0 ∨ e.2 = 1) := by
    simp [hT.ne']
  simp only [openCost, unitCost, thinAffine, add_zero, h1, pathRescale, ← mul_sub]
  congr 1
  · ring
  · refine if_congr Iff.rfl rfl ?_
    rw [mul_pow, inv_pow, sq_sqrt hT.le, inv_mul_eq_div, div_div]

theorem openOpt_unit (hT : 0 < T) (w : ℝ → ℝ) :
    openOpt T w = unitOpt T (pathRescale T w) := by
  let F := fun B : {B : Bins // FreePartition B} =>
    (⟨B.val.image (thinAffine T 0), by simpa using partOn_scale (PartOn.free.mpr B.2) hT⟩ :
      {B : Bins // PartOn 0 T B})
  have hf : Function.Surjective F := by
    intro D
    have ht : PartOn 0 1 (D.val.image (thinAffine T⁻¹ 0)) := by
      simpa [hT.ne'] using partOn_scale D.2 (inv_pos.mpr hT)
    refine ⟨⟨_, PartOn.free.mp ht⟩, Subtype.ext ?_⟩
    simpa [F] using thinAffine_image_inv D.val hT 0
  unfold openOpt unitOpt
  refine (hf.iInf_congr F ?_).symm
  intro B
  change ∑ e ∈ B.val.image (thinAffine T 0), openCost T w e = _
  rw [Finset.sum_image (thinAffine_injective hT _).injOn]
  exact Finset.sum_congr rfl fun e _ => openCost_rescale hT w e

/-! ### Grids -/

def openGrid (T : ℝ) (m : ℕ) (w : ℝ → ℝ) : ℝ :=
  opt (fun i j => unitCost T w ((i:ℝ)/m, (j:ℝ)/m)) m

theorem unitCost_nonneg (hT : 0 ≤ T) (w : ℝ → ℝ) {e : ℝ × ℝ} (h : 0 < e.2 - e.1) :
    0 ≤ unitCost T w e := by
  unfold unitCost; split_ifs <;> positivity

theorem unitOpt_nonneg (hT : 0 ≤ T) (w : ℝ → ℝ) : 0 ≤ unitOpt T w :=
  Real.iInf_nonneg fun B => Finset.sum_nonneg fun e he =>
    unitCost_nonneg hT w (sub_pos.2 (B.2.proper e he).2.1)

theorem unitOpt_le (hT : 0 ≤ T) (w : ℝ → ℝ) {B : Bins} (hB : FreePartition B) :
    unitOpt T w ≤ ∑ e ∈ B, unitCost T w e :=
  ciInf_le (f := fun B : {B : Bins // FreePartition B} => ∑ e ∈ B.1, unitCost T w e)
    ⟨0, forall_mem_range.2 fun B => Finset.sum_nonneg fun e he =>
      unitCost_nonneg hT w (sub_pos.2 (B.2.proper e he).2.1)⟩ ⟨B, hB⟩

theorem unitOpt_le_grid (hT : 0 ≤ T) (hm : 0 < m) (w : ℝ → ℝ) :
    unitOpt T w ≤ openGrid T m w := by
  obtain ⟨B, hB, h⟩ := grid_embed (unitCost T w) (s := 0) le_rfl hm
  simp only [zero_mul, add_zero, opt_edge_free] at h
  exact (unitOpt_le hT w hB).trans h

/-- The partition with one bin pays only the cube. -/
theorem openGrid_le (T : ℝ) (hm : 0 < m) (w : ℝ → ℝ) : openGrid T m w ≤ T^3 / 12 := by
  have h := opt_le (fun i j => unitCost T w ((i:ℝ)/m, (j:ℝ)/m)) hm
  simpa [openGrid, opt_zero, hm.ne', unitCost] using h

theorem rational_near {w : ℝ → ℝ} (hw : Continuous w) {v : ℝ}
    (hv : unitOpt T w < v) :
    ∃ B ∈ rationalBins, FreePartition B ∧ ∑ e ∈ B, unitCost T w e < v := by
  have : Nonempty {B : Bins // FreePartition B} := ⟨⟨_, PartOn.free.mp (.single one_pos)⟩⟩
  obtain ⟨⟨B, h⟩, hlt⟩ := exists_lt_of_ciInf_lt hv
  let g (i : ℕ) (e : ℝ × ℝ) : ℝ := (((edge B i e).2 - (edge B i e).1) * T)^3 / 12 +
    if e.1 = 0 ∨ e.2 = 1 then 0 else
      (w (edge B i e).2 - w (edge B i e).1)^2 / ((edge B i e).2 - (edge B i e).1)
  have ht : Tendsto (fun i => ∑ e ∈ B, g i e) atTop (𝓝 (∑ e ∈ B, unitCost T w e)) := by
    refine tendsto_finsetSum _ fun e he => ?_
    have hl := (shift_spec h e.1).2
    have hr := (shift_spec h e.2).2
    have hd := hr.sub hl
    have hz := sub_ne_zero.mpr (h.proper _ he).2.1.ne'
    have hW := (hw.continuousAt.tendsto.comp hr).sub (hw.continuousAt.tendsto.comp hl)
    refine (((hd.mul_const T).pow 3).div_const 12).add ?_
    split_ifs
    · exact tendsto_const_nhds
    · exact (hW.pow 2).div hd hz
  obtain ⟨i, ⟨hi, hinj⟩, hnear⟩ := ((shifted_free h).and (ht.eventually_lt_const hlt)).exists
  refine ⟨_, shifted_mem B i, hi, ?_⟩
  rw [Finset.sum_image hinj]
  refine (Finset.sum_le_sum fun e he => ?_).trans_lt hnear
  have hp := sub_pos.2 (hi.proper _ (Finset.mem_image_of_mem _ he)).2.1
  unfold unitCost
  simp only [g]
  gcongr
  obtain ⟨h0, h1⟩ := shift_ends h i
  by_cases hc : e.1 = 0 ∨ e.2 = 1
  · have : (edge B i e).1 = 0 ∨ (edge B i e).2 = 1 := hc.imp
      (fun h => by simp [edge, h, h0]) fun h => by simp [edge, h, h1]
    rw [ite_eq_left hc, ite_eq_left this]
  · rw [ite_eq_right hc]
    split_ifs
    · positivity
    · exact le_rfl

theorem openGrid_tendsto (hT : 0 ≤ T) {w : ℝ → ℝ} (hw : Continuous w) :
    Tendsto (fun n : ℕ => openGrid T (n+1).factorial w) atTop (𝓝 (unitOpt T w)) := by
  refine tendsto_order.mpr ⟨fun v hv => Eventually.of_forall fun n =>
    hv.trans_le (unitOpt_le_grid hT (Nat.factorial_pos _) w), fun v hv => ?_⟩
  obtain ⟨B, hB, hf, hv'⟩ := rational_near hw hv
  filter_upwards [grid_recover (unitCost T w) (s := 0) le_rfl hf hB] with n hn
  simp only [zero_mul, add_zero, opt_edge_free] at hn
  exact hn.trans_lt hv'

/-! ### The law on a grid -/

/-- The cost on the grid as a function of m normal variables. -/
def noiseCost (T : ℝ) (m : ℕ) (g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  modelCost 1 (if i = 0 ∨ j = m then 0 else 1) (T/m) g i j

theorem unitCost_grid (T : ℝ) (hm : 0 < m) (w : ℝ → ℝ) {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    unitCost T w ((i:ℝ)/m, (j:ℝ)/m) = noiseCost T m (extendGrid (gridNoise m w)) i j := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have h := binGrid_cost T hm w hij hj
  have e1 : ((i:ℝ)/m = 0 ∨ (j:ℝ)/m = 1) ↔ (i = 0 ∨ j = m) := by
    rw [div_eq_zero_iff, div_eq_one_iff_eq hm', Nat.cast_inj]
    simp [hm.ne']
  unfold unitCost noiseCost
  simp only [e1]
  split_ifs
  · simp only [modelCost, zero_mul, zero_div, add_zero]
    ring
  · rw [← h]; simp [pathCost]

theorem openGrid_eq (T : ℝ) (hm : 0 < m) (w : ℝ → ℝ) :
    openGrid T m w = opt (noiseCost T m (extendGrid (gridNoise m w))) m :=
  le_antisymm (opt_mono fun _ _ hij hj => (unitCost_grid T hm w hij hj).le)
    (opt_mono fun _ _ hij hj => (unitCost_grid T hm w hij hj).ge)

/-- The mean on a grid. It does not mention a path. -/
def openRisk (T : ℝ) (m : ℕ) : ℝ :=
  ∫ v : Fin m → ℝ, opt (noiseCost T m (extendGrid v)) m ∂Measure.pi fun _ => gaussianReal 0 1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem noise_measurable (T : ℝ) (m : ℕ) :
    Measurable fun v : Fin m → ℝ => opt (noiseCost T m (extendGrid v)) m := by
  have hp : Measurable (extendGrid (m := m)) := by
    refine Measurable.of_eval fun i => ?_
    unfold extendGrid
    split <;> fun_prop
  exact (opt_measurable (fun i j => modelCost_measurable _ _ _ i j) m).comp hp

theorem openGrid_law {V : Ω → ℝ → ℝ} (hV : GridLaw P V) (T : ℝ) (hm : 0 < m) :
    AEStronglyMeasurable (fun ω => openGrid T m (V ω)) P ∧
      ∫ ω, openGrid T m (V ω) ∂P = openRisk T m := by
  have hl := hV m hm
  simp only [openGrid_eq T hm]
  refine ⟨((noise_measurable T m).comp_aemeasurable hl.aemeasurable).aestronglyMeasurable, ?_⟩
  rw [openRisk, ← hl.map_eq,
    integral_map hl.aemeasurable (noise_measurable T m).aestronglyMeasurable]

variable {W : ℝ≥0 → Ω → ℝ}

theorem openGrid_ae (h : IsBrownianReal W P) (hT : 0 < T) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => openGrid T (n+1).factorial (pathRescale T (path W ω)))
      atTop (𝓝 (openOpt T (path W ω))) := by
  filter_upwards [pathRescale_continuous h T] with ω hω
  rw [openOpt_unit hT]
  exact openGrid_tendsto hT.le hω

theorem openOpt_le_cube (hT : 0 < T) (w : ℝ → ℝ) : openOpt T w ≤ T^3 / 12 := by
  have h := openOpt_le w (PartOn.single hT)
  simpa [openCost] using h

theorem openOpt_integrable (h : IsBrownianReal W P) (hT : 0 < T) :
    Integrable (fun ω => openOpt T (path W ω)) P := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  refine (integrable_const (T^3/12)).mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ =>
    (openGrid_law (gridLaw_rescale h hT) T (Nat.factorial_pos (n+1))).1) (openGrid_ae h hT)) ?_
  exact ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (openOpt_nonneg _ _)]
    exact openOpt_le_cube hT _

theorem openRisk_tendsto (h : IsBrownianReal W P) (hT : 0 < T) :
    Tendsto (fun n : ℕ => openRisk T (n+1).factorial) atTop
      (𝓝 (∫ ω, openOpt T (path W ω) ∂P)) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have law (n : ℕ) := openGrid_law (gridLaw_rescale h hT) T (Nat.factorial_pos (n+1))
  simp_rw [← fun n => (law n).2]
  refine tendsto_integral_of_dominated_convergence (fun _ => T^3/12) (fun n => (law n).1)
    (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) (openGrid_ae h hT)
  rw [Real.norm_of_nonneg ((unitOpt_nonneg hT.le _).trans
    (unitOpt_le_grid hT.le (Nat.factorial_pos _) _))]
  exact openGrid_le T (Nat.factorial_pos _) _

/-- The mean is the same for every Brownian motion. -/
theorem open_mean_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {W' : ℝ≥0 → Ω' → ℝ}
    (h : IsBrownianReal W P) (h' : IsBrownianReal W' P') (hT : 0 < T) :
    ∫ ω, openOpt T (path W ω) ∂P = ∫ ω, openOpt T (path W' ω) ∂P' :=
  tendsto_nhds_unique (openRisk_tendsto h hT) (openRisk_tendsto h' hT)

end OracleCount.BrownianC
