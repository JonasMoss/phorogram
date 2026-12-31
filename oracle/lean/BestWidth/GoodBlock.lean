module
public import BestWidth.PathGain
public import Penalised.BrownianPeak
import Mathlib.Tactic

/-! A good block of length 36 has positive probability, the same for every block. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

private def future (a : ℝ≥0) (W : Path) (t : ℝ≥0) := W (a+t : ℝ≥0) - W a
private def past (a : ℝ≥0) (W : Path) (t : Iic a) := W t.val

private theorem block_future (i : ℕ) :
    Measurable[MeasurableSpace.comap (future (↑(12*i:ℕ))) inferInstance] (block i) := by
  have hm : Measurable[MeasurableSpace.comap (future (↑(12*i:ℕ))) inferInstance]
      (future (↑(12*i:ℕ))) := measurable_iff_comap_le.mpr le_rfl
  let : MeasurableSpace Path := MeasurableSpace.comap (future (↑(12*i:ℕ))) inferInstance
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  have he : (fun W => block i W t) = fun W => future (↑(12*i:ℕ)) W ⟨t,t.2.1⟩ := by
    ext W
    simp only [block,shift,future,ContinuousMap.coe_mk,max_eq_left t.2.1,NNReal.coe_natCast]
    rw [add_comm t.val]
    rfl
  rw [he]
  exact (measurable_pi_apply _).comp hm

private theorem block_past {i j : ℕ} (h : j < i) :
    Measurable[MeasurableSpace.comap (past (↑(12*i:ℕ))) inferInstance] (block j) := by
  have hm : Measurable[MeasurableSpace.comap (past (↑(12*i:ℕ))) inferInstance]
      (past (↑(12*i:ℕ))) := measurable_iff_comap_le.mpr le_rfl
  let : MeasurableSpace Path := MeasurableSpace.comap (past (↑(12*i:ℕ))) inferInstance
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  let b : Iic (↑(12*i:ℕ) : ℝ≥0) := ⟨↑(12*j:ℕ), by
    apply Nat.cast_le.mpr
    omega⟩
  have ht : (↑(12*j:ℕ) : ℝ) + t.val ≤ ↑(12*i:ℕ) := by
    have h' : (↑(12*j+12:ℕ) : ℝ) ≤ ↑(12*i:ℕ) := Nat.cast_le.mpr (by omega)
    push_cast at h' ⊢
    linarith [t.2.2]
  let c : Iic (↑(12*i:ℕ) : ℝ≥0) := ⟨⟨↑(12*j:ℕ)+t.val, add_nonneg (by positivity) t.2.1⟩,
    by change (↑(12*j:ℕ) : ℝ) + t.val ≤ ((↑(12*i:ℕ):ℝ≥0):ℝ); simpa using ht⟩
  have he : (fun W => block j W t) =
      fun W => past (↑(12*i:ℕ)) W c - past (↑(12*i:ℕ)) W b := by
    ext W
    simp [block,shift,past,b,c,max_eq_left t.2.1,add_comm]
    rfl
  rw [he]
  exact ((measurable_pi_apply c).comp hm).sub ((measurable_pi_apply b).comp hm)

/-- Different events in different blocks are independent. -/
theorem blocks_independent {E : ℕ → Set Block} (hE : ∀ i, MeasurableSet (E i)) :
    iIndepSet (fun i => block i ⁻¹' E i) wiener := by
  refine (iIndepSet_iff_meas_biInter (fun i => (block_measurable i) (hE i))).mpr ?_
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s h ih =>
    have hi : i ∉ s := fun h' => (h i h').false
    rw [Finset.set_biInter_insert,Finset.prod_insert hi,← ih]
    have hind : IndepFun (future (↑(12*i:ℕ))) (past (↑(12*i:ℕ))) wiener :=
      wiener_brownian.toIsPreBrownianReal.indepFun_shift _
    refine (Indep_iff _ _ _).mp ((IndepFun_iff_Indep _ _ _).mp hind) _ _
      (block_future i (hE i)) ?_
    exact MeasurableSet.biInter s.countable_toSet (fun j hj => block_past (h j hj) (hE j))

/-- The increments in a block follow a tent of height M and half-width 1. -/
def midEvent (M ε : ℝ) : Set Block := {b | ∀ x : Clock, |b x/M-mid (12+x)| ≤ ε}

theorem midEvent_closed (M ε : ℝ) : IsClosed (midEvent M ε) := by
  unfold midEvent
  simp only [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const

theorem mid_probes {x : ℝ} : mid (12+x) = -min x 5+2*min x 6-min x 7 := by
  unfold mid; grind

theorem mid_mass {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, 0 < wiener.real (block 0 ⁻¹' midEvent M ε) := by
  obtain ⟨A,hA,hA'⟩ := band_tail (show (0:ℝ) < 1/2 by norm_num)
  have hband : 0 < wiener.real (band A) := by
    have := probReal_compl_eq_one_sub (μ := wiener) (band_meas A)
    linarith
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (2*A/ε)] with M hM hM'
  obtain ⟨c,hc,h⟩ := probe_shift (A+8*(2*M)+8*(2*M)) (2*M) (by positivity) (by positivity)
  have h₃ : |-M| ≤ 2*M := by rw [abs_neg,abs_of_pos hM]; linarith
  have h₄ : |2*M| ≤ 2*M := le_of_eq (abs_of_pos (by positivity))
  have i := move_band (le_refl (band A)) (r := 5) (by norm_num) (by norm_num) h₃
  have j := move_band i (r := 6) (by norm_num) (by norm_num) h₄
  have e₁ := move_meas (band_meas A) 5 (-M)
  have e₂ := move_meas e₁ 6 (2*M)
  have g₁ := h 5 _ (by norm_num) (by norm_num) h₃ _ (band_meas A) (by
    intro W hw
    linarith [hw 5 ⟨by norm_num,by norm_num⟩])
  have g₂ := h 6 _ (by norm_num) (by norm_num) h₄ _ e₁ (by
    intro W hw
    linarith [i hw 6 ⟨by norm_num,by norm_num⟩])
  have g₃ := h 7 _ (by norm_num) (by norm_num) h₃ _ e₂ (fun _ hw => j hw _ ⟨by norm_num,by norm_num⟩)
  change _ ≤ wiener.real (moveProbe 5 (-M) '' _) at g₁
  change _ ≤ wiener.real (moveProbe 6 (2*M) '' _) at g₂
  change _ ≤ wiener.real (moveProbe 7 (-M) '' _) at g₃
  have p₁ := (mul_pos hc hband).trans_le g₁
  have p₂ := (mul_pos hc p₁).trans_le g₂
  refine ((mul_pos hc p₂).trans_le g₃).trans_le (measureReal_mono ?_)
  rintro _ ⟨_,⟨_,⟨W,hW,rfl⟩,rfl⟩,rfl⟩ x
  have hx := x.2.1
  have e : block 0 (moveProbe 7 (-M) (moveProbe 6 (2*M) (moveProbe 5 (-M) W))) x/M-mid (12+x) = (W x-W 0)/M := by
    rw [mid_probes]
    simp only [block,shift,moveProbe,probe,ContinuousMap.coe_mk,ContinuousMap.add_apply,ContinuousMap.smul_apply,
      smul_eq_mul,max_eq_left hx]
    norm_num [max_eq_left hx]
    field_simp
    ring
  rw [e,abs_div,abs_of_pos hM,div_le_iff₀ hM]
  rw [div_le_iff₀ hε] at hM'
  have a1 := abs_le.mp (hW x x.2)
  have a2 := abs_le.mp (hW 0 ⟨le_rfl,by norm_num⟩)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem good_eq (M ε : ℝ) (j : ℕ) : {W | GoodBlock M ε W j} =
    block (3*j) ⁻¹' peakEvent M ε (1/16) ∩ (block (3*j+1) ⁻¹' midEvent M ε ∩ block (3*j+2) ⁻¹' peakEvent M ε (1/16)) := rfl

theorem good_measurable (M ε : ℝ) (j : ℕ) : MeasurableSet {W | GoodBlock M ε W j} := by
  rw [good_eq]
  exact (block_measurable _ (peak_closed _ _ _).measurableSet).inter
    ((block_measurable _ (midEvent_closed _ _).measurableSet).inter (block_measurable _ (peak_closed _ _ _).measurableSet))

/-- All blocks are good with the same probability. -/
theorem good_mass (M ε : ℝ) (j : ℕ) : wiener.real {W | GoodBlock M ε W j} =
    wiener.real (block 0 ⁻¹' peakEvent M ε (1/16))*
      (wiener.real (block 0 ⁻¹' midEvent M ε)*wiener.real (block 0 ⁻¹' peakEvent M ε (1/16))) := by
  let E : ℕ → Set Block := fun i => if i = 3*j+1 then midEvent M ε else peakEvent M ε (1/16)
  have hE (i : ℕ) : MeasurableSet (E i) := by
    unfold E; split_ifs
    · exact (midEvent_closed _ _).measurableSet
    · exact (peak_closed _ _ _).measurableSet
  have h := (iIndepSet_iff_meas_biInter (fun i => (block_measurable i) (hE i))).mp (blocks_independent hE)
    {3*j,3*j+1,3*j+2}
  rw [Finset.set_biInter_insert,Finset.set_biInter_insert,Finset.set_biInter_singleton,
    Finset.prod_insert (by simp),Finset.prod_insert (by simp),Finset.prod_singleton] at h
  have e0 : E (3*j) = peakEvent M ε (1/16) := ite_eq_right (by omega)
  have e1 : E (3*j+1) = midEvent M ε := ite_eq_left rfl
  have e2 : E (3*j+2) = peakEvent M ε (1/16) := ite_eq_right (by omega)
  rw [e0,e1,e2] at h
  rw [good_eq,Measure.real,h,ENNReal.toReal_mul,ENNReal.toReal_mul]
  change wiener.real _*(wiener.real _*wiener.real _) = _
  rw [block_mass (3*j) (peak_closed _ _ _).measurableSet,block_mass (3*j+2) (peak_closed _ _ _).measurableSet,
    block_mass (3*j+1) (midEvent_closed _ _).measurableSet]

theorem good_pos {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℝ in atTop, 0 < wiener.real {W | GoodBlock M ε W 0} := by
  filter_upwards [mid_mass hε,brownian_peak hε (r := 1/16) (by norm_num) (by norm_num)] with M h1 h2
  rw [good_mass]; positivity

end OracleCount.BestWidth
