module
public import GridCounts.LLNExperiment
public import GridCounts.LLNMoment
public import GridCounts.CostSandwich
import Mathlib.Tactic

/-! # Rare failures of the scaled price comparison

For oracle/notes/ratio-one-general.md §5, Steps 3b and 4. Build measurable
flags using the same conditional paths as the centered counts. Outside
each flag, (5.1) holds with a deterministic bound for the scaled error,
simultaneously for all targets with the indicated slope bounds.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {G ω : ℕ → ℝ}
  {C A R D β₀ : ℝ}

theorem lln_share {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {P : Measure Ω} {E : ι → Set Ω} {δ : ℝ} (h : ∀ i, P.real (E i) ≤ δ) :
    (∑ i, P.real (E i)) / Fintype.card ι ≤ δ := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp [mul_comm])

/-- On good windows the error in the scaled sandwich is at most 2τ/h. -/
def PriceControl {n : ℕ} (f : ℝ → ℝ) (G R D β₀ H ω τ : ℝ)
    (w : CountWindow (cubeTime n) (G/cubeTime n) R) (X : Fin n → ℝ) (Y : w.Path) : Prop :=
  let T := cubeTime n
  let K := stepBudget n T G w.l w.l w.r D β₀ X
  let u := log (n:ℝ)/T
  (G/T)*(H*K*stepRate (G/T) 1 u ω) ≤ τ ∧
  ∀ {g q : ℝ → ℝ}, BoundedSlope w.l w.r D g → BoundedSlope w.l w.r D q →
    BoundedSlope w.l w.r ω (g-q) →
    StepWindow n T G w.l w.l w.r β₀ H K u ω (leftCDF X) (stepGaussian f T Y) g q

theorem lln_price_flags (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u) (hg : LLNGrid G)
    (hR : 0 < R) (hC : 0 < C) (A : ℝ) (hD : 0 ≤ D) (hb : 0 ≤ β₀)
    (ho : ∀ᶠ n in atTop, 0 ≤ ω n)
    (hw : Tendsto (fun n => G n/cubeTime n * ω n) atTop (𝓝 0)) :
    ∃ H > (0:ℝ), ∀ δ τ : ℝ, 0 < δ → 0 < τ → ∀ᶠ n in atTop,
      ∀ {ι : Type} [Fintype ι] {w : ι → CountWindow (cubeTime n) (G n/cubeTime n) R}
        (a : CountExperiment f n C A w),
        ∃ E : ι → Set ((Fin n → ℝ) × (∀ j, (w j).Path)), (∀ i, MeasurableSet (E i)) ∧
          (∀ i, a.law.real (E i) ≤ δ) ∧ ∀ i, ∀ z ∉ E i,
            PriceControl f (G n) R D β₀ H (ω n) τ (w i) z.1 (z.2 i) := by
  have hf' := smooth_h1_density hf fun u hu => (hp u hu).le
  obtain ⟨F,hF⟩ := visit_density_slope hf
  obtain ⟨B,hB,hbudget⟩ := step_budget_moment hf.continuousOn hp hg.regime
    (log_grid_small (by norm_num : (1:ℝ) ≤ 11/10) hg.regime hg.rate) hD hF.nonneg hb hR.le
  obtain ⟨H,hH,hctrl⟩ := step_control hD hR.le hC.le (show 0 ≤ β₀+1 by positivity)
  refine ⟨3*H,by positivity,?_⟩
  intro δ τ hδ hτ
  let U := √(B/(δ/2)+1)
  have hU : 0 < U := by unfold U; positivity
  have hB' : B ≤ U^2*(δ/2) := by
    rw [show U^2 = B/(δ/2)+1 by exact sq_sqrt (by positivity),add_mul,
      div_mul_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  have hΛ := hg.fine.eventually_ge_atTop 1
  have hu : ∀ᶠ n : ℕ in atTop, 0 ≤ log (n:ℝ)/cubeTime n :=
    .of_forall fun n => div_nonneg (log_natCast_nonneg n) (by unfold cubeTime; positivity)
  have hr := stepRate_two_limit hΛ hu hg.rate hw (fun _ => 1)
  have hs := hr.const_mul H
  have ht := hr.const_mul (3*H*U)
  rw [mul_zero] at hs ht
  have htime : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hbudget,hg.regime.root,hg.regime.size,hΛ,eventually_gt_atTop 0,hu,ho,
    hw.eventually (gt_mem_nhds zero_lt_one),ht.eventually (gt_mem_nhds hτ),
    hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (htime.const_div_atTop A).eventually (gt_mem_nhds (half_pos hδ))]
    with n hbudget' hT hG hL hn hu' ho' hw' ht' hs' hA
  intro ι _ w a
  suffices ∀ i, ∃ E, MeasurableSet E ∧ a.law.real E ≤ δ ∧ ∀ z ∉ E,
      PriceControl f (G n) R D β₀ (3*H) (ω n) τ (w i) z.1 (z.2 i) by
    choose E hm he hgood using this
    exact ⟨E,hm,he,hgood⟩
  intro i
  let W := w i
  obtain ⟨hlr,hsize⟩ := W.grid.length_bound W.pos
  obtain ⟨hi,hb'⟩ := hbudget' (a := W.l) W.grid.left hlr.le W.grid.right
    (hF.restrict W.grid.left W.grid.right) hsize
  let K := stepBudget n (cubeTime n) (G n) W.l W.l W.r D β₀
  let V := {X : Fin n → ℝ | U^2 ≤ K X ^ 2}
  have hK : Measurable K := measurable_stepBudget hG
  have hv : MeasurableSet V := measurableSet_le measurable_const (by fun_prop)
  have hμ : (iidLaw (densLaw f) n).real V ≤ δ/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < U^2 by positivity)
    exact (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun X => sq_nonneg (K X)) hi (U^2)).trans (hb'.trans hB')
  obtain ⟨E,hE,hpE,hgood⟩ := (a.strong i).cost_event hf' hn W.grid.left W.grid.right W.l (G n) hv
  have hm := a.window i
  refine ⟨_ ⁻¹' E,hE.preimage hm.measurable,?_,?_⟩
  · rw [← map_measureReal_apply hm.measurable hE,hm.map_eq]
    exact hpE.trans ((add_le_add (le_of_lt hA) hμ).trans_eq (add_halves δ))
  intro z hz
  obtain ⟨hzV,heq,hclose⟩ := hgood _ hz
  have hk : K z.1 ≤ U := by
    have hlt : K z.1 ^ 2 < U^2 := lt_of_not_ge hzV
    nlinarith
  refine ⟨?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk
      (by positivity : 0 ≤ 3*H)) (stepRate_nonneg (β := 1) hL hu' ho')
    exact (mul_le_mul_of_nonneg_left hh (zero_le_one.trans hL)).trans
      ((mul_left_comm _ _ _).le.trans (le_of_lt ht'))
  · intro g q hg' hq hdiff β y k
    rw [mul_div_assoc] at hclose
    have homega := (le_mul_of_one_le_left ho' hL).trans (le_of_lt hw')
    exact StepControl.window
      (hctrl hT (cubeTime_cube n) hL hlr.le hsize hu' homega hg' hq hdiff hclose)
      hn hT hL hH.le hu' ho' ((mul_assoc _ _ _).le.trans (le_of_lt hs')) hlr hg' heq

end OracleCount.GridCone
