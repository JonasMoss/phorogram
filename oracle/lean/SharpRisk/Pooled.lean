module

public import GeneralPilot.Hindsight
public import SharpRisk.FewBins

/-! # Sharp histogram risk from a pooled pilot menu

The menu can grow and contain different kinds of linear estimates. Its
members need not be accurate individually. A single possibly sample-dependent
benchmark with negligible risk suffices. The same data enter the scores,
the pilot, the choice of partition, and its bin heights.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

variable {I : ℕ → Type} [∀ n, Fintype (I n)]
  {K : ∀ n, I n → ℝ → ℝ → ℝ} {s : ∀ n, (Fin n → ℝ) → I n}
  {f : ℝ → ℝ}

/-- Uniform bounds for a deterministic sequence of menus. The column
condition for every real input ensures an L² output even off support.
The quantitative bound in GoodKernel is only needed on the unit interval. -/
structure MenuOK (K : ∀ n, I n → ℝ → ℝ → ℝ) : Prop where
  meas : ∀ n j, Measurable (Function.uncurry (K n j))
  cols : ∀ n j t, MemLp (fun x => K n j x t) 2 unitVol
  good : ∃ A D : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ j, GoodKernel A (D * n) (K n j)
  small : Tendsto (fun n => (Fintype.card (I n):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)

/-- One least-squares leave-one-out minimization across the whole menu. -/
structure ChoosesCV (K : ∀ n, I n → ℝ → ℝ → ℝ) (s : ∀ n, (Fin n → ℝ) → I n) : Prop where
  level : ∀ n j, MeasurableSet {X | s n X = j}
  best : ∀ n X j, cvScore (K n (s n X)) X ≤ cvScore (K n j) X

def pooled (K : ∀ n, I n → ℝ → ℝ → ℝ) (s : ∀ n, (Fin n → ℝ) → I n)
    (n : ℕ) (X : Fin n → ℝ) := linPilot (K n (s n X)) X

theorem MenuOK.l2 (hk : MenuOK K) (hs : ChoosesCV K s) (n : ℕ) :
    L2Pilot (pooled K s n) := by
  constructor
  · exact measurable_select (s := fun z : (Fin n → ℝ) × ℝ => s n z.1)
      (φ := fun j z => linPilot (K n j) z.1 z.2)
      (fun j => measurable_fst (hs.level n j)) (fun j => linPilot_meas (hk.meas n j))
  · intro X
    exact (memLp_finsetSum Finset.univ (fun i _ => hk.cols n (s n X) (X i))).mul_const _

/-- A sufficiently good benchmark may itself depend on the sample. -/
theorem MenuOK.risk (hk : MenuOK K) (hs : ChoosesCV K s) (hf : H1Density f)
    {q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hq : PilotRisk f q)
    (hbench : ∀ n X, ∃ i, sqDist (linPilot (K n i) X) f ≤ sqDist (q n X) f) :
    PilotRisk f (pooled K s) := by
  obtain ⟨A,D,hd⟩ := hk.good
  obtain ⟨C, -, hcv⟩ := cv_hindsight hf A D
  have bound (n : ℕ) (hn : 2 ≤ n) :=
    hcv n hn (K n) (hd n hn) (s n) (hs.level n) (hs.best n)
  refine ⟨hk.l2 hs, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn using (bound n hn).1
  have hu := (hq.lim.const_mul 9).add (hk.small.const_mul (16 * (1/2 + C / (1/2))))
  simp only [mul_zero, add_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (by positivity) (integral_nonneg fun X => sqDist_nonneg _ _)) ?_ hu
  filter_upwards [eventually_ge_atTop 2, hq.int] with n hn hi
  have hb := (bound n hn).2 _ hi (hbench n) (1/2) (by norm_num) (by norm_num)
  have h0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpow : (n:ℝ)^(2/3:ℝ) / n = 1 / (n:ℝ)^(1/3:ℝ) := by
    rw [div_eq_div_iff h0.ne' (by positivity), ← Real.rpow_add h0]
    norm_num
  have hc := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))
  rw [mul_add, ← mul_div_assoc, mul_comm ((n:ℝ)^(2/3:ℝ)) (_ * _ * _),
    mul_div_assoc, hpow, mul_assoc (4 * _) _ (1 / _), ← mul_div_assoc, mul_one] at hc
  unfold pooled
  linarith only [hc]

/-- Retaining the dyadic spline menu suffices for every fixed H¹ density. -/
theorem MenuOK.spline_risk (hk : MenuOK K) (hs : ChoosesCV K s)
    (hsub : ∀ n j, ∃ i, K n i = cand n j) (hf : H1Density f) :
    PilotRisk f (pooled K s) := by
  choose r hr hmin using fun n => exists_cv_index (K := cand n)
    (fun j => (hatKernel_cont (2^(j:ℕ))).measurable) n
  refine hk.risk hs hf (cvSpline_risk hf hr hmin) fun n X => ?_
  obtain ⟨i, hi⟩ := hsub n (r n X)
  exact ⟨i, by rw [hi, cvSpline_sqDist]⟩

/-- Properties of the same measurable CV and grid choices for all f. -/
structure SharpPooledRule (K : ∀ n, I n → ℝ → ℝ → ℝ) (G : ℕ → ℕ)
    (s : ∀ n, (Fin n → ℝ) → I n) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins) : Prop where
  cv : ChoosesCV K s
  fit : ∀ n X, GridFit (pooled K s n X) X (G n) (B n X)
  rule : ∀ n, CountableRule (B n)
  bins : ∀ n X, (B n X).card ≤ G n
  risk : ∀ f : ℝ → ℝ, H1Density f →
    PilotRisk f (pooled K s) ∧
    (∀ n, Measurable fun X => histLoss f X (B n X)) ∧
    (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
      (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)))

/-- Fit the selected pilot directly. Neither continuity nor a bound on
the derivatives of the added candidates is required. -/
theorem MenuOK.sharp (hk : MenuOK K) (hsub : ∀ n j, ∃ i, K n i = cand n j)
    {G : ℕ → ℕ} (hG : ∀ n, 0 < G n)
    (hGr : Tendsto (fun n => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) :
    ∃ s B, SharpPooledRule K G s B := by
  have (n : ℕ) : Nonempty (I n) := ⟨(hsub n 0).choose⟩
  choose s hs hmin using fun n => exists_cv_index (hk.meas n) n
  have hc : ChoosesCV K s := ⟨hs, hmin⟩
  choose B hB hR using fun n => exists_grid_rule (hk.l2 hc n) (hG n)
  refine ⟨s, B, hc, hB, hR, fun n X => grid_card (hB n X).1, fun f hf => ?_⟩
  have hcont : ContinuousOn f (Icc 0 1) := by
    have := hf.ac.continuousOn
    rwa [uIcc_of_le zero_le_one] at this
  have hm (n) : Measurable fun X => histLoss f X (B n X) :=
    (hR n).measurable_comp (measurable_histLoss_fixed hcont)
  have hp := hk.spline_risk hc hsub hf
  exact ⟨hp, hm, grid_pilot_sharp hf hp hG hGr hB hm⟩

end OracleCount.SharpRisk
