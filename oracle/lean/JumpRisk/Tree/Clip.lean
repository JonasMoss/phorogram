module

public import JumpRisk.Tree.Fit
public import JumpRisk.Tree.Select

/-! # The candidates: clipped least squares lines on a tree

They are measurable in the sample and the point together, and clipping to [0,M] does not increase
the error if 0 ≤ f ≤ M. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot
variable {M : ℝ} {f : ℝ → ℝ} {n : ℕ}

theorem measurable_int {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ℝ → ℝ} (μ : Measure ℝ) [SFinite μ]
    (h : Measurable (Function.uncurry G)) : Measurable fun ω => ∫ x, G ω x ∂μ :=
  h.stronglyMeasurable.integral_prod_right.measurable

/-- The clipped least squares lines on a tree. -/
def cand {ι : Type*} [Fintype ι] (M : ℝ) (Y : ι → ℝ) (T : Tree) (x : ℝ) : ℝ :=
  max 0 (min M (pw (lineFit Y) T 0 1 x))

variable {ι : Type*} [Fintype ι]

theorem measurable_lineFit (a w : ℝ) :
    Measurable fun p : (ι → ℝ) × ℝ => lineFit p.1 a w p.2 := by
  have h0 : Measurable fun p : (ι → ℝ) × ℝ => emp p.1 (u0 a w) :=
    measurable_emp (φ := fun _ => u0 a w) measurable_fst (u0_meas.comp measurable_snd)
  have h1 : Measurable fun p : (ι → ℝ) × ℝ => emp p.1 (u1 a w) :=
    measurable_emp (φ := fun _ => u1 a w) measurable_fst (u1_meas.comp measurable_snd)
  unfold lineFit
  fun_prop

theorem measurable_pw : ∀ (T : Tree) (a w : ℝ),
    Measurable fun p : (ι → ℝ) × ℝ => pw (lineFit p.1) T a w p.2
  | .leaf, a, w => measurable_lineFit a w
  | .node l r, a, w => by
      simp only [pw]
      exact Measurable.ite (measurableSet_le measurable_snd measurable_const)
        (measurable_pw l _ _) (measurable_pw r _ _)

theorem measurable_cand {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ι → ℝ} (hY : Measurable Y)
    (T : Tree) : Measurable (Function.uncurry fun ω => cand M (Y ω) T) := by
  have h0 : Measurable fun p : Ω × ℝ => (Y p.1, p.2) :=
    (hY.comp measurable_fst).prodMk measurable_snd
  have h : Measurable fun p : Ω × ℝ => pw (lineFit (Y p.1)) T 0 1 p.2 := by
    have h2 := (measurable_pw (ι := ι) T 0 1).comp h0
    simpa only [Function.comp_def] using h2
  have h1 : ∀ u : Ω × ℝ → ℝ, Measurable u → Measurable fun p => max 0 (min M (u p)) :=
    fun u hu => by fun_prop
  exact h1 _ h

theorem cand_cand (hM : 0 ≤ M) (Y : ι → ℝ) (T : Tree) : Cand M (cand M Y T) :=
  ⟨(measurable_cand (Y := fun _ : Unit => Y) measurable_const T).comp
      (measurable_prodMk_left (x := ())), fun _ => le_max_left _ _,
    fun _ => max_le hM (min_le_left _ _)⟩

/-- Clipping does not increase the error. -/
theorem clip_error (h : Box M f) (Y : ι → ℝ) (T : Tree) : sqDist (cand M Y T) f ≤
    ∫ x in (0:ℝ)..(0+1), (pw (lineFit Y) T 0 1 x - f x) ^ 2 := by
  have hi := pw_integrable (h.line_integrable Y) T 0 1 zero_le_one
  have hc : ∀ x, (cand M Y T x - f x) ^ 2 ≤ (pw (lineFit Y) T 0 1 x - f x) ^ 2 := fun x => by
    refine sq_le_sq.mpr ?_
    have e : f x = max 0 (min M (f x)) := by rw [min_eq_right (h.le x), max_eq_right (h.nonneg x)]
    nth_rw 1 [e]
    unfold cand
    rw [max_comm 0 (min M (pw _ _ _ _ _)), max_comm 0 (min M (f x)), min_comm M, min_comm M]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_inf_sub_inf_le_abs _ _ _)
  rw [zero_add] at hi ⊢
  refine intervalIntegral.integral_mono_on zero_le_one (hi.mono_fun ?_ (ae_of_all _ fun x => ?_)) hi
    fun x _ => hc x
  · exact (((cand_cand h.nonneg' Y T).meas.sub h.meas).pow_const 2).aestronglyMeasurable
  · simpa using hc x

end OracleCount.JumpRisk
