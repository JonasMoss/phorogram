module

public import JumpRisk.Tree.Fit
public import JumpRisk.Tree.Select

/-! # The candidates: clipped least squares lines on a tree

They are measurable in the sample and the point together, and clipping to [0,B] does not increase
the error if 0 ≤ f ≤ B. Without observations in (0,1] they are zero. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot
variable {M B : ℝ} {P : Measure ℝ} {f : ℝ → ℝ}

theorem measurable_int {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ℝ → ℝ} (μ : Measure ℝ) [SFinite μ]
    (h : Measurable (Function.uncurry G)) : Measurable fun ω => ∫ x, G ω x ∂μ :=
  h.stronglyMeasurable.integral_prod_right.measurable

/-- An estimate computed from a function of the sample is jointly measurable. -/
theorem measurable_part {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {G : Ω → ℝ → ℝ}
    (hG : Measurable (Function.uncurry G)) {φ : Ω' → Ω} (hφ : Measurable φ) :
    Measurable (Function.uncurry fun ω => G (φ ω)) :=
  hG.comp ((hφ.comp measurable_fst).prodMk measurable_snd)

/-- The clipped least squares lines on a tree. They are set to zero outside of (0,1]. -/
def cand {ι : Type*} [Fintype ι] (B : ℝ) (Y : ι → ℝ) (T : Tree) : ℝ → ℝ :=
  (Ioc 0 1).indicator fun x => max 0 (min B (pw (lineFit Y) T 0 1 x))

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
    (T : Tree) : Measurable (Function.uncurry fun ω => cand B (Y ω) T) := by
  have h0 : Measurable fun p : Ω × ℝ => (Y p.1, p.2) :=
    (hY.comp measurable_fst).prodMk measurable_snd
  have h : Measurable fun p : Ω × ℝ => pw (lineFit (Y p.1)) T 0 1 p.2 := by
    have h2 := (measurable_pw (ι := ι) T 0 1).comp h0
    simpa only [Function.comp_def] using h2
  have h1 : ∀ u : Ω × ℝ → ℝ, Measurable u → Measurable fun p =>
      (Ioc (0:ℝ) 1).indicator (fun _ => max 0 (min B (u p))) p.2 := fun u hu => by
    simp only [indicator_apply]
    exact Measurable.ite (measurable_snd measurableSet_Ioc) (by fun_prop) measurable_const
  exact h1 _ h

theorem cand_cand (hB : 0 ≤ B) (Y : ι → ℝ) (T : Tree) : Cand B (cand B Y T) where
  meas := (measurable_cand (Y := fun _ : Unit => Y) measurable_const T).comp
    (measurable_prodMk_left (x := ()))
  nonneg := indicator_nonneg fun _ _ => le_max_left _ _
  le := indicator_le' (fun _ _ => max_le hB (min_le_left _ _)) fun _ _ => hB
  out _ hx := indicator_of_notMem hx _

/-- Clipping does not increase the error. -/
theorem clip_error (h : Box M P f) (hB : M ≤ B) (Y : ι → ℝ) (T : Tree) : sqDist (cand B Y T) f ≤
    ∫ x in (0:ℝ)..(0+1), (pw (lineFit Y) T 0 1 x - f x) ^ 2 := by
  have hi := pw_integrable (h.line_integrable Y) T 0 1 zero_le_one
  rw [zero_add] at hi ⊢
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((cand_cand (h.nonneg'.trans hB) Y T).sq_sub h.cand) hi fun x hx => sq_le_sq.mpr ?_
  have e : f x = max 0 (min B (f x)) := by
    rw [min_eq_right ((h.le x).trans hB), max_eq_right (h.nonneg x)]
  nth_rw 1 [e]
  have hx' : x ∈ Ioc (0:ℝ) 1 := ⟨hx.1, hx.2.le⟩
  rw [cand, indicator_of_mem hx', max_comm 0 (min B (pw _ _ _ _ _)),
    max_comm 0 (min B (f x)), min_comm B, min_comm B]
  exact (abs_max_sub_max_le_abs _ _ _).trans (abs_inf_sub_inf_le_abs _ _ _)

/-- **No observations, no estimate.** -/
theorem pw_dead {Y : ι → ℝ} (hY : ∀ i, Y i ∉ Ioc (0:ℝ) 1) : ∀ (T : Tree) {a w : ℝ}, 0 ≤ a →
    0 ≤ w → a + w ≤ 1 → ∀ x, pw (lineFit Y) T a w x = 0
  | .leaf, a, w, ha, hw, h1, x => by
      have h2 : ∀ i, Y i ∉ Ioc a (a+w) := fun i hi => hY i (Ioc_subset_Ioc ha h1 hi)
      simp [pw, lineFit, emp, u0, u1, h2]
  | .node l r, a, w, ha, hw, h1, x => by
      rw [pw, pw_dead hY l ha (by linarith) (by linarith),
        pw_dead hY r (by linarith) (by linarith) (by linarith), ite_self]

theorem cand_dead {Y : ι → ℝ} (hY : ∀ i, Y i ∉ Ioc (0:ℝ) 1) (hB : 0 ≤ B) (T : Tree) :
    cand B Y T = 0 := by
  ext x
  simp [cand, pw_dead hY T le_rfl zero_le_one (zero_add _).le, hB]

end OracleCount.JumpRisk
