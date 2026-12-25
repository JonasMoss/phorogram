module

public import TameBins.ZoneInterface
public import TameBins.NormalWindow
import Mathlib.Tactic

/-!
# A part of the line and a part of the unit interval, with different sizes

`Part f g n n' t σ a b`: on `[a,b]` the intensity `n f` is the intensity `n' g` in the units
`x ↦ t + σ x`. Then the data in the window have the same law in the Poisson model (`Part.law`), and
the counts of the window are the same (`Part.win`). This is `Moved.law` and `Scaled.win` for two
different sizes `n` and `n'`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Zone.Map
open OracleCount (Batch poissonSample H1Density densLaw countIn measurable_countIn phase
  poissonSample_char countTest measurable_countTest countTest_sum)
open OracleCount.CLT

/-- On `[a,b]` the problem for `f` and `n` is the problem for `g` and `n'` in the units
`x ↦ t + σ x`. -/
structure Part (f g : ℝ → ℝ) (n n' : ℕ) (t σ a b : ℝ) : Prop where
  size : 0 < n
  size' : 0 < n'
  pos : 0 < σ
  lt : a < b
  low : 0 ≤ t + σ * a
  high : t + σ * b ≤ 1
  eq : ∀ x ∈ Icc a b, n * f x = n' * σ * g (t + σ * x)

variable {f g : ℝ → ℝ} {n n' : ℕ} {t σ a b l r : ℝ}

/-- A smaller window. -/
theorem Part.mono (h : Part f g n n' t σ a b) (hl : a ≤ l) (hlr : l < r) (hr : r ≤ b) :
    Part f g n n' t σ l r := by
  have hm := (zoom_mono (t := t) h.pos).monotone
  exact ⟨h.size, h.size', h.pos, hlr, h.low.trans (hm hl), (hm hr).trans h.high,
    fun x hx => h.eq x ⟨hl.trans hx.1, hx.2.trans hr⟩⟩

/-- The expected numbers of observations agree. -/
theorem Part.mass (h : Part f g n n' t σ a b) (hl : a ≤ l) (hlr : l ≤ r) (hr : r ≤ b) :
    n * ∫ x in l..r, f x = n' * ∫ y in (t + σ * l)..(t + σ * r), g y := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.mul_integral_comp_add_mul,
    ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => h.eq x ?_
  rw [uIcc_of_le hlr] at hx
  exact ⟨hl.trans hx.1, hx.2.trans hr⟩

/-- The intensities agree on the image of the window. -/
theorem Part.intensity (h : Part f g n n' t σ a b) (hf : Density f) (hg : H1Density g) :
    (((n : ℝ≥0) • law f).map fun x => t + σ * x).restrict (Ico (t + σ * a) (t + σ * b)) =
      ((n' : ℝ≥0) • densLaw g).restrict (Ico (t + σ * a) (t + σ * b)) := by
  have := hf.prob
  have := hg.prob
  have hz : Measurable fun x : ℝ => t + σ * x := by fun_prop
  have := Measure.isFiniteMeasure_map ((n : ℝ≥0) • law f) (fun x : ℝ => t + σ * x)
  refine Measure.ext_of_Ico _ _ fun c d _ => ?_
  rw [Measure.restrict_apply measurableSet_Ico, Measure.restrict_apply measurableSet_Ico,
    Ico_inter_Ico, Measure.map_apply hz measurableSet_Ico]
  set a' := c ⊔ (t + σ * a)
  set b' := d ⊓ (t + σ * b)
  rcases le_or_gt b' a' with h1 | h1
  · simp [Ico_eq_empty_of_le h1]
  have hs := h.pos
  have e (y : ℝ) : t + σ * ((y - t) / σ) = y := by field_simp; ring
  have ha : a ≤ (a' - t) / σ := by
    rw [le_div_iff₀ hs]; have : t + σ * a ≤ a' := le_max_right _ _; linarith
  have hb : (b' - t) / σ ≤ b := by
    rw [div_le_iff₀ hs]; have : b' ≤ t + σ * b := min_le_right _ _; linarith
  have hab : (a' - t) / σ ≤ (b' - t) / σ := by gcongr
  have h2 := h.mass ha hab hb
  rw [e, e] at h2
  have h3 : (fun x => t + σ * x) ⁻¹' Ico a' b' = Ico ((a' - t) / σ) ((b' - t) / σ) := by
    have := zoom_Ico hs t ((a' - t) / σ) ((b' - t) / σ)
    rwa [e, e] at this
  rw [h3, smul_apply, smul_apply, ← ENNReal.toReal_eq_toReal_iff'
      (by rw [ENNReal.smul_def, smul_eq_mul]; finiteness)
      (by rw [ENNReal.smul_def, smul_eq_mul]; finiteness)]
  simp only [ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul]
  change (n : ℝ) * (law f).real _ = (n' : ℝ) * (densLaw g).real _
  rw [Normal.law_mass hf hab, densLaw_mass hg (h.low.trans (le_max_right _ _)) h1.le
    ((min_le_right _ _).trans h.high), h2]

/-- **The law of the data in a window** from the intensity, as in `Zoomed.law`. -/
theorem law_of_intensity {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set ℝ} (hi : (((n : ℝ≥0) • μ).map fun x => t + σ * x).restrict A =
      ((n' : ℝ≥0) • ν).restrict A) {α : Type*} [MeasurableSpace α] {Φ : Batch → α}
    (hΦ : Measurable[countField A] Φ) :
    (poissonSample μ n).map (Φ ∘ zoom t σ) = (poissonSample ν n').map Φ := by
  let κ := {S : Set ℝ // MeasurableSet S ∧ S ⊆ A}
  have hz : Measurable fun x : ℝ => t + σ * x := by fun_prop
  have hX (S : κ) : Measurable fun w => countIn S.1 (zoom t σ w) :=
    (measurable_countIn S.2.1).comp (zoom_meas t σ)
  have hY (S : κ) : Measurable (countIn S.1) := measurable_countIn S.2.1
  have key : (poissonSample μ n).map (fun w (S : κ) => countIn S.1 (zoom t σ w)) =
      (poissonSample ν n').map fun w (S : κ) => countIn S.1 w := by
    refine counts_law_of_char hX hY fun J u => ?_
    let F := countTest (fun S : ↥J => S.1.1) u
    have hF : Measurable F := measurable_countTest (fun S : ↥J => S.1.2.1) u
    have h1 (v : Batch) : (∑ S : ↥J, (countIn S.1.1 v : ℝ) * u S) = ∑ k, F (v.2 k) :=
      countTest_sum (fun S : ↥J => S.1.1) u v
    simp only [h1]
    have h2 := poissonSample_char μ n (hF.comp hz)
    have h3 := poissonSample_char ν n' hF
    refine h2.trans (Eq.trans ?_ h3.symm)
    congr 1
    have h0 : ∀ x, x ∉ A → phase F x = 0 := fun x hx => by
      have : F x = 0 := Finset.sum_eq_zero fun S _ =>
        indicator_of_notMem (fun h' => hx (S.1.2.2 h')) _
      simp [phase, this]
    have mF : Measurable (phase F) := by unfold phase; fun_prop
    have h4 := congrArg (fun m : Measure ℝ => ∫ x, phase F x ∂m) hi
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0,
      setIntegral_eq_integral_of_forall_compl_eq_zero h0,
      integral_map hz.aemeasurable mF.aestronglyMeasurable, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure] at h4
    simp only [NNReal.smul_def, NNReal.coe_natCast, Complex.real_smul] at h4
    exact h4
  ext E hE
  have m2 : Measurable Φ := hΦ.mono (countField_le _) le_rfl
  rw [Measure.map_apply (m2.comp (zoom_meas t σ)) hE, Measure.map_apply m2 hE, preimage_comp]
  obtain ⟨D, hD, e⟩ := hΦ hE
  rw [← e]
  have h1 := congrArg (fun m => m D) key
  rwa [Measure.map_apply (Measurable.of_eval hX) hD, Measure.map_apply (Measurable.of_eval hY) hD]
    at h1

/-- **The law of the data in the window.** -/
theorem Part.law (h : Part f g n n' t σ a b) (hf : Density f) (hg : H1Density g) {α : Type*}
    [MeasurableSpace α] {Φ : Batch → α}
    (hΦ : Measurable[countField (Ico (t + σ * a) (t + σ * b))] Φ) :
    (poissonSample (law f) n).map (Φ ∘ zoom t σ) = (poissonSample (densLaw g) n').map Φ := by
  have := hf.prob
  have := hg.prob
  exact law_of_intensity (h.intensity hf hg) hΦ

/-- The target `g` for the size `n'` is another target for the size `n`. -/
def resize (g : ℝ → ℝ) (n n' : ℕ) (y : ℝ) : ℝ := n' / n * g y

theorem Part.scaled (h : Part f g n n' t σ a b) :
    Normal.Scaled f (resize g n n') t σ a b := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h.size.ne'
  refine ⟨h.pos, fun x hx => ?_⟩
  have h1 := h.eq x hx
  simp only [resize]
  field_simp
  linarith

theorem zoomed_resize (hn : 0 < n) (hn' : 0 < n') (hl : 0 ≤ l) (hr : r ≤ 1) :
    Zoomed (resize g n n') g n n' 0 1 l r := by
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨hn, hn', one_pos, hl, hr, by simpa, by simpa, fun x _ => ?_⟩
  simp only [resize, zero_add, one_mul, mul_one]
  field_simp

theorem zoom_one (w : Batch) : zoom 0 1 w = w := by
  simp [zoom]

/-- **The cost of a partition** and of its image, as in `Zoomed.cost`. For a part `[l,r]` of the
window use `Part.mono`. -/
theorem Part.cost (h : Part f g n n' t σ a b) {C : OracleCount.Bins}
    (hC : OracleCount.FreePartition C) (w : Batch) : winCost f n w (C.image (affBin a b)) =
      σ * n' / n * winCost g n' (zoom t σ w)
        (C.image (affBin (t + σ * a) (t + σ * b))) := by
  rw [h.scaled.cost h.lt hC w, (zoomed_resize (g := g) h.size h.size' h.low h.high).cost le_rfl
    (zoom_mono (t := t) h.pos h.lt) le_rfl hC]
  simp only [zoom_one, zero_add, one_mul]
  ring

/-- **The counts of the window are the same.** -/
theorem Part.win (h : Part f g n n' t σ a b) {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}
    (hw : IsWin win) : win f n a b = win g n' (t + σ * a) (t + σ * b) ∘ zoom t σ := by
  rw [h.scaled.win hw h.lt n]
  have h1 := (zoomed_resize (g := g) h.size h.size' h.low h.high).win_eq hw le_rfl
    (zoom_mono (t := t) h.pos h.lt) le_rfl
  rw [h1]
  funext w
  simp only [Function.comp, zoom_one, zero_add, one_mul]

end TameBins.Zone.Map
