module
public import GridCounts.ConeMeshValley
public import GridCounts.ConeSupport
import Mathlib.Tactic

/-! # A sharp Brownian minimum with positive probability

Lemma 1 of oracle/notes/ratio-one-general.md, step 1. First choose the
probability of a fixed unit-time valley. Then choose its scale so small
that a cone of the required physical slope costs less than half that mass.
-/

open Set MeasureTheory ProbabilityTheory Real OracleCount.PseudoRegular
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

local notation "Path" => C(unitInterval, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- The window has duration c². Its normalized path has unit duration. -/
def centralEvent (c : ℝ) : Set Path :=
  (fun f => c⁻¹ • f) ⁻¹' (valleyEvent ∩ sharp (600002*c))

theorem central_meas (c : ℝ) : MeasurableSet (centralEvent c) :=
  (valley_meas.inter (sharp_closed _).measurableSet).preimage (by fun_prop)

private theorem central_scale (h : IsBrownianReal W P) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    P (windowMk h a (c^2) ⁻¹' centralEvent c) =
      P (windowMk h 0 1 ⁻¹' (valleyEvent ∩ sharp (600002*c))) := by
  have h1 := windowMk_law h (a := 0) (d := 1) le_rfl zero_lt_one
  simp only [sqrt_one,one_smul,Measure.map_id'] at h1
  rw [← Measure.map_apply (windowMk_meas _ _ _) (central_meas c),
    windowMk_law h ha (sq_pos_of_pos hc), sqrt_sq hc.le,
    ← h1, Measure.map_apply (by fun_prop) (central_meas c)]
  have he : (fun f : Path => c • f) ⁻¹' centralEvent c = valleyEvent ∩ sharp (600002*c) := by
    ext f
    simp [centralEvent, inv_smul_smul₀ hc.ne']
  rw [he,Measure.map_apply (windowMk_meas _ _ _)
    (valley_meas.inter (sharp_closed _).measurableSet)]

theorem central_positive (h : IsBrownianReal W P) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/10^25 ∧
      ∀ a : ℝ, 0 ≤ a → 0 < P (windowMk h a (c^2) ⁻¹' centralEvent c) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let X := windowMk h 0 1
  let p := P.real (X ⁻¹' valleyEvent)
  have hp : 0 < p := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    have hs := window_support h (a := 0) (d := 1) (e := 1) le_rfl zero_lt_one zero_lt_one
      (f := valley) (by unfold valley; fun_prop) (by norm_num [valley])
    simpa only [p, X, valleyEvent, preimage_ofPred_eq, one_mul] using hs.ne'
  let D : ℝ := 800*(96*(2:ℝ)^2)^5
  have hD : 0 < D := by unfold D; positivity
  let c := min (1/10^25) (p/(2*D*600002))
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hu : c ≤ 1/10^25 := min_le_left _ _
  have herr : D*(600002*c) < p := by
    have hsmall := (le_div_iff₀ (by positivity : 0 < 2*D*600002)).mp
      (show c ≤ p/(2*D*600002) from min_le_right _ _)
    linarith only [hp,hsmall]
  have hf : P.real (X ⁻¹' (valleyEvent \ sharp (600002*c))) ≤ D*(600002*c) := by
    apply valley_failure (by linarith only [hu])
    intro m hm
    have he := window_bad h (a := 0) (c := 1) le_rfl zero_lt_one hm
      (N := 128*m) le_rfl (l := 600002*c) (by positivity)
    simpa only [X, D, one_pow, inv_one, one_smul] using! he
  refine ⟨c,hc,hu,fun a ha => ?_⟩
  rw [central_scale h ha hc]
  have hs := measureReal_union_le (μ := P) (X ⁻¹' (valleyEvent ∩ sharp (600002*c)))
    (X ⁻¹' (valleyEvent \ sharp (600002*c)))
  rw [← preimage_union,inter_union_sdiff] at hs
  have hpos : 0 < P.real (X ⁻¹' (valleyEvent ∩ sharp (600002*c))) := by
    change p ≤ _ at hs
    linarith only [hs,hf,herr]
  exact (ENNReal.toReal_pos_iff.mp hpos).1

end OracleCount.GridCone
