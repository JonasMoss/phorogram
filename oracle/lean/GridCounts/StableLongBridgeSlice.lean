module
public import GridCounts.StableLongBridgeBand
import Mathlib.Tactic

/-! # One-site estimates on a bridge after an exterior event

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Condition on all samples through b and from c onwards. The rule selecting
the split-strip center may use the entire exterior trace.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {b c z r v η : ℝ} {E : Set (ℝ → ℝ)} {f : (ℝ → ℝ) → ℝ}

def longBridgeStrip (b c z r : ℝ) (f : (ℝ → ℝ) → ℝ) :=
  {p | |linePath p z - linePath p 0 - f (outsideTrace b c p)| ≤ r}

theorem measurableSet_longBridgeStrip (hf : Measurable f) (b c z r : ℝ) :
    MeasurableSet (longBridgeStrip b c z r f) :=
  measurableSet_le (by have := measurable_outsideTrace b c; unfold linePath; fun_prop) measurable_const

private theorem band_slice {A B : ℝ} (hb : 0 ≤ b) (hz : b < z) (hc : z < c)
    (he : MeasurableSet E) (hf : Measurable f) (r : ℝ)
    (h : ∀ W ∈ E,
      let P := gaussianReal (splitChord W z b c) ((z-b)*(c-z)/(c-b)).toNNReal
      A ≤ P.real {y | |y-f W| ≤ r} ∧ P.real {y | |y-f W| ≤ r} ≤ B) :
    lineLaw.real (outsideTrace b c ⁻¹' E)*A ≤
      lineLaw.real (outsideTrace b c ⁻¹' E ∩ longBridgeStrip b c z r f) ∧
    lineLaw.real (outsideTrace b c ⁻¹' E ∩ longBridgeStrip b c z r f) ≤
      lineLaw.real (outsideTrace b c ⁻¹' E)*B := by
  let X := outsideTrace b c
  let S := {q : (ℝ → ℝ) × ℝ | q.1 ∈ E ∧ |q.2-f q.1| ≤ r}
  have hS : MeasurableSet S := (he.preimage measurable_fst).inter
    (measurableSet_le (show Measurable (fun q : (ℝ → ℝ) × ℝ => |q.2-f q.1|) by fun_prop) measurable_const)
  let μ := lineLaw.map X
  let g (W) := (gaussianReal (splitChord W z b c) ((z-b)*(c-z)/(c-b)).toNNReal).real
    {y | (W,y) ∈ S}
  have hi : Integrable g μ := slide_bridge_integrable hb hz hc S hS
  have hp (W) : E.indicator (fun _ => A) W ≤ g W ∧ g W ≤ E.indicator (fun _ => B) W := by
    by_cases hw : W ∈ E
    · simpa [g,S,hw,Set.indicator] using h W hw
    simp [g,S,hw,Set.indicator]
  have hm : μ.real E = lineLaw.real (outsideTrace b c ⁻¹' E) := by
    rw [measureReal_def,measureReal_def,Measure.map_apply (measurable_outsideTrace b c) he]
  have h₁ := integral_mono ((integrable_const _).indicator he) hi fun w => (hp w).1
  have h₂ := integral_mono hi ((integrable_const _).indicator he) fun w => (hp w).2
  rw [integral_indicator_const _ he,smul_eq_mul,hm] at h₁ h₂
  rw [show outsideTrace b c ⁻¹' E ∩ longBridgeStrip b c z r f =
    {p | (outsideTrace b c p,linePath p z-linePath p 0) ∈ S} from rfl,slide_bridge_mass hb hz hc S hS]
  exact ⟨h₁,h₂⟩

theorem longBridge_slice_lower (hb : 0 ≤ b) (hz : b < z) (hc : z < c)
    (he : MeasurableSet E) (hf : Measurable f) (hr : 0 ≤ r) (hη : η ≤ 1)
    (ht : 2*(z-b) ≤ c-b)
    (hd : ∀ W ∈ E, (|f W-splitChord W z b c|+r)^2 ≤ η*(z-b)) :
    lineLaw.real (outsideTrace b c ⁻¹' E) * ((1-η)*longBridgeWeight r (z-b)) ≤
      lineLaw.real (outsideTrace b c ⁻¹' E ∩ longBridgeStrip b c z r f) := by
  have hv := sub_pos.mpr (hz.trans hc)
  have hu := sub_pos.mpr hz
  refine (band_slice (B:=1) hb hz hc he hf r (fun W hW =>
    ⟨longBridge_band_lower hr hu ?_ ?_ hη (hd W hW),measureReal_le_one⟩)).1
  · rw [le_div_iff₀ hv]
    linarith only [mul_le_mul_of_nonneg_left ht hu.le]
  rw [div_le_iff₀ hv]
  exact mul_le_mul_of_nonneg_left (by linarith) hu.le

theorem longBridge_slice_upper (hb : 0 ≤ b) (hz : b < z) (hc : z < c)
    (he : MeasurableSet E) (hf : Measurable f) (hr : 0 ≤ r) (hη : η < 1)
    (hη' : 0 ≤ η) (ht : z-b ≤ η*(c-b)) :
    lineLaw.real (outsideTrace b c ⁻¹' E ∩ longBridgeStrip b c z r f) ≤
      lineLaw.real (outsideTrace b c ⁻¹' E) * ((1-η)⁻¹*longBridgeWeight r (z-b)) := by
  have hv := sub_pos.mpr (hz.trans hc)
  have hu := sub_pos.mpr hz
  refine (band_slice (A:=0) hb hz hc he hf r (fun _ _ =>
    ⟨measureReal_nonneg,longBridge_band_upper hr hu hη ?_ _ _⟩)).2
  rw [le_div_iff₀ hv,mul_comm ((1-η)^2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hu.le
  have h₁ : (1-η)^2 ≤ 1-η := by nlinarith
  linarith only [ht,mul_le_mul_of_nonneg_right h₁ hv.le]

end OracleCount.GridCone
