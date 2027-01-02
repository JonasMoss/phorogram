module

public import PseudoRegular.LocalBias
import Mathlib.Tactic

/-! Uniform bias expansion. The error is summed in absolute value and
divided by the square of each cell's own width. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {f : ℝ → ℝ} {B : Bins} {P : ℕ → Bins}

def biasError (f : ℝ → ℝ) (e : ℝ × ℝ) :=
  |popBias f e / width e ^ 2 - cellInt (energy f) e / 12|

theorem biasError_limit (h : H1Density f) (hb : ∀ n, FreePartition (P n)) (hm : Fine P) :
    Tendsto (fun n => ∑ e ∈ P n, biasError f e) atTop (𝓝 0) := by
  let A := fun n x => avg (energy f) (atBin (P n) x)
  let D := fun n x => |normalized f (atBin (P n) x) - A n x / 12|
  have ha : IntervalIntegrable (energy f) volume 0 1 := h.sq
  have ia (n) : Integrable (A n) base := (step_integral (hb n) (avg (energy f))).1
  have la := avg_limit hb hm ha
  have hi : Tendsto (fun n => ∫ x, D n x ∂base) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂base)) := by
    refine SharpRisk.pratt (φ := D) (φ' := fun _ => 0) (G := A) (G' := energy f)
      ?_ ia (base_int ha) (fun _ => ae_of_all _ fun _ => abs_nonneg _) ?_ ?_ la ?_
    · exact fun n => (step_integral (hb n) (fun e =>
        |normalized f e - avg (energy f) e / 12|)).1.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      have he := (atBin_spec (hb n) hx).1
      obtain ⟨h1,h2⟩ := energy_bound h (hb n) he
      unfold D A
      rw [abs_le]
      constructor <;> linarith
    · filter_upwards [la,normalized_limit h hb hm] with x hx hy
      simpa only [sub_self,abs_zero] using (hy.sub (hx.div_const 12)).abs
    · exact tendsto_const_nhds.congr fun n => (int_avg (hb n) ha).symm
  rw [integral_zero] at hi
  refine hi.congr fun n => ?_
  rw [show D n = fun x => (fun e => |normalized f e - avg (energy f) e / 12|)
    (atBin (P n) x) from rfl, (step_integral (hb n) _).2]
  refine Finset.sum_congr rfl fun e he => ?_
  have hw := width_pos (hb n) he
  change width e * |popBias f e / width e ^ 3 - cellInt (energy f) e / width e / 12| = _
  rw [← abs_of_pos hw, ← abs_mul, abs_of_pos hw, biasError]
  congr 1
  field_simp

theorem biasError_uniform (h : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B, FreePartition B → (∀ e ∈ B, width e < δ) →
      ∑ e ∈ B, biasError f e < ε := by
  by_contra! hn
  choose P hp hw he using fun n : ℕ => hn (1/((n:ℝ)+1)) (by positivity)
  have hm : Fine P := by
    intro d hd
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hd]
      with n hnd e hmem using (hw n e hmem).trans hnd
  exact hε.not_ge (ge_of_tendsto' (biasError_limit h hp hm) he)

theorem bias_expansion (h : H1Density f) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ B, FreePartition B → (∀ e ∈ B, T * width e ≤ b) →
      ∑ e ∈ B, |T^2 * popBias f e - (T*width e)^2 * cellInt (energy f) e / 12| < ε := by
  obtain ⟨δ,hδ,herr⟩ := biasError_uniform h (div_pos hε (pow_pos hb 2))
  filter_upwards [eventually_gt_atTop (b/δ)] with T ht B hB hw
  have ht' := (div_lt_iff₀ hδ).mp ht
  have ht0 := (div_pos hb hδ).trans ht
  have he := herr B hB (fun e he => lt_of_mul_lt_mul_left ((hw e he).trans_lt ht') ht0.le)
  rw [lt_div_iff₀ (pow_pos hb 2),Finset.sum_mul] at he
  refine lt_of_le_of_lt (Finset.sum_le_sum fun e hem => ?_) he
  have hp := width_pos hB hem
  have eq : |T^2 * popBias f e - (T*width e)^2 * cellInt (energy f) e / 12| =
      biasError f e * (T*width e)^2 := by
    rw [biasError,← abs_of_nonneg (sq_nonneg (T*width e)) ,← abs_mul, abs_of_nonneg (sq_nonneg (T*width e))]
    congr 1
    field_simp
  rw [eq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hw e hem) 2) (abs_nonneg _)

end OracleCount.PseudoRegular
