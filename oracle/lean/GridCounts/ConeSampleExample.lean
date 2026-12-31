module
public import GridCounts.ConeSampleSelect
import Mathlib.Tactic

/-! # The sample lemma for the linear density

For oracle/notes/ratio-one-general.md, §3, Lemma 1. The density 1/2+x
is eligible at every location with reference slope one. For example,
the integer grid of size floor(n^(2/3)) satisfies both growth conditions.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem linear_sample_rate {δ : ℝ} (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SampleRate linearLaw density δ C c := by
  have : IsProbabilityMeasure (densLaw density) := inferInstanceAs (IsProbabilityMeasure linearLaw)
  exact sample_common_rate (f := density) (by unfold density; fun_prop)
    (fun x hx => by unfold density; linarith [hx.1]) hδ

theorem linear_physical_slope (A B : ℝ) : PhysicalSlope A B 1 density := by
  refine ⟨by unfold density; fun_prop, by unfold density; fun_prop, ?_⟩
  intro x _
  have hd : HasDerivAt density 1 x := (hasDerivAt_id' x).const_add _
  rw [hd.deriv]
  norm_num

def cubeTime (n : ℕ) : ℝ := (n:ℝ)^(1/3:ℝ)

theorem cubeTime_cube (n : ℕ) : cubeTime n ^ 3 = (n:ℝ) := by
  simpa [cubeTime] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) n)
    (by decide : (3:ℕ) ≠ 0)

theorem integer_sample_regime :
    SampleRegime cubeTime (fun n => (⌊cubeTime n ^ 2⌋₊:ℝ)) := by
  have ht : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have he : ∀ᶠ n in atTop, 1 < cubeTime n := ht.eventually (eventually_gt_atTop 1)
  have hp : ∀ᶠ n in atTop, 0 < (⌊cubeTime n ^ 2⌋₊:ℝ) := by
    filter_upwards [he] with n hn
    exact Nat.cast_pos.mpr (Nat.floor_pos.mpr (by nlinarith))
  refine ⟨Eventually.of_forall cubeTime_cube,he.mono (fun n hn => by linarith),hp,?_,?_⟩
  · refine tendsto_atTop_mono' _ ?_ (ht.atTop_mul_const (by norm_num : (0:ℝ) < 1/2))
    filter_upwards [ht.eventually (eventually_ge_atTop 2)] with n hn
    apply (le_div_iff₀ (by linarith : 0 < cubeTime n)).mpr
    nlinarith [Nat.lt_floor_add_one (cubeTime n ^ 2)]
  · refine tendsto_atTop_mono' _ ?_ ht
    filter_upwards [hp,he] with n hn hn'
    apply (le_div_iff₀ hn).mpr
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le (sq_nonneg (cubeTime n)))
      (zero_le_one.trans hn'.le)).trans_eq (by rw [← cubeTime_cube n]; ring)

end OracleCount.GridCone
