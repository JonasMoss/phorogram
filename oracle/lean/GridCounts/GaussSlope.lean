module
public import GridCounts.CostSlope
public import GridCounts.GaussRate
public import KernelSlope.OscRates
import Mathlib.Tactic

/-! # Uniform consistency of the cutoff slope at the grid scale

For oracle/notes/ratio-one-general.md, §5, Step 2, (5.2)–(5.3).
Multiplication by the square root of the grid density still leaves
a vanishing cutoff error. The same event works at every interior point.
-/

open MeasureTheory Set Filter Real
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

theorem gauss_cut_slope {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
    {b G : ℕ → ℝ} {q r ζ ε : ℝ} (hr : ReflectedRates f b G q r)
    (hb : FifthRange b) (hg : SampleRegime cubeTime G) (hz : 0 < ζ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ bad : Set (Fin n → ℝ), MeasurableSet bad ∧
      (iidLaw (densLaw f) n).real bad ≤ 8/(n:ℝ) ∧
      ∀ X ∉ bad, ∀ {x : ℝ} {χ : ℝ → ℝ}, x ∈ Icc ζ (1-ζ) → LocalCutoff ζ x χ →
        √(G n/cubeTime n) * |cutSlope χ (b n) x X - deriv f x| ≤ ε := by
  filter_upwards [hr hz zero_lt_one (half_pos he),
    reflected_cutoff_error hz hb.bandwidth.1 hb.log_small hb.bandwidth.2,
    (gauss_grid_rate hg).eventually (gt_mem_nhds (half_pos he)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1] with n hn hc hg' hn'
  obtain ⟨U,hm,hu,hs⟩ := hn.2
  obtain ⟨Z,hmZ,hz0,hZ⟩ := step_support f n
  refine ⟨U ∪ Z,hm.union hmZ,(measureReal_union_le _ _).trans ?_,?_⟩
  · rwa [hz0,add_zero]
  intro X hX x χ hx hχ
  have h₁ := hc hx hχ X (hZ X (fun h => hX (.inr h)))
  rw [abs_sub_comm] at h₁
  have h₂ := (hs X (fun h => hX (.inl h))).1 x hx
  have ht : 1 ≤ cubeTime n := one_le_rpow hn' (by norm_num)
  have hpow : cubeTime n ≤ (n:ℝ)^10 := by
    rw [← cubeTime_cube n, ← pow_mul]
    exact le_self_pow₀ ht (by decide)
  refine (mul_le_mul_of_nonneg_left
    ((abs_sub_le _ _ _).trans (add_le_add_left h₁ _)) (sqrt_nonneg _)).trans ?_
  rw [mul_add, mul_one_div]
  exact (add_le_add ((div_le_div_of_nonneg_left (sqrt_nonneg _) (zero_lt_one.trans_le ht)
    hpow).trans (le_of_lt hg')) h₂).trans_eq (add_halves ε)

end OracleCount.GridCone
