module

public import PseudoRegular.LogMenu
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open BudgetPilot (Rule)

/-- The iterated sample statement. The threshold for n may depend on
the ratio and on its approximating budget sequence. -/
theorem small_starts {f T : ℝ → ℝ} (hp : LargePrice) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hm : Maximizes f T)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ (B : Rule) (K : ℕ → ℕ), Placed B f K (T l) →
    (∀ᶠ n in atTop, Integrable (fun X => |(startsIn u v (B n (K n) X):ℝ)/scale n -
      ∫ x in u..v, startDens f (T l) x|) (sampleLaw f n)) →
    ∀ᶠ n : ℕ in atTop, (∫ X, |(startsIn u v (B n (K n) X):ℝ)/scale n/l -
      (∫ x in Ico u v, smallWeight f x / smallB f ∂unitVol)| ∂sampleLaw f n) < ε := by
  have := h.prob
  filter_upwards [self_mem_nhdsWithin,(hm.placement hp h hne).eventually_lt_const (half_pos he)]
    with l hl hlim
  have hl0 : 0 < l := hl
  have ht := (hm l hl).1
  let m := ∫ x in u..v, startDens f (T l) x
  let z := ∫ x in Ico u v, smallWeight f x / smallB f ∂unitVol
  have hloc : |m/l-z| < ε/2 := by
    have hm' : m = ∫ x in Ico u v, startDens f (T l) x ∂unitVol := by
      unfold m
      rw [← startDens_part f _ hu huv hv]
      exact integral_congr_ae (ae_restrict_of_ae (startDens_ae f _))
    let D := fun x => startDens f (T l) x/l-smallWeight f x/smallB f
    have i1 := (startDens_int h ht).div_const l
    have i2 := (smallWeight_int h).div_const (smallB f)
    have hd : m/l-z = ∫ x in Ico u v, D x ∂unitVol := by
      unfold z D
      rw [integral_sub i1.restrict i2.restrict, integral_div,integral_div,hm']
    rw [hd]
    exact abs_integral_le_integral_abs.trans_lt
      ((setIntegral_le_integral (i1.sub i2).abs (ae_of_all _ fun x => abs_nonneg _) ).trans_lt hlim)
  intro B K hB hiB
  have htend := ((hB u v hu huv hv).1).div_const l
  rw [zero_div] at htend
  filter_upwards [htend.eventually_lt_const (half_pos he),hiB] with n hn hi'
  let Y := fun X => (startsIn u v (B n (K n) X):ℝ)/scale n
  let D := fun X => |Y X-m|/l
  have hi : Integrable D (sampleLaw f n) := hi'.div_const l
  refine lt_of_le_of_lt (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (hi.add (integrable_const |m/l-z|)) (ae_of_all _ fun X => ?_)) ?_
  · change |Y X/l-z| ≤ D X + |m/l-z|
    refine (abs_sub_le _ (m/l) _).trans ?_
    rw [← sub_div,abs_div,abs_of_pos hl0]
  · rw [integral_add' hi (integrable_const _),integral_const,probReal_univ,one_smul]
    unfold D Y m
    rw [integral_div]
    exact (add_lt_add hn hloc).trans_eq (add_halves ε)

end OracleCount.PseudoRegular
