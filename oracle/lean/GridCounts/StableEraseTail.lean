module
public import GridCounts.StableEraseLimit
import Mathlib.Tactic

/-! # Sites where many shifts fail

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the summed failure probabilities to bound the number of sites
where a prescribed fraction of shifts would force selection.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def failedShifts (k n : ℕ) (u H z : ℝ) (p : Path × Path) :=
  (Finset.univ : Finset (Fin n)).filter fun a => p ∈ eraseEvent k u H z a.val

def hardSite (k n : ℕ) (u H η z : ℝ) : Set (Path × Path) :=
  {p | η*n < ((failedShifts k n u H z p).card:ℝ)}

variable {k n : ℕ} {u η : ℝ}

private theorem shift_sum_eq (k n : ℕ) (u H z : ℝ) :
    (fun p => ((failedShifts k n u H z p).card:ℝ)) =
      fun p => ∑ a : Fin n, (eraseEvent k u H z a.val).indicator (fun _ => (1:ℝ)) p := by
  ext p
  simp [failedShifts,Set.indicator]

theorem measurableSet_hardSite (k n : ℕ) (hu : 0 < u) (H η z : ℝ) :
    MeasurableSet (hardSite k n u H η z) := by
  apply measurableSet_lt measurable_const
  rw [shift_sum_eq]
  exact Finset.measurable_sum _ fun a _ =>
    measurable_const.indicator (measurableSet_eraseEvent k hu H z _)

theorem hardSite_le (hu : 0 < u) (H η z : ℝ) :
    lineLaw.real (hardSite k n u H η z)*(η*n) ≤
      ∑ a : Fin n, lineLaw.real (eraseEvent k u H z a.val) := by
  have hm := measurableSet_hardSite k n hu H η z
  let f (a : Fin n) := (eraseEvent k u H z a.val).indicator (fun _ => (1:ℝ))
  have hi (a : Fin n) (_ : a ∈ Finset.univ) : Integrable (f a) lineLaw :=
    (integrable_const _).indicator (measurableSet_eraseEvent k hu H z _)
  rw [← smul_eq_mul,← integral_indicator_const _ hm]
  refine (integral_mono ((integrable_const _).indicator hm) (integrable_finsetSum _ hi)
    ?_).trans ?_
  · intro p
    dsimp only [f]
    rw [← congrFun (shift_sum_eq k n u H z) p,Set.indicator]
    split
    · exact le_of_lt (by assumption)
    · exact Nat.cast_nonneg _
  · rw [integral_finsetSum _ hi]
    exact le_of_eq (Finset.sum_congr rfl fun a _ =>
      integral_indicator_one (μ := lineLaw) (measurableSet_eraseEvent k hu H z a.val))

theorem stable_erase_tail {ε q : ℝ} (hε : 0 < ε) (hη : 0 < η) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ A > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ hu : 0 < u, ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u →
        let t := (1/u)^((1:ℝ)/5)
        lineLaw.real {p | ε*((k:ℝ)*u)*t <
          ((activeSites k hu (hardSite k n u (A/t^4) η) p).card:ℝ)} ≤ q := by
  obtain ⟨C,_,h⟩ := stable_erase
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (C/(q*ε*η))] with n hn hn' A hA
  filter_upwards [h A hA n hn] with u h hu k hk hl t
  have ht : 0 < t := by unfold t; positivity
  refine activeSites_tail k hu (by positivity) (measurableSet_hardSite k n hu _ _) ?_
  apply le_of_mul_le_mul_right _ (show 0 < η*n by positivity)
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun z _ => hardSite_le hu (A/t^4) η z)).trans
    ((h hu k hk hl).trans ?_)
  rw [show q*(ε*((k:ℝ)*u)*t)*(η*n) = (n*(q*ε*η))*((k:ℝ)*u)*t by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by positivity : 0 < q*ε*η)).mp hn') (by positivity)) ht.le

end OracleCount.GridCone
