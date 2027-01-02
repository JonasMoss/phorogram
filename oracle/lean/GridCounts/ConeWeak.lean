module
public import GridCounts.ConeHits
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic

/-! # Weak convergence suffices for the moving coarse trial

For oracle/notes/ratio-one-general.md, §3, Lemma 1, step 1. Take the
interior of each tail intersection of successes. These fixed open sets
increase and cover the strict Brownian event. Portmanteau then gives a
common success lower bound under weak convergence, without a coupling.
-/

open Set Filter MeasureTheory ProbabilityTheory Real OracleCount.PseudoRegular
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

local notation "Path" => C(unitInterval, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

theorem weak_moving_success {ν : ℕ → ProbabilityMeasure Path} {μ : ProbabilityMeasure Path}
    {p : ℝ} (hp : 0 < p) (hν : Tendsto ν atTop (𝓝 μ)) {S : ℕ → Set Path}
    (hm : p < (μ : Measure Path).real (⋃ n : ℕ, interior (⋂ m ≥ n, S m))) :
    ∀ᶠ n in atTop, (ν n : Measure Path).real (S n)ᶜ ≤ 1-p := by
  let G := fun n : ℕ => interior (⋂ m ≥ n, S m)
  have mono : Monotone G := by
    intro i j hij
    exact interior_mono (iInter₂_mono' fun m h => ⟨m,hij.trans h,Subset.rfl⟩)
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure Path) _)).comp
    (tendsto_measure_iUnion_atTop (μ := (μ : Measure Path)) mono)
  obtain ⟨n,hn⟩ := (hlim.eventually (lt_mem_nhds hm)).exists
  have hlow : ENNReal.ofReal p < (μ : Measure Path) (G n) :=
    (ENNReal.ofReal_lt_iff_lt_toReal hp.le (measure_ne_top _ _)).mpr hn
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν
    (show IsOpen (G n) from isOpen_interior)
  filter_upwards [eventually_ge_atTop n,eventually_lt_of_lt_liminf (hlow.trans_le hport)]
    with m hnm hmass
  have hs : G n ⊆ S m := interior_subset.trans (iInter₂_subset m hnm)
  refine (measureReal_mono (compl_subset_compl.mpr hs)).trans ?_
  rw [measureReal_compl isOpen_interior.measurableSet,probReal_univ]
  exact sub_le_sub_left ((ENNReal.ofReal_lt_iff_lt_toReal hp.le (measure_ne_top _ _)).mp hmass).le _

end OracleCount.GridCone
