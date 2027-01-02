module
public import GridCounts.JumpLLN
public import GridCounts.JumpMomentBound
import Mathlib.Tactic

/-! # A single signed count on a long Gaussian window

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
State the existing law of large numbers as an exceptional-set bound.
The price can depend on the mesh. The exceptional set can depend
on the price.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def bridgeRate (u β : ℝ) := (u^3)^(-(4:ℝ)/15)*latticePsi (u^3) β

theorem bridgeRate_mul {u : ℝ} (hu : 0 < u) (β : ℝ) (n : ℕ) :
    bridgeRate u β * (n*u) * (1/u)^((1:ℝ)/5) = n*latticePsi (u^3) β := by
  let t := (1/u)^((1:ℝ)/5)
  obtain ⟨h5,_,h4⟩ := jump_units hu (show t = _ from rfl)
  unfold bridgeRate
  rw [h4]
  change _ * _ * t = _
  linear_combination n*latticePsi (u^3) β*h5

theorem stable_bridge_lln {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ β : ℝ, |β| ≤ 1 → ∀ k : ℕ,
      (m:ℝ) ≤ (k:ℝ)*u →
      let L := ((m*k:ℕ):ℝ)*u
      let t := (1/u)^((1:ℝ)/5)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        |(lineBins (m*k) u β p:ℝ) - bridgeRate u β*L*t| ≤ ε*L*t := by
  obtain ⟨C,hC,hc⟩ := jump_lln
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((C/(q*ε))^2)),
    eventually_gt_atTop (0:ℕ)] with m hm hm'
  have hb := mul_lt_mul_of_pos_right ((div_lt_iff₀ (mul_pos hq hε)).mp
    (lt_sqrt_of_sq_lt hm)) (sqrt_pos.mpr (Nat.cast_pos.mpr hm' : (0:ℝ) < m))
  rw [mul_right_comm _ (q*ε),Real.mul_self_sqrt (Nat.cast_nonneg m)] at hb
  filter_upwards [hc,self_mem_nhdsWithin] with u hc hu β hβ k hl
  change 0 < u at hu
  have hk : 0 < k := Nat.cast_pos.mp (pos_of_mul_pos_left
    ((Nat.cast_pos.mpr hm').trans_le hl) hu.le)
  let n := m*k
  have hn : 0 < n := Nat.mul_pos hm' hk
  let L := (n:ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  let c := (n:ℝ)*latticePsi (u^3) β
  let E := {p | ε*L*t < |(lineBins n u β p:ℝ) - c|}
  have he : MeasurableSet E := measurableSet_lt measurable_const
    ((((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_lineBins hn hu β)).sub measurable_const).abs)
  refine ⟨E,?_,?_⟩
  · have ht : 0 < t := by unfold t; positivity
    apply le_of_mul_le_mul_right _ (show 0 < ε*L*t by unfold L; positivity)
    rw [← smul_eq_mul,← integral_indicator_const (ε*L*t) he]
    refine (integral_mono ((integrable_const _).indicator he)
      ((integrable_lineBins hn hu β).sub (integrable_const c)).abs ?_).trans
        ((hc β hβ m k hm' hl).trans ?_)
    · intro p
      by_cases hp : p ∈ E
      · rw [Set.indicator_of_mem hp]
        exact le_of_lt hp
      rw [Set.indicator_of_notMem hp]
      exact abs_nonneg _
    · unfold L n
      rw [Nat.cast_mul]
      unfold t at *
      linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hb
        (show 0 < (k:ℝ)*u by positivity)) ht]
  · intro p hp
    rw [bridgeRate_mul hu]
    exact le_of_not_gt hp

end OracleCount.GridCone
