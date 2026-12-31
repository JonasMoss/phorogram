module
public import GridCounts.StableAnchorTransfer
public import GridCounts.StableAnchorCount
public import GridCounts.StableAnchorCover
import Mathlib.Tactic

/-! # A common knot at every large slope change

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Fix the window bound R. At loss c q T²√T L u, the probability that
any two near optimizers disagree on a knot of turn at least T is at
most q. The mesh range works for every threshold T in (0,1].
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_anchor {R : ℝ} (hR : 1 ≤ R) :
    ∃ c > (0:ℝ), ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ T : ℝ, 0 < T → T ≤ 1 →
        let L := (k:ℝ)*u
        lineLaw.real {p | ¬commonTurns k u T (c*q*(T^2*√T)*L*u) p} ≤ q := by
  obtain ⟨C,hC,h⟩ := anchorUsed_sum R hR
  have hp := zero_lt_one.trans_le hR
  refine ⟨anchorFactor R C,anchorFactor_pos hR hC,fun q hq hq' => ?_⟩
  filter_upwards [h,Ioo_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num),
    Ioo_mem_nhdsGT (show (0:ℝ) < q/(2560000*R) by positivity)]
    with u h hu hu' k hk hl hr T hT hT'
  obtain ⟨n,hn,hn',hc⟩ := anchor_scale hR hC hq hq' hT hT' hl hr hu.1
  let γ := anchorFactor R C*q*(T^2*√T)*((k:ℝ)*u)*u
  have hg : 0 ≤ γ := by
    have := anchorFactor_pos hR hC
    have := hu.1
    unfold γ
    positivity
  have bound (σ : ℝ) (hσ : |σ| = 1) : lineLaw.real (anchorEvent k hu.1 T σ γ) ≤ q/2 := by
    have hs := anchor_cutoff hT hT' hu.1 hu.2.le
    have he := anchor_compare k hu.1 hT (by positivity) hn hσ hg hc hs
    refine anchor_event_le hu.1 he ?_ (anchor_tail hR hu.1 hu'.2.le hl hr)
    exact (mul_le_mul_of_nonneg_left (h hu.1 k hk hl hr T hT hT') (by positivity)).trans hn'
  exact (measureReal_mono (anchor_cover k hu.1 T γ)).trans ((measureReal_union_le _ _).trans
    ((add_le_add (bound 1 (by norm_num)) (bound (-1) (by norm_num))).trans_eq (add_halves q)))

end OracleCount.GridCone
