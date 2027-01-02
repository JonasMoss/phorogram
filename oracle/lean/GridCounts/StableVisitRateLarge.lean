module
public import GridCounts.StableVisitLargeComparison
import Mathlib.Tactic

/-! # A jump must survive every fixed absolute cutoff

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Only terms exceeding both the absolute and relative thresholds
are counted. The conclusion still holds for every admissible trimming.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_rate_large {ε M q : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hq : 0 < q) :
    ∃ c > (0:ℝ), ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R →
    ∃ C > (0:ℝ), ∃ Q > (0:ℝ), ∃ K > (0:ℝ), ∃ J > (0:ℝ), ∃ H > (0:ℝ),
    ∃ κ > (0:ℝ), ∃ v > (0:ℝ), ∃ η > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ (k : ℕ) [NeZero (m*k)], (m:ℝ) ≤ (k:ℝ)*u → ((m*k:ℕ):ℝ)*u ≤ R →
        ∀ h : ℝ, 0 < h → h ≤ a →
        12*ε < (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h)-latticePsi (u^3) h) →
        let t := (1/u)^((1:ℝ)/5)
        let L := ((m*k:ℕ):ℝ)*u
        ∃ σ : ℝ, |σ| = 1 ∧ ∀ Z : Set (Path × Path), MeasurableSet Z →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, p ∉ Z → ∃ w ∉ Z,
          visitLargeComparison (m*k) u (Q/t^2) K (J*t) H κ (linePrice u v) (ε*L*t)
            (C*t) (c*t) σ M η p w := by
  obtain ⟨c,hc,hb⟩ := visit_large_budget hε hM
  refine ⟨c,hc,?_⟩
  filter_upwards [stable_visit_rate_remainder hε hq,eventually_gt_atTop (0:ℕ)]
    with m hm hm' R hR
  obtain ⟨C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,_,v,hv,a,ha,hw⟩ := hm R hR c hc 1 zero_lt_one
  obtain ⟨η,hη,he⟩ := hb C hC
  refine ⟨C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,v,hv,η,hη,a,ha,?_⟩
  filter_upwards [hw,self_mem_nhdsWithin] with u hw hu k hk hl hr h hh hh' hg t L
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm'
  have hL : 1 ≤ L := by
    unfold L
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hm' (hm'.trans hl)
  obtain ⟨σ,hσ,hs⟩ := hw k hl hr h hh hh' hg
  refine ⟨σ,hσ,?_⟩
  intro Z hZ
  obtain ⟨E,hE,hp⟩ := hs Z hZ
  refine ⟨E,hE,?_⟩
  intro p hp' hz
  obtain ⟨w,hw,h⟩ := hp p hp' hz
  rw [show 3*ε*L*t = 3*(ε*L*t) by ring] at h
  exact ⟨w,hw,h.large_pieces hM hη.le (he L hL t ht)⟩

end OracleCount.GridCone
