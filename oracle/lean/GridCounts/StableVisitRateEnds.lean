module
public import GridCounts.StableVisitRateBoth
public import GridCounts.StableVisitLongComparison
import Mathlib.Tactic

/-! # A jump persists on long nonmeeting ends

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the count ratio before the required minimum length. Every
allowed subdivision leaves a linear total on such ends.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_rate_ends {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∃ A ≥ (1:ℝ), ∀ M ≥ (0:ℝ), ∃ c > (0:ℝ),
    ∃ C > (0:ℝ), ∃ Q > (0:ℝ), ∃ K > (0:ℝ), ∃ J > (0:ℝ), ∃ H > (0:ℝ),
    ∃ κ > (0:ℝ), ∃ v > (0:ℝ), ∃ η > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ (k : ℕ) [NeZero (m*k)], (m:ℝ) ≤ (k:ℝ)*u → ((m*k:ℕ):ℝ)*u ≤ R →
        ∀ h : ℝ, 0 < h → h ≤ a →
        12*ε < (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h)-latticePsi (u^3) h) →
        let t := (1/u)^((1:ℝ)/5)
        let L := ((m*k:ℕ):ℝ)*u
        ∃ σ : ℝ, |σ| = 1 ∧ ∀ Z : Set (Path × Path), MeasurableSet Z →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, p ∉ Z → ∃ w ∉ Z,
          visitLongComparison (m*k) u (Q/t^2) K (J*t) H κ (linePrice u v) (ε*L*t)
            (C*t) (c*t) σ M η (σ*h) A (ε*L*t/4) p w := by
  filter_upwards [stable_visit_rate_both hε hq] with m hm R hR
  obtain ⟨A,hA,ha⟩ := hm R hR
  refine ⟨A,hA,?_⟩
  intro M hM
  have hA' := zero_lt_one.trans_le hA
  obtain ⟨c,hc,C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,v,hv,η,hη,a,ha,hw⟩ :=
    ha (32*A*(M+1)) (by positivity)
  refine ⟨c,hc,C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,v,hv,η,hη,a,ha,?_⟩
  filter_upwards [hw,self_mem_nhdsWithin] with u hw hu k hk hl hr h hh hh' hg t L
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨σ,hσ,hs⟩ := hw k hl hr h hh hh' hg
  refine ⟨σ,hσ,?_⟩
  intro Z hZ
  obtain ⟨E,hE,hp⟩ := hs Z hZ
  refine ⟨E,hE,?_⟩
  intro p hp' hz
  obtain ⟨w,hw,h⟩ := hp p hp' hz
  refine ⟨w,hw,h.long_ends hu hσ.le hM hA hη.le ?_⟩
  change 2*(ε*L*t/4 + 8*(ε/64*L*t+ε/64*L*t/2)) ≤ ε*L*t
  linarith only [show 0 ≤ ε*L*t by positivity]

end OracleCount.GridCone
