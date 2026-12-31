module
public import GridCounts.StableVisitDisjointComparison
public import GridCounts.StableVisitRateBounded
import Mathlib.Tactic

/-! # A jump forces disjoint chord strips with unequal counts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Fix the width bounds and the maximum number of knots before
choosing the height threshold. This makes the strip radius independent
of that threshold even though the exchange constants can depend on it.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_rate_disjoint {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∃ F ≥ (1:ℝ), ∃ η > (0:ℝ),
    ∀ M ≥ 4*F, ∃ ρ > (0:ℝ), ρ ≤ ε/64 ∧ ∃ n : ℕ, 0 < n ∧
    ∃ d₀ > (0:ℝ), ∃ D₀ > (0:ℝ), ∀ B ≥ 8*((n:ℝ)*D₀)^2, ∃ c > (0:ℝ), c ≤ ρ ∧
    ∃ C > (0:ℝ), ∃ Q > (0:ℝ), ∃ K > (0:ℝ), ∃ J > (0:ℝ), ∃ H > (0:ℝ),
    ∃ κ > (0:ℝ), ∃ v > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ (k : ℕ) [NeZero (m*k)], (m:ℝ) ≤ (k:ℝ)*u → ((m*k:ℕ):ℝ)*u ≤ R →
        ∀ h : ℝ, 0 < h → h ≤ a →
        12*ε < (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h)-latticePsi (u^3) h) →
        let t := (1/u)^((1:ℝ)/5)
        let L := ((m*k:ℕ):ℝ)*u
        let G := ρ*L*t
        ∃ σ : ℝ, |σ| = 1 ∧ ∀ Z : Set (Path × Path), MeasurableSet Z →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, p ∉ Z → ∃ w ∉ Z,
          visitDisjointComparison (m*k) u (Q/t^2) K (J*t) H κ (linePrice u v) (ε*L*t)
            (C*t) (c*t) σ M η (σ*h) F (B/t^4) G t d₀ D₀ n p w := by
  filter_upwards [stable_visit_rate_bounded hε hq] with m hm R hR
  obtain ⟨F,hF,η,hη,hm⟩ := hm R hR
  refine ⟨F,hF,η,hη,?_⟩
  intro M hM
  obtain ⟨ρ,hρ,hρ',n,hn,d₀,hd₀,D₀,hD₀,hb⟩ := hm M (by linarith)
  refine ⟨ρ,hρ,hρ',n,hn,d₀,hd₀,D₀,hD₀,?_⟩
  intro B hB
  obtain ⟨c,hc,hc',C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,v,hv,a,ha,hw⟩ :=
    hb B (lt_of_lt_of_le (by positivity) hB)
  refine ⟨c,hc,hc',C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,v,hv,a,ha,?_⟩
  filter_upwards [hw,self_mem_nhdsWithin] with u hw hu k hk hl hR' h hh hh' hg t L G
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨σ,hσ,hs⟩ := hw k hl hR' h hh hh' hg
  refine ⟨σ,hσ,?_⟩
  intro Z hZ
  obtain ⟨E,hE,he⟩ := hs Z hZ
  refine ⟨E,hE,?_⟩
  intro p hp hp'
  obtain ⟨w,hw,hw'⟩ := he p hp hp'
  refine ⟨w,hw,hw'.disjoint ht hD₀ hF hM hσ.le ?_⟩
  rw [div_pow,← pow_mul,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hB (by positivity)

end OracleCount.GridCone
