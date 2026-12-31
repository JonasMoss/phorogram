module
public import GridCounts.StableVisitRateBoth
public import GridCounts.StableVisitSparseComparison
public import GridCounts.StableVisitReturnBudget
import Mathlib.Tactic

/-! # A fixed height band after the exchange

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the return tolerance before the count ratio. The height
band can be specified after that ratio and the minimum end length.
Every allowed subdivision has few returns on the same pair of samples.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_rate_precision {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∀ ρ > (0:ℝ), ρ ≤ ε/64 →
    ∃ A ≥ (1:ℝ), ∀ M ≥ (0:ℝ),
    ∀ B > (0:ℝ), ∀ c₀ > (0:ℝ), ∀ κ₀ > (0:ℝ), ∃ c > (0:ℝ), c ≤ c₀ ∧
    ∃ C > (0:ℝ), ∃ Q > (0:ℝ), ∃ K > (0:ℝ), ∃ J > (0:ℝ), ∃ H > (0:ℝ),
    ∃ κ > (0:ℝ), κ ≤ κ₀ ∧ ∃ v > (0:ℝ), ∃ η > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ (k : ℕ) [NeZero (m*k)], (m:ℝ) ≤ (k:ℝ)*u → ((m*k:ℕ):ℝ)*u ≤ R →
        ∀ h : ℝ, 0 < h → h ≤ a →
        12*ε < (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h)-latticePsi (u^3) h) →
        let t := (1/u)^((1:ℝ)/5)
        let L := ((m*k:ℕ):ℝ)*u
        let G := ρ*L*t
        ∃ σ : ℝ, |σ| = 1 ∧ ∀ Z : Set (Path × Path), MeasurableSet Z →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, p ∉ Z → ∃ w ∉ Z,
          visitSparseComparison (m*k) u (Q/t^2) K (J*t) H κ (linePrice u v) (ε*L*t)
            (C*t) (c*t) σ M η (σ*h) A (ε*L*t/4) (G+G/2) (B/t^4) (5*G) p w := by
  filter_upwards [stable_visit_rate_both_precision hε (half_pos hq),
    eventually_gt_atTop (0:ℕ)] with m hm hm' R hR ρ hρ he
  obtain ⟨A,hA,ha⟩ := hm R hR ρ hρ he
  refine ⟨A,hA,?_⟩
  intro M hM B hB c₀ hc₀ κ₀ hκ₀
  have hA' := zero_lt_one.trans_le hA
  obtain ⟨s,hs,δ,hδ,hf⟩ := stable_visit_return_test hR hB hρ (half_pos hq)
  obtain ⟨c₁,hc₁,hb⟩ := visit_return_budget hs hδ hB hA hρ
  obtain ⟨c,hc,hc',C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,hκ₁,v,hv,η,hη,a,ha,hw⟩ :=
    ha (32*A*(M+1)) (by positivity) (min c₀ c₁) (lt_min hc₀ hc₁) κ₀ hκ₀
  obtain ⟨hcc,hc'⟩ := le_min_iff.mp hc'
  obtain ⟨a',ha',hbudget⟩ := hb c hc' C hC
  refine ⟨c,hc,hcc,C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,hκ₁,v,hv,η,hη,min a a',lt_min ha ha',?_⟩
  filter_upwards [hw,hf,self_mem_nhdsWithin] with u hw hf hu k hk hl hr h hh hh' hg t L G
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm'
  have hL : 1 ≤ L := by
    unfold L
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hm' (hm'.trans hl)
  obtain ⟨hh₁,hh₂⟩ := le_min_iff.mp hh'
  obtain ⟨σ,hσ,hs'⟩ := hw k hl hr h hh hh₁ hg
  have hβ : |σ*h| ≤ a' := by rwa [abs_mul,hσ,one_mul,abs_of_pos hh]
  obtain ⟨hcost,he'⟩ := hbudget hu L hL (σ*h) hβ
  obtain ⟨F,hF,hf⟩ := hf hu (m*k) (NeZero.pos _) hL hr
  let V := toMeasurable lineLaw F
  have hV : F ⊆ V := subset_toMeasurable _ _
  refine ⟨σ,hσ,?_⟩
  intro Z hZ
  obtain ⟨E,hE,hp⟩ := hs' (Z ∪ V) (hZ.union (measurableSet_toMeasurable _ _))
  refine ⟨E ∪ V,(measureReal_union_le _ _).trans ?_,?_⟩
  · have heq : lineLaw.real V = lineLaw.real F := by
      unfold V
      rw [measureReal_def,measure_toMeasurable,← measureReal_def]
    rw [heq]
    exact (add_le_add hE hF).trans_eq (add_halves _)
  intro p hp' hz
  obtain ⟨w,hw,h⟩ := hp p (fun h => hp' (.inl h)) (fun h => h.elim hz (fun h => hp' (.inr h)))
  have hw' : w ∉ F := fun h => hw (.inr (hV h))
  have hp₀ : p ∉ F := fun h => hp' (.inr (hV h))
  have hG : 2*(ε*L*t/4 + 8*(G+G/2)) ≤ ε*L*t := by
    unfold G
    have hL' := zero_lt_one.trans_le hL
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ L*t by positivity),
      show 0 ≤ ε*L*t by positivity]
  exact ⟨w,fun h => hw (.inl h),h.sparse_ends hu hσ.le hM hA hη.le hG
    (show 0 < s/t^2 by positivity) hcost (hf p hp₀) (hf w hw') he'⟩

theorem stable_visit_rate_sparse {ε q ρ : ℝ} (hε : 0 < ε) (hq : 0 < q)
    (hρ : 0 < ρ) (he : ρ ≤ ε/64) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∃ A ≥ (1:ℝ), ∀ M ≥ (0:ℝ),
    ∀ B > (0:ℝ), ∃ c > (0:ℝ),
    ∃ C > (0:ℝ), ∃ Q > (0:ℝ), ∃ K > (0:ℝ), ∃ J > (0:ℝ), ∃ H > (0:ℝ),
    ∃ κ > (0:ℝ), ∃ v > (0:ℝ), ∃ η > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ (k : ℕ) [NeZero (m*k)], (m:ℝ) ≤ (k:ℝ)*u → ((m*k:ℕ):ℝ)*u ≤ R →
        ∀ h : ℝ, 0 < h → h ≤ a →
        12*ε < (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h)-latticePsi (u^3) h) →
        let t := (1/u)^((1:ℝ)/5)
        let L := ((m*k:ℕ):ℝ)*u
        let G := ρ*L*t
        ∃ σ : ℝ, |σ| = 1 ∧ ∀ Z : Set (Path × Path), MeasurableSet Z →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, p ∉ Z → ∃ w ∉ Z,
          visitSparseComparison (m*k) u (Q/t^2) K (J*t) H κ (linePrice u v) (ε*L*t)
            (C*t) (c*t) σ M η (σ*h) A (ε*L*t/4) (G+G/2) (B/t^4) (5*G) p w := by
  filter_upwards [stable_visit_rate_precision hε hq] with m hm R hR
  obtain ⟨A,hA,h⟩ := hm R hR ρ hρ he
  refine ⟨A,hA,?_⟩
  intro M hM B hB
  obtain ⟨c,hc,_,C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,_,h⟩ :=
    h M hM B hB 1 zero_lt_one 1 zero_lt_one
  exact ⟨c,hc,C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,h⟩

end OracleCount.GridCone
