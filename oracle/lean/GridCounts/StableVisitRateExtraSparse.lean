module
public import GridCounts.StableVisitRateExtra
public import GridCounts.StableVisitExtraSparse
public import GridCounts.StableVisitRateSparse
import Mathlib.Tactic

/-! # An enlarged sparse comparison from a rate gap

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Take one third of the probability budget each for the enlarged
comparison, the two subinterval estimates and the return test.
Reserve three quarters of the cut budget for the extra marks.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_rate_extra_sparse {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∀ ρ > (0:ℝ), ρ ≤ ε/64 →
    ∃ A ≥ (1:ℝ), ∀ B₀ > (0:ℝ), ∀ κ₀ > (0:ℝ),
    ∀ s₀ > (0:ℝ), ∀ b₀ > (0:ℝ), ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ c > (0:ℝ), c ≤ ρ/4 ∧
    ∃ C > (0:ℝ), ∃ Q > (0:ℝ), ∃ K > (0:ℝ), ∃ J > (0:ℝ), ∃ H > (0:ℝ),
    ∃ κ > (0:ℝ), κ ≤ κ₀ ∧ ∃ v > (0:ℝ), ∃ η > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ (hu : 0 < u) (k : ℕ) [NeZero (m*k)], (m:ℝ) ≤ (k:ℝ)*u → ((m*k:ℕ):ℝ)*u ≤ R →
        ∀ h : ℝ, 0 < h → h ≤ a →
        12*ε < (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h)-latticePsi (u^3) h) →
        let t := (1/u)^((1:ℝ)/5)
        let L := ((m*k:ℕ):ℝ)*u
        let G := ρ*L*t
        ∃ σ : ℝ, |σ| = 1 ∧ ∀ Z : Set (Path × Path), MeasurableSet Z →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, p ∉ Z → ∃ w ∉ Z,
          visitExtraSparseComparison (m*k) hu (Q/t^2) K (J*t) H κ (linePrice u v) (ε*L*t)
            (C*t) (c*t) σ 0 η (σ*h) A (ε*L*t/4) (G+G/2) (B₀/t^4) (5*G)
            (s₀/t^4) (b₀/t^2) (ρ/4*t) n₀ p w := by
  have hq' : 0 < q/3 := by positivity
  filter_upwards [stable_visit_rate_extra hε hq',eventually_gt_atTop (0:ℕ)]
    with m hm hm' R hR ρ hρ he
  obtain ⟨B,hB,a',ha',τ,hτ,d,hd,hf⟩ := stable_visit_pair_opt hR hρ hq'
  let A := (1+6*B/d)*2
  have hA : 1 ≤ A := by unfold A; linarith [show 0 < 6*B/d by positivity]
  refine ⟨A,hA,?_⟩
  intro B₀ hB₀ κ₀ hκ₀ s₀ hs₀ b₀ hb₀
  obtain ⟨s,hs,δ,hδ,hret⟩ := stable_visit_return_test hR hB₀ hρ hq'
  obtain ⟨c₀,hc₀,hbud⟩ := visit_return_budget hs hδ hB₀ hA hρ
  have hM : 0 ≤ 32*A*(0+1) := by have := zero_lt_one.trans_le hA; positivity
  obtain ⟨c,hc,hcc,hb⟩ := visit_one_budget_small hε hB hd hM
    (show 0 < min (ρ/4) c₀ by positivity) he
  obtain ⟨hcc,hret'⟩ := le_min_iff.mp hcc
  obtain ⟨n₀,hn₀,C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,hκ',v,hv,a,ha,hw⟩ :=
    hm R hR c hc (min κ₀ (τ/4)) (by positivity) s₀ hs₀ b₀ hb₀ (ρ/4) (by positivity)
  obtain ⟨hκ₁,hκ'⟩ := le_min_iff.mp hκ'
  obtain ⟨η,hη,hgap⟩ := hb C hC
  obtain ⟨a₀,ha₀,hbudget⟩ := hbud c hret' C hC
  refine ⟨n₀,hn₀,c,hc,hcc,C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,hκ₁,v,hv,η,hη,min a (min a' a₀),
    lt_min ha (lt_min ha' ha₀),?_⟩
  filter_upwards [hw,hf (2*κ) (by positivity),visit_one_precision hQ hτ hκ',hret]
    with u hw hf hprec hret hu k hk hl hr h hh hh' hg t L G
  have ht : 0 < t := by unfold t; positivity
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm'
  have hL : 1 ≤ L := by
    unfold L
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hm' (hm'.trans hl)
  obtain ⟨hh₁,hh₂⟩ := le_min_iff.mp hh'
  obtain ⟨hh₂,hh₃⟩ := le_min_iff.mp hh₂
  obtain ⟨σ,hσ,hs'⟩ := hw hu k hl hr h hh hh₁ hg
  have hβ : |σ*h| ≤ a' := by rwa [abs_mul,hσ,one_mul,abs_of_pos hh]
  have hβ' : |σ*h| ≤ a₀ := by rwa [abs_mul,hσ,one_mul,abs_of_pos hh]
  obtain ⟨hcost,he'⟩ := hbudget hu L hL (σ*h) hβ'
  obtain ⟨U₁,h₁,hf⟩ := hf (m*k) (NeZero.pos _) hL hr (σ*h) hβ
  obtain ⟨U₂,h₂,hret⟩ := hret hu (m*k) (NeZero.pos _) hL hr
  let F := U₁ ∪ U₂
  have hF : lineLaw.real F ≤ q/3 + q/3 := (measureReal_union_le _ _).trans (add_le_add h₁ h₂)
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
    linarith only [hE,hF]
  intro p hp' hz
  obtain ⟨w,hw,h⟩ := hp p (fun h => hp' (.inl h)) (fun h => h.elim hz (fun h => hp' (.inr h)))
  have hw' : w ∉ F := fun h => hw (.inr (hV h))
  have hp₀ : p ∉ F := fun h => hp' (.inr (hV h))
  rw [show 3*ε*L*t = 3*(ε*L*t) by ring] at h
  have ht' : (1+6*B/d)*2 = (1+2*(3*(B/t^2))*t^2/d)*2 := by field_simp; ring
  obtain ⟨hp₁,hp₂⟩ := not_or.mp hp₀
  obtain ⟨hw₁,hw₂⟩ := not_or.mp hw'
  have hG : 2*(ε*L*t/4 + 8*(G+G/2)) ≤ ε*L*t := by
    unfold G
    have hL' := zero_lt_one.trans_le hL
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ L*t by positivity),
      show 0 ≤ ε*L*t by positivity]
  exact ⟨w,fun h => hw (.inl h),h.sparse hκ hβ (by positivity) hd hprec hσ.le hη.le
    (hf p hp₁ w hw₁) (hf w hw₁ p hp₁) hA ht' (hgap L hL t ht) hG
    (show 0 < s/t^2 by positivity) hcost (hret p hp₂) (hret w hw₂) he'⟩

end OracleCount.GridCone
