module
public import GridCounts.StableVisitBothComparison
public import GridCounts.StableVisitOneBudget
import Mathlib.Tactic

/-! # A jump would leave large differences on two-sided pieces

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the radius first, then the density of cuts and the allowed
height shift. Exclude the same exceptional set on both samples.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_rate_both_precision {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∀ ρ > (0:ℝ), ρ ≤ ε/64 →
    ∃ A ≥ (1:ℝ), ∀ M ≥ (0:ℝ),
    ∀ c₀ > (0:ℝ), ∀ κ₀ > (0:ℝ), ∃ c > (0:ℝ), c ≤ c₀ ∧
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
          visitBothComparison (m*k) u (Q/t^2) K (J*t) H κ (linePrice u v) (ε*L*t)
            (C*t) (c*t) σ M η (σ*h) A (G+G/2) p w := by
  filter_upwards [stable_visit_rate_remainder hε (half_pos hq),eventually_gt_atTop (0:ℕ)]
    with m hm hm' R hR ρ hρ he
  obtain ⟨B,hB,a',ha',τ,hτ,d,hd,hf⟩ := stable_visit_pair_opt hR hρ (half_pos hq)
  refine ⟨(1+6*B/d)*2,by linarith [show 0 < 6*B/d by positivity],?_⟩
  intro M hM c₀ hc₀ κ₀ hκ₀
  obtain ⟨c,hc,hcc,hb⟩ := visit_one_budget_small hε hB hd hM hc₀ he
  obtain ⟨C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,hκ',v,hv,a,ha,hw⟩ :=
    hm R hR c hc (min κ₀ (τ/4)) (by positivity)
  obtain ⟨hκ₁,hκ'⟩ := le_min_iff.mp hκ'
  obtain ⟨η,hη,he⟩ := hb C hC
  refine ⟨c,hc,hcc,C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,hκ₁,v,hv,η,hη,min a a',lt_min ha ha',?_⟩
  filter_upwards [hw,hf (2*κ) (by positivity),visit_one_precision hQ hτ hκ',self_mem_nhdsWithin]
    with u hw hf hprec hu k hk hl hr h hh hh' hg t L G
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm'
  have hL : 1 ≤ L := by
    unfold L
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hm' (hm'.trans hl)
  obtain ⟨hh₁,hh₂⟩ := le_min_iff.mp hh'
  obtain ⟨σ,hσ,hs⟩ := hw k hl hr h hh hh₁ hg
  have hβ : |σ*h| ≤ a' := by rwa [abs_mul,hσ,one_mul,abs_of_pos hh]
  obtain ⟨F,hF,hf⟩ := hf (m*k) (NeZero.pos _) hL hr (σ*h) hβ
  let V := toMeasurable lineLaw F
  have hV : F ⊆ V := subset_toMeasurable _ _
  refine ⟨σ,hσ,?_⟩
  intro Z hZ
  obtain ⟨E,hE,hp⟩ := hs (Z ∪ V) (hZ.union (measurableSet_toMeasurable _ _))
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
  rw [show 3*ε*L*t = 3*(ε*L*t) by ring] at h
  have ht' : (1+6*B/d)*2 = (1+2*(3*(B/t^2))*t^2/d)*2 := by field_simp; ring
  rw [ht']
  exact ⟨w,fun h => hw (.inl h),h.both_pieces hu hκ hβ (by positivity) hd hprec hσ.le hM hη.le
    (hf p hp₀ w hw') (hf w hw' p hp₀) (he L hL t ht)⟩

theorem stable_visit_rate_both_small {ε q ρ : ℝ} (hε : 0 < ε) (hq : 0 < q)
    (hρ : 0 < ρ) (he : ρ ≤ ε/64) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∃ A ≥ (1:ℝ), ∀ M ≥ (0:ℝ),
    ∀ c₀ > (0:ℝ), ∃ c > (0:ℝ), c ≤ c₀ ∧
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
          visitBothComparison (m*k) u (Q/t^2) K (J*t) H κ (linePrice u v) (ε*L*t)
            (C*t) (c*t) σ M η (σ*h) A (G+G/2) p w := by
  filter_upwards [stable_visit_rate_both_precision hε hq] with m hm R hR
  obtain ⟨A,hA,h⟩ := hm R hR ρ hρ he
  refine ⟨A,hA,?_⟩
  intro M hM c₀ hc₀
  obtain ⟨c,hc,hcc,C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,_,h⟩ := h M hM c₀ hc₀ 1 zero_lt_one
  exact ⟨c,hc,hcc,C,hC,Q,hQ,K,hK,J,hJ,H,hH,κ,hκ,h⟩

theorem stable_visit_rate_both {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∃ A ≥ (1:ℝ), ∀ M ≥ (0:ℝ), ∃ c > (0:ℝ),
    ∃ C > (0:ℝ), ∃ Q > (0:ℝ), ∃ K > (0:ℝ), ∃ J > (0:ℝ), ∃ H > (0:ℝ),
    ∃ κ > (0:ℝ), ∃ v > (0:ℝ), ∃ η > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ (k : ℕ) [NeZero (m*k)], (m:ℝ) ≤ (k:ℝ)*u → ((m*k:ℕ):ℝ)*u ≤ R →
        ∀ h : ℝ, 0 < h → h ≤ a →
        12*ε < (u^3)^(-(4:ℝ)/15)*(latticePsi (u^3) (-h)-latticePsi (u^3) h) →
        let t := (1/u)^((1:ℝ)/5)
        let L := ((m*k:ℕ):ℝ)*u
        let G := ε/64*L*t
        ∃ σ : ℝ, |σ| = 1 ∧ ∀ Z : Set (Path × Path), MeasurableSet Z →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, p ∉ Z → ∃ w ∉ Z,
          visitBothComparison (m*k) u (Q/t^2) K (J*t) H κ (linePrice u v) (ε*L*t)
            (C*t) (c*t) σ M η (σ*h) A (G+G/2) p w := by
  filter_upwards [stable_visit_rate_both_small hε hq (by positivity : 0 < ε/64) le_rfl]
    with m hm R hR
  obtain ⟨A,hA,h⟩ := hm R hR
  refine ⟨A,hA,?_⟩
  intro M hM
  obtain ⟨c,hc,_,h⟩ := h M hM 1 zero_lt_one
  exact ⟨c,hc,h⟩

end OracleCount.GridCone
