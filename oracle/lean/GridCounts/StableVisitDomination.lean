module
public import GridCounts.StableVisitCharge
public import GridCounts.StableVisitFar
import Mathlib.Tactic

/-! # Comparing arbitrary subsets of nearby starts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Give every selected reference knot a fixed budget. Count all rival
starts whose nearby reference knots have been selected. The same
additive error works for every subset and every near rival.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitDomination (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) (b C e : ℝ) : Prop :=
  ∀ I U : Finset ℕ, I ⊆ range m →
    (∀ i ∈ I, ∀ s ≤ j, |y i-x s| ≤ b → s ∈ U) →
    (I.card:ℝ) ≤ e + C*U.card

theorem stable_visit_domination {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∃ a > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        ∀ β : ℝ, |β| ≤ a →
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        let L := (k:ℝ)*u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath p) id (linePrice u β)) x j →
            turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
            visitDomination x j y m (B/t^2) C (ε*t) := by
  have hR' := zero_lt_one.trans_le hR
  let e := ε/2/R
  have he : 0 < e := by unfold e; positivity
  obtain ⟨B,hB,a,ha,g,hg,hfar⟩ := stable_visit_far_at hR he (half_pos hq)
  obtain ⟨d,hd,h,hh,hclip⟩ := stable_bridge_clip hR he (half_pos hq)
  refine ⟨3*B,by positivity,(1+6*B/d)*2,by positivity,a,ha,min g h,lt_min hg hh,?_⟩
  filter_upwards [hfar,hclip,self_mem_nhdsWithin] with u hfar hclip hu k hk hl hr β hβ t S L
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  obtain ⟨F,hF,hf⟩ := hfar k hk hl hr β hβ
  obtain ⟨G,hG,hg⟩ := hclip k hk hl hr
  refine ⟨F ∪ G,(measureReal_union_le _ _).trans ((add_le_add hF hG).trans_eq
    (add_halves q)),?_⟩
  intro p hp x y j m hx ho hy I U hi hc
  have hnear {z : ℝ} (hz : min g h ≤ z) : min g h*L*u ≤ z*L*u := by gcongr
  have h₁ := hf p (fun h => hp (.inl h)) (hy.mono (hnear (min_le_left _ _)))
  have h₂ := hg p (fun h => hp (.inr h)) (hy.mono (hnear (min_le_right _ _))) d hd le_rfl
  rw [mul_div_assoc] at hc
  refine (hx.visit_charge ho hy.1 (by positivity : 0 < B/t^2) hd t hi hc).trans ?_
  refine add_le_add ((add_le_add h₁ ((le_abs_self _).trans h₂)).trans ?_) (le_of_eq ?_)
  · have h₃ : e*L ≤ ε/2 := (mul_le_mul_of_nonneg_left hr he.le).trans_eq (div_mul_cancel₀ _ hR'.ne')
    linarith only [mul_le_mul_of_nonneg_right h₃ ht.le]
  rw [mul_assoc 6,div_mul_cancel₀ _ (by positivity : t^2 ≠ 0),mul_assoc]

end OracleCount.GridCone
