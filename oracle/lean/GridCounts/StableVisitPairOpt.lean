module
public import GridCounts.StableVisitPairFar
public import GridCounts.StableSigned
import Mathlib.Tactic

/-! # Comparing signed optima on two samples

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use a common exceptional set for the two destination prices and the
negative price count at the source. This permits either orientation
of the exchange and includes every tied optimum.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def visitPairOpt (k : ℕ) (u β a r s W t d G : ℝ) (p w : Path × Path) : Prop :=
  ∀ ⦃γ : ℝ⦄, |γ| ≤ a → ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, Route (latticeSites 0 u) 0 (u*k) y m →
    BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u γ)) y m →
    (m:ℝ) - bridgeClip t d y m ≤ G/2 ∧
    (visitIncrementClose u (u*k) s p w → ∀ ⦃v : ℝ⦄, v = 0 ∨ v = linePrice u β →
      ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route (latticeSites 0 u) 0 (u*k) x j →
        BestPath (latticeSites 0 u) (fee (linePath w) id v) x j →
      ∀ I : Finset ℕ, I ⊆ range m →
        (∀ i ∈ I, ∀ l ≤ j, 3*r < |y i-x l|) →
        (∀ i ∈ I, |rampHeight (linePath w) x j (y i) - linePath w (y i)| ≤ W) →
        (I.card:ℝ) ≤ G)

theorem stable_visit_pair_opt {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ B > (0:ℝ), ∃ a > (0:ℝ), ∃ τ > (0:ℝ), ∃ d > (0:ℝ),
    ∀ F > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ β : ℝ, |β| ≤ a →
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ w ∉ E,
        visitPairOpt k u β a (B/t^2) (F*√u) (τ*√u) t d (ε*L*t) p w := by
  have hq' : 0 < q/3 := by positivity
  obtain ⟨B,hB,b,hb,δ,hδ,τ,hτ,d,hd,hfar⟩ := stable_visit_pair_far hR hε hq'
  obtain ⟨K,hK,hcount⟩ := stable_negative_count hR hq'
  let a := min b (min (1/2) (δ/K))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hK' : K*a ≤ δ := (le_div_iff₀' hK).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨B,hB,a,ha,τ,hτ,d,hd,?_⟩
  intro F hF
  filter_upwards [hfar F hF,hcount,self_mem_nhdsWithin] with u hf hc hu k hk hl hr β hβ t L
  change 0 < u at hu
  obtain ⟨U,hU,hu'⟩ := hf k hk hl hr β (hβ.trans (min_le_left _ _))
  obtain ⟨V,hV,hv⟩ := hf k hk hl hr 0 (by simpa using hb.le)
  obtain ⟨C,hC,hc⟩ := hc k hk hr
  refine ⟨(U ∪ V) ∪ C,(measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hU hV)) hC).trans_eq (by ring)),?_⟩
  intro p hp w hw γ hγ y m hy oy
  have hn := (signed_cost hk hu rfl ha' hγ (hc p (fun h => hp (.inr h))) hy oy).2.mono
    (mul_le_mul_of_nonneg_right (hK'.trans (le_mul_of_one_le_right hδ.le hl)) hu.le)
  obtain ⟨hclip,hfar'⟩ := hu' p (fun h => hp (.inl (.inl h)))
  refine ⟨(hclip hn).trans_eq (by unfold t L; ring),?_⟩
  intro hs v hv'
  rcases hv' with rfl|rfl
  · have h₀ := (hv p (fun h => hp (.inl (.inr h)))).2 w (fun h => hw (.inl (.inr h)))
    rw [show linePrice u 0 = 0 by simp [linePrice]] at h₀
    exact h₀ hs hn
  exact hfar' w (fun h => hw (.inl (.inl h))) hs hn

end OracleCount.GridCone
