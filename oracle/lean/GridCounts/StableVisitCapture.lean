module
public import GridCounts.StableVisitCoreSparse
public import GridCounts.StableVisitCoreReady
public import GridCounts.StableVisitCoreWitness
import Mathlib.Tactic

/-! # Sparse block interiors recover the whole signed count gap

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose one scale from the occupied block estimate. Discard failed blocks
and the two endpoint blocks, then pass to the common interiors on the rest.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {x y : ℕ → ℝ} {j m N r i : ℕ} {b L D : ℝ} {I : Finset ℕ}

def visitCapture (u L D K J H κ n e : ℝ) (W : ℝ → ℝ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) (I : Finset ℕ) : Prop :=
  (I.card:ℝ) ≤ n ∧
  (∀ i ∈ I, visitBlock D 1 0 0 ≠ i ∧ visitBlock D 1 0 L ≠ i ∧
    visitReady u D 1 0 W D K J H κ x j y m i) ∧
  (∀ i ∈ I, (visitCore D 1 0 x j y m i).Nonempty ∧ (visitCore D 1 0 y m x j i).Nonempty) ∧
  |((j:ℝ)-m) - visitCoreGap D 1 0 x j y m I| ≤ e

theorem stable_visit_capture {R ε ρ q : ℝ}
    (hR : 1 ≤ R) (hε : 0 < ε) (hρ : 0 < ρ) (hq : 0 < q) :
    ∃ Q > (0:ℝ), ∃ K > (0:ℝ), ∃ J > (0:ℝ), ∃ H > (0:ℝ), ∀ κ > (0:ℝ),
    ∃ a > (0:ℝ), K*a ≤ Q^3 ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        ∀ β : ℝ, |β| ≤ a →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, BridgeOpt k u 0 p x j → BridgeOpt k u β p y m →
            ∃ I, visitCapture u (u*k) (Q/t^2) K J H κ (ρ*t) (ε*t) (linePath p) x j y m I := by
  have hq' : 0 < q/3 := by positivity
  have he : 0 < ε/3 := by positivity
  obtain ⟨γ,hγ,c,hc,hw⟩ := stable_visit_core hR he hq'
  obtain ⟨Q,hQ,s,hs,hs'⟩ := stable_visit_core_sparse hR (lt_min hρ hγ) hq'
  obtain ⟨K,hK,J,hJ,H,hH,hv⟩ := stable_visit_candidates hR hQ he hq'
  refine ⟨Q,hQ,K,hK,J,hJ,H,hH,?_⟩
  intro κ hκ
  obtain ⟨a,ha,hKa,hv⟩ := hv κ hκ
  refine ⟨min a (min s c),lt_min ha (lt_min hs hc),
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hK.le).trans hKa,?_⟩
  filter_upwards [hw,hs',hv,self_mem_nhdsWithin,stable_large_scale.eventually_ge_atTop (2*K/(ε/3))]
    with u hw hs' hv hu ht k hk hl hr β hβ t
  change 0 < u at hu
  have ht' : 0 < t := by unfold t; positivity
  have hd : 0 < Q/t^2 := by positivity
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hβ
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h₂
  obtain ⟨F,hF,hf⟩ := hw k hk hl hr 0 β (by simpa using hc.le) h₃
  obtain ⟨G,hG,hg⟩ := hs' k hk hl hr
  obtain ⟨V,hV,hv⟩ := hv k hk hl hr
  refine ⟨F ∪ (G ∪ V),(measureReal_union_le _ _).trans ((add_le_add hF
    ((measureReal_union_le _ _).trans (add_le_add hG hV))).trans_eq (by ring)),?_⟩
  intro p hp x y j m hx hy
  have hstep : (↑(1:ℕ):ℝ)*(Q/t^2)*t^2 ≤ Q := by
    rw [Nat.cast_one,one_mul,div_mul_cancel₀ _ (by positivity : t^2 ≠ 0)]
  obtain ⟨I,hi,hi',hg'⟩ := visit_core_ready hK (u*k)
    (hv p (fun h => hp (.inr (.inr h))) h₁ hx hy _ hd 1 hstep 0 one_pos)
  have hn : (I.card:ℝ) ≤ min ρ γ*t := (Nat.cast_le.mpr (card_le_card hi)).trans
    (hg p (fun h => hp (.inr (.inl h))) h₂ hx hy)
  have h₄ := hf p (fun h => hp (.inl h)) hx hy _ hd 1 0 I
    (hn.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht'.le))
  let U := visitCoreBlocks (Q/t^2) 1 0 x j y m I
  have hsub : U ⊆ I := filter_subset _ _
  refine ⟨U,(Nat.cast_le.mpr (card_le_card hsub)).trans
    (hn.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht'.le)),
    fun i hi => hi' _ (hsub hi),fun _ hi => (mem_filter.mp hi).2,?_⟩
  refine (abs_sub_le _ _ _).trans ((add_le_add hg' h₄).trans ?_)
  have h₅ : 2*K ≤ ε/3*t := (div_le_iff₀' he).mp ht
  linarith only [h₅]

end OracleCount.GridCone
