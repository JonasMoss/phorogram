module
public import GridCounts.StableTollRule
import Mathlib.Tactic

/-! # Sparsity of prefix disputes for any assigned rule

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The rule can depend on all later knot times. Its value need only be
a later knot where the assertion is used. There is no price restriction.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_toll_rule {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ g > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ v : ℝ, ∀ rule : ℝ → Finset ℝ → ℝ,
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route (latticeSites 0 u) 0 (u*k) x j →
        BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j →
        ∃ I : Finset ℕ, (I.card:ℝ) ≤ ε*L*t ∧
          tollRuleTest (latticeSites 0 u) 0 v (g/t^6) rule (linePath p) x j I := by
  have hq' : 0 < q/3 := by positivity
  have hε' : 0 < ε/5 := by positivity
  obtain ⟨a,ha,B,hB,δ,hδ,hb⟩ := stable_triples hR hε' hq'
  obtain ⟨d,hd,hturn⟩ := stable_visit_signed_turns ha hB hε' hq'
  let b := min a (d/(6*B))
  have hb' : 0 < b := lt_min ha (by positivity)
  obtain ⟨g,hg,hf⟩ := stable_toll_force hb' hB hε' hq'
  refine ⟨g/2,by positivity,?_⟩
  filter_upwards [hb,hturn,hf,stable_large_scale.eventually_ge_atTop (1/(ε/5)),
    self_mem_nhdsWithin] with u hb hturn hf ht hu k hk hl hr v rule t L
  change 0 < u at hu
  have ht' : 0 < t := by unfold t; positivity
  have hl' : 1 ≤ L := hl
  obtain ⟨E,hE,he⟩ := hb k hk hl hr
  obtain ⟨F,hF,hf'⟩ := hturn k hk hl 0 (by simp)
  obtain ⟨G,hG,hg'⟩ := hf k hk hl v rule
  refine ⟨E ∪ (F ∪ G),(measureReal_union_le _ _).trans
    ((add_le_add hE ((measureReal_union_le _ _).trans (add_le_add hF hG))).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox
  obtain ⟨hp₁,hp₂⟩ := not_or.mp hp
  obtain ⟨hp₂,hp₃⟩ := not_or.mp hp₂
  obtain ⟨P,hP,hc⟩ := hf' p hp₂
  obtain ⟨N,hN,hn⟩ := hg' p hp₃
  rw [show linePrice u 0 = 0 by simp [linePrice]] at hc
  have hs := sampleSites_finite 0 0 (u*k) hu
  have hδ' : 6*(B/t^2)*(b/t^4) ≤ d/t^6 := by
    rw [show 6*(B/t^2)*(b/t^4) = (6*B*b)/t^6 by ring]
    exact div_le_div_of_nonneg_right ((le_div_iff₀' (by positivity : 0 < 6*B)).mp
      (min_le_right a _)) (by positivity)
  have ha' := div_le_div_of_nonneg_right (show b ≤ a from min_le_left _ _) (pow_nonneg ht'.le 4)
  rw [show g/t^6 = 2*(g/2/t^6) by ring] at hn
  obtain ⟨I,hI,hrule⟩ := hx.toll_rule hs ox ha' hδ' hn hc (by positivity)
  have hx' := he p hp₁ (hx.turnNear_of_best hs ox (by positivity))
  refine ⟨I,((Nat.cast_le (α:=ℝ)).mpr hI).trans ?_,hrule⟩
  push_cast
  have h₁ : 1 ≤ ε/5*t := (div_le_iff₀' hε').mp ht
  have h₂ : 1 ≤ ε/5*L*t := h₁.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hε'.le hl') ht'.le)
  unfold L t at *
  linarith only [hx',hP,hN,h₂]

end OracleCount.GridCone
