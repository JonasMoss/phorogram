module
public import GridCounts.StableVisitMeetBound
import Mathlib.Tactic

/-! # All meetings on a bounded window

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the width and count cap before the price interval. The
probability estimate uses only the reference path. The other sample,
its optimum and its price can differ on every section.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_visit_meet_bound {R B C ε q : ℝ} (hR : 1 ≤ R)
    (hB : 0 < B) (hC : 0 < C) (hε : 0 < ε) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ,
      0 < n → 1 ≤ (n:ℝ)*u → (n:ℝ)*u ≤ R →
        let L := (n:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*n) x j →
            BestPath S (fee (linePath p) id 0) x j →
            visitMeetBound u (B/t^2) (linePrice u a) C (ε*L*t) (linePath p) x j := by
  obtain ⟨v,hv,h₁⟩ := stable_visit_section_budget hR B
    (show 0 < ε/4 by positivity) (half_pos hq)
  obtain ⟨s,hs,δ,hδ,h₂⟩ := stable_rim hR (show 0 < 2*B^2 by positivity)
    (show 0 < ε/(2*C) by positivity) (half_pos hq)
  let a := min v (s*v/(16*B))
  have ha : 0 < a := lt_min hv (by positivity)
  refine ⟨a,ha,?_⟩
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with u h₁ h₂ hu n hn hl hr L t S
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  obtain ⟨E,hE,he⟩ := h₁ n hn hl hr
  obtain ⟨F,hF,hf⟩ := h₂ n hn hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq
    (add_halves _)),?_⟩
  intro p hp x j hx ho
  simp only [Set.mem_union,not_or] at hp
  obtain ⟨G,hg,hg'⟩ := he p hp.1 hx ho
  have hx' := hx.turnNear_of_best (sampleSites_finite _ _ _ hu) ho
    (show 0 ≤ δ*L*u by positivity)
  have hh := hf p hp.2 hx' hx'
  have h₃ : ((rimBins (linePath p) u (s/t^2) (2*(B/t^2)^2) x j).card:ℝ) ≤ ε/(2*C)*L*t := by
    rw [show 2*(B/t^2)^2 = 2*B^2/t^4 by ring]
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hh
  have h₄ : 16*(B/t^2)*linePrice u a ≤ s/t^2*linePrice u v := by
    have he : 16*B*a ≤ s*v := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
    unfold linePrice
    convert mul_le_mul_of_nonneg_right he (show 0 ≤ (u^3)^((2:ℝ)/5)/t^2 by positivity)
      using 1 <;> ring
  have h₅ : linePrice u a ≤ linePrice u v :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  intro ι _ a b c d hd h
  exact (hg.meet_bound hu (by unfold linePrice; positivity) (by positivity)
    hC.le h₅ h₄ hx ho (ι:=ι) (c:=c) (d:=d) hd h).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hg' (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left h₃ hC.le)).trans_eq (by field_simp; ring))

end OracleCount.GridCone
