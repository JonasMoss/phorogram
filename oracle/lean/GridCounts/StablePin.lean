module
public import GridCounts.StablePinLoss
public import GridCounts.StableNested
import Mathlib.Tactic

/-! # Stability of near optimizers through the ends of long bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The cutoff B is arbitrary and fixed before choosing the cost
allowance. Only the long bins of the zero-price optimum determine
the prescribed sites. No bound on the intervening counts is needed.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_pin {R ε q : ℝ} (hR : 1 ≤ R) (B : ℝ) (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ,
      0 < n → 1 ≤ (n:ℝ)*u → (n:ℝ)*u ≤ R →
        let L := (n:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*n) x j →
            BestPath S (fee (linePath p) id 0) x j →
            turnNear S 0 (u*n) (δ*L*u) (linePath p) y m →
            pinsWide (B/t^2) x j y m →
            ((missedKnots x j y m).card:ℝ) + (missedKnots y m x j).card ≤ ε*L*t := by
  have hε' : 0 < ε/3 := by positivity
  have hq' : 0 < q/3 := by positivity
  obtain ⟨a,ha,d,hd,h₁⟩ := stable_delete hR hε' hq'
  obtain ⟨g,hg,h₂⟩ := stable_insert hR hε' hq'
  obtain ⟨C,hC⟩ := exists_nat_gt (B/a^2)
  let K := 1 + 2*(C:ℝ)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨s,hs,h₃⟩ := stable_pin_loss hR B (div_pos hε' hK) hq'
  let δ := min d (min g s)
  refine ⟨δ,lt_min hd (lt_min hg hs),?_⟩
  filter_upwards [h₁,h₂,h₃,self_mem_nhdsWithin] with u h₁ h₂ h₃ hu n hn hl hr
  change 0 < u at hu
  intro L t S
  have hL : 0 < L := zero_lt_one.trans_le hl
  have ht : 0 < t := by unfold t; positivity
  have hmul {v : ℝ} (h : δ ≤ v) : δ*L*u ≤ v*L*u := by gcongr
  obtain ⟨E,hE,he⟩ := h₁ n hn hl hr
  obtain ⟨F,hF,hf⟩ := h₂ n hn hl hr
  obtain ⟨G,hG,hh⟩ := h₃ n hn hl hr
  refine ⟨E ∪ (F ∪ G),(measureReal_union_le _ _).trans ((add_le_add hE
    ((measureReal_union_le _ _).trans (add_le_add hF hG))).trans_eq (by ring)),?_⟩
  intro p hp x y j m hx hb hy hpin
  have he' := he p (fun h => hp (Or.inl h)) (hy.mono (hmul (min_le_left _ _)))
  have hf' := hf p (fun h => hp (Or.inr (Or.inl h)))
    (hx.turnNear_of_best (sampleSites_finite _ _ _ hu) hb (show 0 ≤ g*L*u by positivity))
    (hy.mono (hmul ((min_le_right _ _).trans (min_le_left _ _))))
  have hh' := hh p (fun h => hp (Or.inr (Or.inr h))) hx hb
    (hy.mono (hmul ((min_le_right _ _).trans (min_le_right _ _)))) hpin
  have hloss : K*((missedKnots x j y m).card:ℝ) ≤ ε/3*L*t :=
    (mul_le_mul_of_nonneg_left hh' hK.le).trans_eq (by unfold L t; field_simp)
  have hcost : B/t^2 ≤ C*(a^2/t^2) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((div_lt_iff₀ (by positivity)).mp hC).le (by positivity)
  have hpack := Nat.cast_le (α:=ℝ) |>.mpr (hx.pin_pack hy.1 hpin
    (show 0 < a^2/t^2 by positivity) hcost (linePath p) (a/t^2))
  push_cast at hpack
  unfold K L t at *
  linarith only [hpack,he',hf',hloss]

end OracleCount.GridCone
