module
public import GridCounts.StableEscape
import Mathlib.Tactic

/-! # Approximating the signed count gap by repeated excursions

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the strip width before M and the number of tests N after M.
Only then select the positive lower margin for vertical order and
the cost allowance. Both are fixed before letting the mesh shrink.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def escapeControl (k M N : ℕ) (u d h H a : ℝ) (E : Set (Path × Path)) : Prop :=
  ∀ p ∉ E, ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route (latticeSites 0 u) 0 (u*k) x j →
    BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j →
    turnNear (latticeSites 0 u) 0 (u*k) d (linePath p) y m → ∀ g ≤ h,
    |((j:ℝ)-m) - (((escapeKnots (linePath p) g H M N x j y m).card:ℝ) -
      (escapeKnots (linePath p) g H M N y m x j).card)| ≤ a

theorem stable_escape {R A ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M ≥ M₀, ∀ N : ℕ, 0 < N →
      ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
        ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
          let L := (k:ℝ)*u
          let t := (1/u)^((1:ℝ)/5)
          ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧
            escapeControl k M N u (δ*L*u) (c/t^4) (A/t^4) (ε*L*t) E := by
  obtain ⟨M₀,h₀,b,hb,h₁⟩ := stable_bounded_both hR hA (show 0 < ε/4 by positivity)
    (half_pos hq)
  refine ⟨M₀,h₀,?_⟩
  intro M hM N hN
  obtain ⟨c,hc,d,hd,h₂⟩ := stable_ordered hR (Nat.mul_pos hN (h₀.trans_le hM))
    (half_pos hε) (half_pos hq)
  refine ⟨c,hc,min b d,lt_min hb hd,?_⟩
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with u h₁ h₂ hu k hk hl hr
  change 0 < u at hu
  intro L t
  have hL : 0 < L := zero_lt_one.trans_le hl
  obtain ⟨F,hF,hf⟩ := h₁ k hk hl hr
  obtain ⟨G,hG,hg⟩ := h₂ k hk hl hr
  refine ⟨F ∪ G,(measureReal_union_le _ _).trans ((add_le_add hF hG).trans_eq
    (add_halves q)),?_⟩
  intro p hp x y j m hx hx' hy g h
  have hle {z : ℝ} (hz : min b d ≤ z) : min b d*L*u ≤ z*L*u := by gcongr
  have hbd := hf p (fun h => hp (Or.inl h)) hx hx' (hy.mono (hle (min_le_left _ _))) M hM
  have ho := hg.gap h (fun h => hp (Or.inr h)) hx hx' (hy.mono (hle (min_le_right _ _)))
  have h₃ := escapeKnots_count (linePath p) g (A/t^4) M hN x j y m
  have h₄ := escapeKnots_count (linePath p) g (A/t^4) M hN y m x j
  dsimp only at h₃ h₄
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp ho,hbd,h₃,h₄])

end OracleCount.GridCone
