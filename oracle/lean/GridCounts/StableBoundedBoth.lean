module
public import GridCounts.StableReverseCount
public import GridCounts.StableBounded
import Mathlib.Tactic

/-! # Scarcity of bounded runs in both directions

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the width cutoff first. The packing loss then fixes the
required accuracy for starts counted on the optimum. The same
length threshold works on both paths and for all longer runs.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def boundedControl (k M : ℕ) (u d H a : ℝ) (E : Set (Path × Path)) : Prop :=
  ∀ p ∉ E, ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route (latticeSites 0 u) 0 (u*k) x j →
    BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j →
    turnNear (latticeSites 0 u) 0 (u*k) d (linePath p) y m → ∀ N ≥ M,
    ((boundedStarts (linePath p) H N x j y m).card:ℝ) +
      (boundedStarts (linePath p) H N y m x j).card ≤ a

theorem stable_bounded_both {R A ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ M : ℕ, 0 < M ∧ ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧
          boundedControl k M u (δ*L*u) (A/t^4) (ε*L*t) E := by
  obtain ⟨a,ha,b,hb,h₁⟩ := stable_delete hR (show 0 < ε/10 by positivity) (half_pos hq)
  obtain ⟨C,hC⟩ := exists_nat_gt (2*√A/a^2)
  have hC' : 0 < C := Nat.cast_pos.mp ((by positivity : 0 < 2*√A/a^2).trans hC)
  let e := ε/(2*(1+2*(C:ℝ)))
  have he : 0 < e := by unfold e; positivity
  obtain ⟨M,hM,d,hd,h₂⟩ := stable_bounded hR hA he (half_pos hq)
  let N := M+2*((M+1)*(2*C))
  refine ⟨N,by unfold N; omega,min b d,lt_min hb hd,?_⟩
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with u h₁ h₂ hu k hk hl hr
  change 0 < u at hu
  intro L t
  have hL : 0 < L := zero_lt_one.trans_le hl
  have ht : 0 < t := by unfold t; positivity
  have hH : 4*(A/t^4) ≤ ((C:ℝ)*(a^2/t^2))^2 := by
    have h := (div_lt_iff₀ (by positivity)).mp hC
    have h' := pow_le_pow_left₀ (by positivity) h.le 2
    rw [mul_pow,sq_sqrt hA.le] at h'
    field_simp
    linarith only [h']
  obtain ⟨F,hF,hf⟩ := h₁ k hk hl hr
  obtain ⟨G,hG,hg⟩ := h₂ k hk hl hr
  refine ⟨F ∪ G,(measureReal_union_le _ _).trans ((add_le_add hF hG).trans_eq
    (add_halves q)),?_⟩
  intro p hp x y j m hx hx' hy n hn
  have hle {z : ℝ} (hz : min b d ≤ z) : min b d*L*u ≤ z*L*u := by gcongr
  have hdel := hf p (fun h => hp (Or.inl h)) (hy.mono (hle (min_le_left _ _)))
  have hbd := hg p (fun h => hp (Or.inr h)) hx hx' (hy.mono (hle (min_le_right _ _)))
  have hrev := (Nat.cast_le (α := ℝ)).mpr
    (hx.reverse_bounded_le hy.1 hx' (by positivity) hC' hH
      ((Nat.le_add_left _ M).trans hn) (a/t^2))
  push_cast at hrev
  have hmn : M ≤ n := (Nat.le_add_right _ _).trans hn
  have hx₀ := (Nat.cast_le (α := ℝ)).mpr (card_le_card (boundedStarts.antitone
    (W := linePath p) (H := A/t^4) (x := x) (j := j) (y := y) (m := m) hmn))
  have hfin : (1+2*(C:ℝ))*(e*L*t) = ε/2*L*t := by unfold e; field_simp
  linarith only [hdel,hrev,hx₀,hfin,mul_le_mul_of_nonneg_left hbd
    (show 0 ≤ 1+2*(C:ℝ) by positivity)]

end OracleCount.GridCone
