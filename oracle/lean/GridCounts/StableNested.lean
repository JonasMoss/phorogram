module
public import GridCounts.StableInsert
public import GridCounts.StableDeleteRare
import Mathlib.Tactic

/-! # Uniform count stability for nested near optimizers

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The insertion bound holds with no restriction on the number of
subdivisions or on their geometry. Both routes may be suboptimal.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {R ε q : ℝ}

theorem stable_insert (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        let L := (k:ℝ)*u
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
            turnNear S 0 (u*k) (δ*L*u) (linePath p) x j →
            turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
            ((insertedKnots x j y m).card:ℝ) ≤ ε*L*t := by
  obtain ⟨a,ha,d,hd,h⟩ := stable_delete hR (half_pos hε) hq
  let δ := min d (ε*a^5/36)
  refine ⟨δ,lt_min hd (by positivity),?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu k hk hl hr
  change 0 < u at hu
  let t := (1/u)^((1:ℝ)/5)
  let L := (k:ℝ)*u
  have ht : 0 < t := by unfold t; positivity
  have hut := (jump_units hu (show t = _ from rfl)).1
  have hle (v : ℝ) (h : δ ≤ v) : δ*L*u ≤ v*L*u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (zero_le_one.trans hl)) hu.le
  obtain ⟨E,hE,he⟩ := h k hk hl hr
  refine ⟨E,hE,?_⟩
  intro p hp x y j m hx hy
  have h₀ := he p hp (hy.mono (hle d (min_le_left _ _)))
  have h₁ := insertedKnots_le hx hy (sampleSites_finite _ _ _ hu)
    (show 0 < a^2/t^2 by positivity) (show 0 < a/t^2 by positivity)
  have h₂ : 18*(δ*L*u)/((a^2/t^2)^2*(a/t^2)) ≤ ε/2*L*t :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hle (ε*a^5/36) (min_le_right _ _)) (by norm_num)) (by positivity)).trans_eq
        (insert_scale ha ht hut)
  exact h₁.trans ((add_le_add h₀ h₂).trans_eq (by unfold L t; ring))

theorem stable_nested (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        let L := (k:ℝ)*u
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
            turnNear S 0 (u*k) (δ*L*u) (linePath p) x j →
            turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
            (∀ i ≤ j, x i ∈ y '' Iic m) → (m:ℝ) - j ≤ ε*L*t := by
  obtain ⟨δ,hδ,h⟩ := stable_insert hR hε hq
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with u h k hk hl hr
  obtain ⟨E,hE,he⟩ := h k hk hl hr
  refine ⟨E,hE,?_⟩
  intro p hp x y j m hx hy hs
  rw [hx.1.count_inserted hy.1 hs]
  exact he p hp hx hy

end OracleCount.GridCone
