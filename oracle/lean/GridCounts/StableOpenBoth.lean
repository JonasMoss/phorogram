module
public import GridCounts.StableOpenReverse
public import GridCounts.StableOpenLimit
import Mathlib.Tactic

/-! # All crossing bins on both paths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Control the reference and rival counts on a single exceptional set.
There are no restrictions on the separation of the four endpoints
other than their strict ordering.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {R u ε q a t : ℝ}

private theorem crossing_reverse_scale (ht : 0 < t) (hut : u*t^5 = 1) (ha : 0 < a)
    (e L : ℝ) : 4*(e*a^6/4*L*u)/(a^2/t^2)^3 = e*L*t := by
  rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr hut]
  field_simp

theorem stable_cross_both (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath p) id 0) x j →
            turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
            ((crossingBins (linePath p) x j y m).card:ℝ) +
              (crossingBins (linePath p) y m x j).card ≤ ε*L*t := by
  let e := ε/12
  have he : 0 < e := by unfold e; positivity
  obtain ⟨a,ha,d,hd,h₁⟩ := stable_delete hR he (half_pos hq)
  obtain ⟨f,hf,h₂⟩ := stable_crossings hR he (half_pos hq)
  let δ := min f (e*a^6/4)
  refine ⟨δ,lt_min hf (by positivity),?_⟩
  filter_upwards [h₁,h₂,self_mem_nhdsWithin,stable_large_scale.eventually
    (eventually_ge_atTop (1/e))] with u h₁ h₂ hu ht' k hk hl hr
  change 0 < u at hu
  obtain ⟨E,hE,hdel⟩ := h₁ k hk hl hr
  obtain ⟨F,hF,hcross⟩ := h₂ k hk hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x y j m hx hb hy
  let L := (k:ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  have hut := (jump_units hu (show t = _ from rfl)).1
  have hs := sampleSites_finite 0 0 (u*k) hu
  have hle {v : ℝ} (h : δ ≤ v) : δ*L*u ≤ v*L*u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (zero_le_one.trans hl)) hu.le
  have h₁ := hdel p (fun h => hp (Or.inl h)) (hx.turnNear_of_best hs hb (by positivity))
  have h₂ := hcross p (fun h => hp (Or.inr h)) hx hb (hy.mono (hle (min_le_left _ _)))
  have h₃ := hy.crossing_reverse hx hb hs (by positivity : 0 < a^2/t^2) (a/t^2)
  have h₄ : 4*(δ*L*u)/(a^2/t^2)^3 ≤ e*L*t :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hle (min_le_right _ _))
      (by norm_num)) (by positivity)).trans_eq (crossing_reverse_scale ht hut ha e L)
  have h₅ : 1 ≤ e*L*t := ((div_le_iff₀' he).mp ht').trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he.le hl) ht.le)
  rw [show ε = 12*e by unfold e; ring]
  linarith only [h₁,h₂,h₃,h₄,h₅]

end OracleCount.GridCone
