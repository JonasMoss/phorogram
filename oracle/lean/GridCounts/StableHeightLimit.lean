module
public import GridCounts.StableHeightCount
public import GridCounts.StableDeleteRare
import Mathlib.Tactic

/-! # A count gap forces many vertical discrepancies

For oracle/notes/ratio-one-general.md §8, zero-price stability.
Outside a common exceptional event, the count difference of any two
near minimizers is bounded by the number of knots of the first
that lie away from the second polygon, up to a prescribed tolerance.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u t a ε R q : ℝ}

private theorem height_scale (ht : 0 < t) (hut : u*t^5 = 1) (ha : 0 < a) (ε L : ℝ) :
    8*(ε*a^6/128*L*u)/(a^2/(2*t^2))^3 = ε/2*L*t := by
  rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr hut]
  field_simp
  ring

theorem stable_height (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
            turnNear S 0 (u*k) (δ*L*u) (linePath p) x j →
            turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
            (j:ℝ) - m ≤ ε*L*t + ((heightOff (linePath p) (c/t^4) x j y m).card:ℝ) := by
  obtain ⟨a,ha,d,hd,h⟩ := stable_delete hR (half_pos hε) hq
  let δ := min d (ε*a^6/128)
  refine ⟨a^4/16,by positivity,δ,lt_min hd (by positivity),?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu k hk hl hr
  change 0 < u at hu
  obtain ⟨E,hE,he⟩ := h k hk hl hr
  refine ⟨E,hE,?_⟩
  intro p hp x y j m hx hy
  let L := (k:ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  have hut := (jump_units hu (show t = _ from rfl)).1
  have hm : 0 < m := by
    by_contra! hv
    have heq := hy.1.right
    rw [show m = 0 by omega,hy.1.left] at heq
    exact (by positivity : 0 < u*k).ne heq
  have hle (v : ℝ) (h : δ ≤ v) : δ*L*u ≤ v*L*u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (zero_le_one.trans hl)) hu.le
  have hb := he p hp (hx.mono (hle d (min_le_left _ _)))
  have hc := hy.count_height hx.1 (sampleSites_finite _ _ _ hu)
    (show 0 < a^2/(2*t^2) by positivity) hm (a/t^2)
  rw [show 2*(a^2/(2*t^2)) = a^2/t^2 by ring,
    show (a^2/(2*t^2))^2/4 = a^4/16/t^4 by ring] at hc
  have hg : 8*(δ*L*u)/(a^2/(2*t^2))^3 ≤ ε/2*L*t :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hle (ε*a^6/128) (min_le_right _ _)) (by norm_num)) (by positivity)).trans_eq
        (height_scale ht hut ha ε L)
  exact hc.trans (add_le_add ((add_le_add hb hg).trans_eq (by unfold t L; ring)) le_rfl)

end OracleCount.GridCone
