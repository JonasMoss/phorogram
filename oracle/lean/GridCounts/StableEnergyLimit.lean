module
public import GridCounts.StableEnergyCount
public import GridCounts.StableTriple
import Mathlib.Tactic

/-! # A uniform obstruction to reducing the number of bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At the natural cost per bin, a macroscopic reduction in count
requires slope errors distributed over many bins. The rival may
have arbitrary cost.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {u t a B ε R q : ℝ}

theorem capped_scale (ht : 0 < t) (hut : u*t^5 = 1) (hB : 0 < B) (a : ℝ) :
    t * min (1/t^6) ((a/t^4)^2 / (2*(B/t^2))) = u * min 1 (a^2/(2*B)) := by
  rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr hut,
    mul_min_of_nonneg _ _ ht.le,mul_min_of_nonneg _ _ (by positivity : 0 ≤ 1/t^5)]
  congr 1 <;> field_simp

theorem stable_energy (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
            turnNear S 0 (u*k) (δ*L*u) (linePath p) x j →
            Route S 0 (u*k) y m →
            ε*L*t < (j:ℝ) - m →
            c*L*u < cappedEnergy (linePath p) (1/t^6) x j y m := by
  obtain ⟨a,ha,B,hB,δ,hδ,h⟩ := stable_triples hR (half_pos hε) hq
  let c := ε/4 * min 1 (a^2/(2*B))
  refine ⟨c,by unfold c; positivity,δ,hδ,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu k hk hl hr
  change 0 < u at hu
  obtain ⟨E,hE,he⟩ := h k hk hl hr
  refine ⟨E,hE,?_⟩
  intro p hp x y j m hx hy hgap
  let L := (k:ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  have hut := (jump_units hu (show t = _ from rfl)).1
  have hm : 0 < m := by
    by_contra! hv
    have heq := hy.right
    rw [show m = 0 by omega,hy.left] at heq
    exact (by positivity : 0 < u*k).ne heq
  let s := min (1/t^6) ((a/t^4)^2/(2*(B/t^2)))
  have hs : 0 < s := by unfold s; positivity
  have h₁ : ε/2*L*t < (j:ℝ) - m - (badTriple (linePath p) (B/t^2) (a/t^4) x j).card := by
    linarith only [he p hp hx,hgap]
  have h₂ := (mul_lt_mul_of_pos_right h₁ hs).trans_le
    (hx.1.count_energy hy hm (by positivity) (by positivity) (by positivity))
  have h₃ : ε/2*L*t*s = 2*(c*L*u) := by
    rw [mul_assoc (ε/2*L), show t*s = _ from capped_scale ht hut hB a]
    unfold c
    ring
  rw [h₃] at h₂
  exact lt_of_mul_lt_mul_left h₂ (by norm_num)

end OracleCount.GridCone
