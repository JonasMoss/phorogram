module
public import GridCounts.StableBandCount
import Mathlib.Tactic

/-! # Finding the two long edges around a central knot

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the length of each half after the width required for the split test, then choose the upper bound on the span after the length of the halves.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_band_runs {R A s ε q : ℝ} (hR : 1 ≤ R) (hs : 0 < s)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ D : ℝ, 4*A+s^2 ≤ D*s ∧ ∃ P : ℕ, 0 < P ∧ ∃ X > (0:ℝ),
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let L := (k:ℝ)*u
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*k) x j →
          BestPath S (fee (linePath p) id 0) x j →
          ((shortRuns (D/t^2) P x j).card:ℝ) ≤ ε*L*t ∧
          ((wideStarts (X/t^2) (2*P) x j).card:ℝ) ≤ ε*L*t := by
  obtain ⟨a,ha,h⟩ := stable_long hR hε (half_pos hq)
  obtain ⟨K,hK,h'⟩ := stable_wide_starts hR (half_pos hq)
  obtain ⟨d,hd,hd'⟩ := (h.and ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop ((4*A+s^2)/s))).exists
  let P := 2^d*(d+1)^4
  have hP : 0 < P := by unfold P; positivity
  have hD : 4*A+s^2 ≤ 2^(2*d)*s :=
    ((div_le_iff₀ hs).mp hd').trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hs.le)
  let C := K*((2*P:ℕ):ℝ)/ε
  have hC : 0 < C := by unfold C; positivity
  refine ⟨_,hD,P,hP,C^2,by positivity,?_⟩
  filter_upwards [hd,h',stable_large_scale.eventually_ge_atTop C,self_mem_nhdsWithin]
    with u h h' ht hu k hk hl hr
  change 0 < u at hu
  intro L t S
  have ht' : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  obtain ⟨E,hE,he⟩ := h k hk hl hr
  obtain ⟨F,hF,hf⟩ := h' k hk hl hr (C^2/t^2) (by positivity)
    ((div_le_one (by positivity)).mpr (pow_le_pow_left₀ hC.le ht 2))
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x j hx hb
  have hfs := sampleSites_finite 0 0 (u*k) hu
  refine ⟨he p (fun h => hp (Or.inl h)) (hx.turnNear_of_best hfs hb (by positivity)),?_⟩
  have h₁ := hf p (fun h => hp (Or.inr h)) (2*P) (by positivity)
    (hx.turnNear_of_best hfs hb (by positivity))
  rw [sqrt_div (by positivity),sqrt_sq hC.le,sqrt_sq ht'.le] at h₁
  refine h₁.trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hε.le hl) ht'.le))
  unfold C
  field_simp

end OracleCount.GridCone
