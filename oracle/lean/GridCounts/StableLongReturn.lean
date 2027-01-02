module
public import GridCounts.StableLongScale
import Mathlib.Tactic

/-! # Long bins and missed large turns in the same run

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Fix the height and margin of the returns. Most runs contain a long bin, and none of their knots can be a missed large turn between two returns of bounded span. The span bound is independent of the run length.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_long_return {R A s ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A) (hs : 0 < s)
    (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ d : ℕ in atTop, ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        let B := (2:ℝ)^(6*d)
        let D := (2:ℝ)^(8*d)/t^2
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ M : ℕ, 0 < M →
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath p) id 0) x j →
            turnNear S 0 (u*k) (δ/M*L*u) (linePath p) y m →
            let X := returnOpt (linePath p) (B/t^2) (1/(B*t^2)) (A/t^4) (s/t^2) M x j y m
            let Y := returnAlt (linePath p) (B/t^2) (1/(B*t^2)) (A/t^4) (s/t^2) M x j y m
            ((longExceptions D (longSpan d) X x j).card:ℝ) +
              (longExceptions D (longSpan d) Y y m).card ≤ ε*L*t := by
  let e := min (ε/3) 1
  have he : 0 < e := lt_min (by positivity) one_pos
  obtain ⟨g,hg,h₁⟩ := stable_long hR he (half_pos hq)
  obtain ⟨c,hc,h₂⟩ := stable_return_rate hR (half_pos hq)
  have hm : Tendsto (fun d : ℕ => 4*d) atTop atTop :=
    tendsto_atTop_mono (fun d => show id d ≤ 4*d by unfold id; omega) tendsto_id
  filter_upwards [hm.eventually h₁,longSpan_bound,
    hm.eventually ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop
      (A^2/(c*e*s)))] with d h₁ hd ha
  let η := e/2^(2*d)
  let B := (2:ℝ)^(6*d)
  have hB : 0 < B := by unfold B; positivity
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1 := (div_le_self he.le (one_le_pow₀ (by norm_num))).trans (min_le_right _ _)
  have hcost : A^2 ≤ c*η*s*B := by
    refine ((div_le_iff₀' (by positivity : 0 < c*e*s)).mp ha).trans_eq ?_
    unfold η B
    rw [show 6*d = 2*d+4*d by omega,pow_add]
    field_simp
  let δ := min g (c*η^2*√B)
  have hδ : 0 < δ := lt_min hg (by positivity)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h₁,h₂ hη hη',self_mem_nhdsWithin,stable_large_scale.eventually_ge_atTop √B]
    with u h₁ h₂ hu ht k hk hl hr
  change 0 < u at hu
  intro L t S B' D

  have ht' : 0 < t := by unfold t; positivity
  have hl' : 0 < L := zero_lt_one.trans_le hl
  obtain ⟨E,hE,he'⟩ := h₁ k hk hl hr
  obtain ⟨F,hF,hf⟩ := h₂ k hk hl hr B hB (sqrt_le_iff.mp ht).2 A s hA hs hcost
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp M hM x y j m hx hb hy X Y
  have hM' : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hδ₁ : δ/M ≤ g := (div_le_self hδ.le hM').trans (min_le_left _ _)
  have hδ₂ : δ ≤ c*η^2*√B := min_le_right _ _
  have hxy : (X.card:ℝ)+Y.card ≤ η*L*t/√B := hf p (fun h => hp (Or.inr h)) M hM hx hb
    (hy.mono (by gcongr))
  have hshort {z : ℕ → ℝ} {n : ℕ}
      (hz : turnNear S 0 (u*k) (g*L*u) (linePath p) z n) :
      ((shortRuns D (longSpan d) z n).card:ℝ) ≤ e*L*t := by
    have h := he' p (fun h => hp (Or.inl h)) hz
    rw [show 2*(4*d) = 8*d by omega] at h
    exact h
  have h₃ := hshort (hx.turnNear_of_best (sampleSites_finite _ _ _ hu) hb (by positivity))
  have h₄ := hshort (hy.mono (by gcongr))
  have h₅ := (mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ (longSpan d:ℝ)+1)).trans
    (longSpan_cost he hl' ht' hd)
  have h₆ := (Nat.cast_le (α := ℝ)).mpr (longExceptions_card D (longSpan d) X x j)
  have h₇ := (Nat.cast_le (α := ℝ)).mpr (longExceptions_card D (longSpan d) Y y m)
  push_cast at h₆ h₇
  have h₈ : e*L*t ≤ ε/3*L*t := by
    have hh : e ≤ ε/3 := min_le_left _ _
    gcongr
  linarith only [h₃,h₄,h₅,h₆,h₇,h₈]

end OracleCount.GridCone
