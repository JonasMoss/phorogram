module
public import GridCounts.StableVisitOrderedPack
import Mathlib.Tactic

/-! # Uniform absolute discrepancy outside ordered blocks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The order estimate can use a small error chosen after the largest
physical span in fine widths. This makes the same event work for
all the partitions up to that span, even for adaptive subfamilies.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_ordered_error {R Q A ε q : ℝ} {M : ℕ} (hR : 1 ≤ R) (hQ : 0 < Q)
    (hA : 0 < A) (hM : 0 < M) (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let L := (k:ℝ)*u
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
          BestPath S (fee (linePath p) id 0) x j →
          turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
          ∀ b > (0:ℝ), ∀ P : ℕ, P*b*t^2 ≤ Q → ∀ r < P, ∀ I : Finset ℕ,
            visitOrderedError b P r (linePath p) (A/t^4) M x j y m I ≤ ε*t := by
  have hR' := zero_lt_one.trans_le hR
  let e := ε/(3*R)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨d,hd,g,hg,hc⟩ := stable_bridge_clip hR he (half_pos hq)
  let C := 8*(1+Q/d)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨a,ha,ho⟩ := stable_band_order hR hA hM (div_pos he hC) (half_pos hq)
  refine ⟨min a g,lt_min ha hg,?_⟩
  filter_upwards [hc,ho,self_mem_nhdsWithin] with u hc ho hu k hk hl hr
  change 0 < u at hu
  intro L t S
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  obtain ⟨E,hE,h₁⟩ := hc k hk hl hr
  obtain ⟨F,hF,h₂⟩ := ho k hk hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x y j m hx hb hy b hB P hP r hpr I
  have hc' := h₁ p (fun h => hp (Or.inl h))
  have hx' := hc' (hx.turnNear_of_best (sampleSites_finite _ _ _ hu) hb
    (show 0 ≤ g*L*u by positivity)) d hd le_rfl
  have hy' := hc' (hy.mono (by gcongr; exact min_le_right _ _)) d hd le_rfl
  have hruns := h₂ p (fun h => hp (Or.inr h)) hx hb
    (hy.mono (by gcongr; exact min_le_left _ _))
  have hL' : ((visitLoss (linePath p) (A/t^4) M x j y m).card:ℝ) +
      (visitLoss (linePath p) (A/t^4) M y m x j).card ≤ e/C*L*t := by
    rw [visitLoss_card,visitLoss_card]
    linarith only [hruns]
  have h₃ := mul_le_mul_of_nonneg_left hL' hC.le
  rw [show C*(e/C*L*t) = e*L*t by field_simp] at h₃
  refine (hx.visit_ordered_error hy.1 hB hd hM hpr hP I).trans ?_
  refine (add_le_add (add_le_add ((le_abs_self _).trans hx') ((le_abs_self _).trans hy')) h₃).trans ?_
  change e*L*t + e*L*t + e*L*t ≤ ε*t
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr he.le) ht.le
  change e*L*t ≤ e*R*t at h₄
  exact (add_le_add (add_le_add h₄ h₄) h₄).trans_eq (by unfold e; field_simp; ring)

end OracleCount.GridCone
