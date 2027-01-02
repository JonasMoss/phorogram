module
public import GridCounts.StableSideLimit
public import GridCounts.StableHeightLimit
public import GridCounts.StableDeleteRare
import Mathlib.Tactic

/-! # Vertical separation at almost every missing knot

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The count of missing knots within a small vertical tolerance is
small in both directions, even when two knots are one mesh step
apart. There is no restriction on the length of a disagreement.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {u t a ε R q : ℝ}

theorem sideBins_mono {g h : ℝ} (hg : g ≤ h) (W : ℝ → ℝ) (u : ℝ) (x : ℕ → ℝ) (j : ℕ) :
    sideBins W u g x j ⊆ sideBins W u h x j := by
  intro i hi
  obtain ⟨hi,hw,z,hz,he⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi,hw,z,hz,he.trans hg⟩

private theorem inside_scale (ht : 0 < t) (hut : u*t^5 = 1) (ha : 0 < a) (ε L : ℝ) :
    8*(ε*a^6/256*L*u)/(a^2/(2*t^2))^3 = ε/4*L*t := by
  rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr hut]
  field_simp
  ring

theorem stable_separation (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
            turnNear S 0 (u*k) (δ*L*u) (linePath p) x j →
            turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
            ((missedKnots x j y m).card:ℝ) ≤
              ((heightOff (linePath p) (c/t^4) x j y m).card:ℝ) + ε*L*t := by
  have he : 0 < ε/4 := by positivity
  obtain ⟨a,ha,d,hd,h⟩ := stable_delete hR he (half_pos hq)
  obtain ⟨b,hb,f,hf,h'⟩ := stable_side hR he (half_pos hq)
  let δ := min (min d f) (ε*a^6/256)
  let c := min b (a^4/16)
  refine ⟨c,lt_min hb (by positivity),δ,lt_min (lt_min hd hf) (by positivity),?_⟩
  filter_upwards [h,h',self_mem_nhdsWithin] with u h h' hu k hk hl hr
  change 0 < u at hu
  obtain ⟨E,hE,h₁⟩ := h k hk hl hr
  obtain ⟨F,hF,h₂⟩ := h' k hk hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x y j m hx hy
  let L := (k:ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  let s := a^2/(2*t^2)
  have ht : 0 < t := by unfold t; positivity
  have hs : 0 < s := by unfold s; positivity
  have hut := (jump_units hu (show t = _ from rfl)).1
  have hle {v : ℝ} (h : δ ≤ v) : δ*L*u ≤ v*L*u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (zero_le_one.trans hl)) hu.le
  have hdel := h₁ p (fun h => hp (Or.inl h)) (hx.mono (hle ((min_le_left _ _).trans (min_le_left _ _))))
  have hc : c/t^4 ≤ b/t^4 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  have hside := (Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_card
    (sideBins_mono hc (linePath p) u y m))).trans
    (h₂ p (fun h => hp (Or.inr h)) (hy.mono (hle ((min_le_left _ _).trans (min_le_right _ _)))))
  have hm : c/t^4 ≤ s^2/4 :=
    (div_le_div_of_nonneg_right (min_le_right b (a^4/16)) (by positivity : 0 ≤ t^4)).trans_eq
      (by unfold s; ring)
  have h₃ := (Nat.cast_le (α:=ℝ)).mpr (hx.1.height_miss (W:=linePath p) hy.1 hu hs hm (a/t^2))
  push_cast at h₃
  rw [show 2*s = a^2/t^2 by unfold s; ring] at h₃
  have h₄ : ((heightInside (linePath p) s x j y m).card:ℝ) ≤ 8*(δ*L*u)/s^3 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hy.height_inside hx.1 (sampleSites_finite _ _ _ hu) hs]
  have h₅ : 8*(δ*L*u)/s^3 ≤ ε/4*L*t :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hle (min_le_right _ _)) (by norm_num)) (by positivity)).trans_eq (inside_scale ht hut ha ε L)
  linarith only [h₃,h₄,h₅,hdel,hside]

end OracleCount.GridCone
