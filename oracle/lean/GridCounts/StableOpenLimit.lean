module
public import GridCounts.StableOpenCount
import Mathlib.Tactic

/-! # All crossing bins are rare on bounded windows

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the chord test for nearby endpoints and the split test at
positive resolution elsewhere. There is no width, height or minimum
spacing assumption in the conclusion.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {u t B c R ε q : ℝ}

private theorem crossing_scale (ht : 0 < t) (hut : u*t^5 = 1) (hB : 0 < B)
    (hc : 0 < c) (e L : ℝ) :
    e*c^2/B*L*u/((c/t^4)^2/(B/t^2)) = e*L*t := by
  rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr hut]
  field_simp

theorem stable_crossings (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath p) id 0) x j →
            turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
            ((crossingBins (linePath p) x j y m).card:ℝ) ≤ ε*L*t := by
  let e := ε/11
  have he : 0 < e := by unfold e; positivity
  have hq' : 0 < q/3 := by positivity
  obtain ⟨K,hK,h₁⟩ := stable_near_budget hR hq'
  obtain ⟨c,hc,d,hd,h₂⟩ := stable_separation hR he hq'
  let B := exp (K/e)
  have hB : 0 < B := exp_pos _
  let a := c^2/B^3
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨f,hf,h₃⟩ := stable_geometry ha (show 0 < B^2 by positivity) he hq'
  let δ := min (min 1 d) (min f (e*c^2/B))
  have hδ : 0 < δ := lt_min (lt_min one_pos hd) (lt_min hf (by positivity))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h₁,h₂,h₃,self_mem_nhdsWithin] with u h₁ h₂ h₃ hu k hk hl hr
  change 0 < u at hu
  obtain ⟨E,hE,hb⟩ := h₁ k hk hl hr
  obtain ⟨F,hF,hs⟩ := h₂ k hk hl hr
  obtain ⟨G,hG,hg⟩ := h₃ k hk hl
  refine ⟨E ∪ F ∪ G,(measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hE hF)) hG).trans_eq (by ring)),?_⟩
  intro p hp x y j m hx hx' hy
  let L := (k:ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  have hut := (jump_units hu (show t = _ from rfl)).1
  have hs₀ := sampleSites_finite 0 0 (u*k) hu
  have hle {v : ℝ} (h : δ ≤ v) : δ*L*u ≤ v*L*u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (zero_le_one.trans hl)) hu.le
  have h₀ : δ*L*u ≤ L*u := by
    simpa only [one_mul] using hle (show δ ≤ 1 from (min_le_left _ _).trans (min_le_left _ _))
  have h₁ := hle (show δ ≤ d from (min_le_left _ _).trans (min_le_right _ _))
  have h₂ := hle (show δ ≤ f from (min_le_right _ _).trans (min_le_left _ _))
  have hx₀ := hx.turnNear_of_best hs₀ hx' (show 0 ≤ δ*L*u by unfold L; positivity)
  have hlong {z : ℕ → ℝ} {v : ℕ}
      (hz : turnNear (latticeSites 0 u) 0 (u*k) (δ*L*u) (linePath p) z v) :
      ((longBins z v (B/t^2)).card:ℝ) ≤ e*L*t :=
    (mark_long ht hK he hz.1.inc (hb p (fun h => hp (Or.inl (Or.inl h))) (hz.mono h₀))).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he.le hl) ht.le)
  have hlow {z w : ℕ → ℝ} {v n : ℕ}
      (hz : turnNear (latticeSites 0 u) 0 (u*k) (δ*L*u) (linePath p) z v)
      (hw : turnNear (latticeSites 0 u) 0 (u*k) (δ*L*u) (linePath p) w n) :
      ((lowSites (linePath p) (c/t^4) z v w n).card:ℝ) ≤ e*L*t :=
    (hz.1.lowSites_le hw.1 _ _).trans (sub_le_iff_le_add'.mpr
      (hs p (fun h => hp (Or.inl (Or.inr h))) (hz.mono h₁) (hw.mono h₁)))
  have hsites := (Nat.cast_le (α:=ℝ)).mpr (crossSites_le (linePath p) (c/t^4) (B/t^2) x j y m)
  push_cast at hsites
  have hsites' := hsites.trans (add_le_add (add_le_add
    (add_le_add (hlow hx₀ hy) (hlow hy hx₀)) (hlong hx₀)) (hlong hx₀))
  have hgeom := hg p (fun h => hp (Or.inr h)) hx hx' (hy.mono h₂)
  have hgeo : ((crossBins (linePath p) (a/t^2) ((B/t^2)^2) x j y m).card:ℝ) ≤ e*L*t := by
    rw [show (B/t^2)^2 = B^2/t^4 by ring]
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hgeom
  have hprice : δ*L*u/((c/t^4)^2/(B/t^2)) ≤ e*L*t :=
    (div_le_div_of_nonneg_right (hle ((min_le_right _ _).trans (min_le_right _ _)))
      (by positivity)).trans_eq (crossing_scale ht hut hB hc e L)
  have hscale : a/t^2*(B/t^2)^3 ≤ (c/t^4)^2 := by
    unfold a
    apply le_of_eq
    field_simp
  refine (hy.crossing_count hx hx' hs₀ (by positivity) (by positivity) (by positivity) hscale).trans ?_
  refine (add_le_add (add_le_add (add_le_add (hlong hy)
    (mul_le_mul_of_nonneg_left hsites' (by norm_num))) hgeo) hprice).trans_eq ?_
  unfold e L t
  ring

end OracleCount.GridCone
