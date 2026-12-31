module
public import GridCounts.StableStripCount
import Mathlib.Tactic

/-! # Uniform exclusion of bounded runs through empty strips

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The same exceptional set works at all margins D at least the
natural width and for every strip height at most D²/4.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


private theorem strip_scale {t u b : ℝ} (ht : 0 < t) (hut : u*t^5 = 1) (hb : 0 < b)
    (e L : ℝ) : 8*(e*b/8*L*u)/(b/t^2*(1/t^2)^2) = e*L*t := by
  rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr hut]
  field_simp

private theorem strip_delete {t a b : ℝ} (hab : b ≤ a^2)
    (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) :
    deleteExceptions W (b/t^2) (a/t^2) x j ⊆ deleteExceptions W (a^2/t^2) (a/t^2) x j := by
  intro i hi
  obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
  have hle := div_le_div_of_nonneg_right hab (sq_nonneg t)
  exact Finset.mem_filter.mpr ⟨hi,h.imp (fun h => h.trans hle)
    (fun h => h.imp (fun h => h.trans hle) id)⟩

theorem stable_strip {R ε q : ℝ} {M : ℕ} (hR : 1 ≤ R) (hM : 0 < M)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        let L := (k:ℝ)*u
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
            turnNear S 0 (u*k) (δ*L*u) (linePath p) x j →
            turnNear S 0 (u*k) (δ*L*u) (linePath p) y m →
            ∀ D ≥ 1/t^2, ∀ H ≤ D^2/4,
              ((stripStarts u H D M (linePath p) x j y m).card:ℝ) ≤ ε*L*t := by
  let e := ε/(2*M)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨a,ha,d,hd,h⟩ := stable_delete hR he hq
  let b := min (a^2) 1
  have hb : 0 < b := lt_min (by positivity) one_pos
  let δ := min d (e*b/8)
  have hδ : 0 < δ := lt_min hd (by positivity)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu k hk hl hr
  change 0 < u at hu
  let t := (1/u)^((1:ℝ)/5)
  let L := (k:ℝ)*u
  have ht : 0 < t := by unfold t; positivity
  have hut := (jump_units hu (show t = _ from rfl)).1
  have hle {v : ℝ} (h : δ ≤ v) : δ*L*u ≤ v*L*u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (zero_le_one.trans hl)) hu.le
  obtain ⟨E,hE,hdel⟩ := h k hk hl hr
  refine ⟨E,hE,?_⟩
  intro p hp x y j m hx hy D hD H hH
  have h₀ := hdel p hp (hx.mono (hle (min_le_left _ _)))
  have h₁ := (Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_card
    (strip_delete (t:=t) (min_le_left (a^2) 1) (linePath p) x j))).trans h₀
  have h₂ : b/t^2 ≤ D :=
    (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg t)).trans hD
  have h₃ : 8*(δ*L*u)/(b/t^2*D^2) ≤ e*L*t := by
    refine le_trans ?_ (strip_scale ht hut hb e L).le
    have h' := hle (min_le_right d (e*b/8))
    gcongr
  have hc := (hy.strip_count hx.1 hu (by positivity : 0 < b/t^2) h₂ hH (a/t^2)).trans
    (add_le_add h₁ h₃)
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (stripStarts_le (M:=M) (u:=u) (H:=H) (D:=D)
    (W:=linePath p) (x:=x) (j:=j) (y:=y) (m:=m))
  rw [Nat.cast_mul] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans_eq
    (by change (M:ℝ)*(e*L*t+e*L*t) = ε*L*t; unfold e; field_simp; ring))

end OracleCount.GridCone
