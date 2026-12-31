module
public import GridCounts.StablePinCost
public import GridCounts.StableSlideWideRun
import Mathlib.Tactic

/-! # How many endpoints are prescribed?

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The number of distinct prescribed sites is at most twice the
number of wide bins. The reciprocal square-root bound on the latter
is uniform over all choices of the optimal route.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def widePins (D : ℝ) (x : ℕ → ℝ) (j : ℕ) : Finset ℝ :=
  (longBins x j D).image x ∪ (longBins x j D).image fun i => x (i+1)

variable {S : Set ℝ} {l r D : ℝ} {x y : ℕ → ℝ} {j m : ℕ}

theorem pinsWide_iff : pinsWide D x j y m ↔ ∀ z ∈ widePins D x j, UsesSite y m z := by
  constructor
  · intro h z hz
    rcases mem_union.mp hz with h₀|h₀
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h₀
      exact (h i (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2).1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h₀
    exact (h i (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2).2
  · intro h i hi hd
    have hm : i ∈ longBins x j D := mem_filter.mpr ⟨mem_range.mpr hi,hd⟩
    exact ⟨h _ (mem_union_left _ (mem_image_of_mem x hm)),
      h _ (mem_union_right _ (mem_image_of_mem (fun v => x (v+1)) hm))⟩

theorem Route.pin_sites (hx : Route S l r x j) (D : ℝ) :
    ∀ z ∈ widePins D x j, z ∈ S ∩ Icc l r := by
  have h : pinsWide D x j x j := fun i hi _ => ⟨⟨i,hi.le,rfl⟩,⟨i+1,hi,rfl⟩⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := pinsWide_iff.mp h _ hz
  exact hx.site hi

theorem widePins_card (D : ℝ) (x : ℕ → ℝ) (j : ℕ) :
    (widePins D x j).card ≤ 2*(wideStarts D 1 x j).card := by
  have h : longBins x j D ⊆ wideStarts D 1 x j := by
    intro i hi
    obtain ⟨hr,hd⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hr,i,i+1,by omega,by omega,by omega,mem_range.mp hr,by omega,hd⟩
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_le_card h))
    (card_image_le.trans (card_le_card h)))

theorem stable_pin_sites {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ B > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ,
      0 < n → 1 ≤ (n:ℝ)*u → (n:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route (latticeSites 0 u) 0 (u*n) x j →
            BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j →
            ((widePins (B/t^2) x j).card:ℝ) ≤ K*t/√B := by
  obtain ⟨K,hK,h⟩ := stable_wide_starts hR hq
  refine ⟨2*K,by positivity,?_⟩
  intro B hB
  filter_upwards [h,stable_large_scale.eventually_ge_atTop (√B),
    self_mem_nhdsWithin] with u h ht hu n hn hl hr
  change 0 < u at hu
  intro t
  have ht₀ : 0 < t := by unfold t; positivity
  have he : B/t^2 ≤ 1 := (div_le_one (by positivity)).mpr ((sqrt_le_iff.mp ht).2)
  obtain ⟨E,hE,hf⟩ := h n hn hl hr _ (by positivity) he
  refine ⟨E,hE,?_⟩
  intro p hp x j hx hb
  have hc := hf p hp 1 (by decide) (hx.turnNear_of_best (sampleSites_finite _ _ _ hu)
    hb (by norm_num))
  rw [sqrt_div hB.le,sqrt_sq ht₀.le,Nat.cast_one,mul_one] at hc
  have hw := Nat.cast_le (α:=ℝ) |>.mpr (widePins_card (B/t^2) x j)
  push_cast at hw
  exact hw.trans ((mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by field_simp))

end OracleCount.GridCone
