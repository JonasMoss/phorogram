module
public import GridCounts.StableVisitRange
public import GridCounts.StableBridgeNear
public import GridCounts.StableSigned
import Mathlib.Tactic

/-! # Deep visits on the microscopic time scale

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The same excess and price intervals work for every sufficiently large
fixed multiple of the fine width. Round the cell width up to the lattice.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_visit_window {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∃ B₀ > (0:ℝ), ∀ B ≥ B₀, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      let D := (⌈(B/t^2)/u⌉₊ : ℝ)*u
      B/t^2 ≤ D ∧ D ≤ 2*(B/t^2) ∧
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (δ*u) (linePath p) y m →
          (((occupiedCells D y m).filter (deepVisitOpt u (u*k) D (linePath p))).card:ℝ)
            ≤ ε/√D := by
  obtain ⟨δ,hδ,κ,hκ,M,hM,he⟩ := stable_visit_range hR hε hq
  obtain ⟨B₀,hB₀,hb⟩ := visit_scale_mesh hκ hM
  refine ⟨δ,hδ,B₀,hB₀,?_⟩
  intro B hB
  filter_upwards [he,hb B hB,self_mem_nhdsWithin] with u he hb hu k hk hl hr t D
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hB' := hB₀.trans_le hB
  have hn : 1 ≤ (⌈(B/t^2)/u⌉₊ : ℝ) :=
    Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  obtain ⟨hD,hD',h₁,h₂,h₃⟩ := hb
  exact ⟨hD,hD',he k hk hl hr (le_mul_of_one_le_left hu.le hn) rfl h₁ h₂ h₃⟩

theorem stable_visit_signed {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∃ B₀ > (0:ℝ), ∀ B ≥ B₀, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      let D := (⌈(B/t^2)/u⌉₊ : ℝ)*u
      B/t^2 ≤ D ∧ D ≤ 2*(B/t^2) ∧
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃β : ℝ⦄ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, |β| ≤ a → BridgeOpt k u β p y m →
          (((occupiedCells D y m).filter (deepVisitOpt u (u*k) D (linePath p))).card:ℝ)
            ≤ ε/√D := by
  obtain ⟨δ,hδ,B₀,hB₀,he⟩ := stable_visit_window hR hε (half_pos hq)
  obtain ⟨K,hK,hf⟩ := stable_negative_count hR (half_pos hq)
  let a := min (1/2) (δ/K)
  refine ⟨a,by unfold a; positivity,B₀,hB₀,?_⟩
  intro B hB
  filter_upwards [he B hB,hf,self_mem_nhdsWithin] with u he hf hu k hk hl hr t D
  change 0 < u at hu
  obtain ⟨hD,hD',E,hE,he⟩ := he k hk hl hr
  obtain ⟨F,hF,hf⟩ := hf k hk hr
  refine ⟨hD,hD',E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq
    (add_halves q)),?_⟩
  intro p hp β y m hβ hy
  apply he p (fun h => hp (.inl h))
  obtain ⟨hz₁,hz₂⟩ := le_min_iff.mp hβ
  refine (hy.near hk hu (hz₁.trans_lt (by norm_num))).mono ?_
  refine (mul_le_mul_of_nonneg_left (hf p (fun h => hp (.inr h)))
    (show 0 ≤ linePrice u |β| by unfold linePrice; positivity)).trans ?_
  rw [← mul_one K,linePrice_window hu,mul_one]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hK).mp hz₂) hu.le

end OracleCount.GridCone
