module
public import GridCounts.StableVisitRange
import Mathlib.Tactic

/-! # A signed reference at a fixed multiple of the fine width

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Round up T⁶ fine widths. This gives room for the trials, while the
extra bin costs at most a quarter of the cubed cell width.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_signed_visit_mesh {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ H > (0:ℝ), ∀ᶠ T : ℝ in atTop,
      ∃ a > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ β : ℝ, |β| ≤ a →
        let t := (1/u)^((1:ℝ)/5)
        let D := (⌈(T^6/t^2)/u⌉₊ : ℝ)*u
        T^6/t^2 ≤ D ∧ D ≤ 2*(T^6/t^2) ∧
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (δ*u) (linePath p) y m →
            (((occupiedCells D y m).filter (deepVisitAt u (u*k) D (linePrice u β) (linePath p))).card:ℝ)
              ≤ H/T^4/√D := by
  obtain ⟨H,hH,h⟩ := stable_signed_visit_range hR hq
  refine ⟨H,hH,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),h] with T hT he
  obtain ⟨a,ha,δ,hδ,κ,hκ,M,hM,hm,hf⟩ := he
  have ht₀ := zero_lt_one.trans_le hT
  refine ⟨min a (1/4),by positivity,δ,hδ,?_⟩
  filter_upwards [hf,visit_scale_mesh_rate hκ hM (one_le_pow₀ hT) hm,
    self_mem_nhdsWithin] with u hf hs hu k hk hl hr β hβ t D
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hn : 1 ≤ (⌈(T^6/t^2)/u⌉₊ : ℝ) := Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  have hd' : u ≤ D := le_mul_of_one_le_left hu.le hn
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs
  obtain ⟨hβ,hβ'⟩ := le_min_iff.mp hβ
  have hv : linePrice u β ≤ D^3/4 := by
    obtain ⟨ht₁,ht₂,_⟩ := jump_units hu (show t = _ from rfl)
    have hw : (u^3)^((2:ℝ)/5) = 1/t^6 := by
      apply (eq_div_iff (by positivity)).mpr
      rw [← ht₂] at ht₁
      convert ht₁ using 1
      ring
    have h₀ : 1/t^2 ≤ D := (div_le_div_of_nonneg_right (one_le_pow₀ hT)
      (sq_nonneg t)).trans h₁
    rw [linePrice,hw]
    refine (mul_le_mul_of_nonneg_right ((le_abs_self β).trans hβ') (by positivity : 0 ≤ 1/t^6)).trans ?_
    exact (show 1/4*(1/t^6) = (1/t^2)^3/4 by ring).trans_le
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₀ 3) (by norm_num))
  obtain ⟨E,hE,he⟩ := hf k hk hl hr hd' rfl h₃ h₄ h₅ β hβ hv
  exact ⟨h₁,h₂,E,hE,he⟩

end OracleCount.GridCone
