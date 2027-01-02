module
public import GridCounts.StableRampScale
public import GridCounts.StableRampSeries
public import GridCounts.StableRampCells
import Mathlib.Tactic

/-! # A uniform bound on cells with large height oscillation

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use tilt 2γ/H on the initial grid. An exceptional cell has two near paths whose height difference varies by more than 512H from the left endpoint. The witnesses may depend on the cell.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_ramp {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ {γ H d : ℝ} {n : ℕ}, 0 < d → d ≤ 1 → (n:ℝ)*d ≤ u*k → 0 < γ → 2*γ ≤ H →
        8*γ*d ≤ H^2 →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ((rampCells (latticeSites 0 u) (u*k) γ H d n (linePath p)).card:ℝ) ≤
            K*γ*√d/H^2 := by
  obtain ⟨K,hK,hm⟩ := stable_ramp_mean hR
  refine ⟨16*K/q,by positivity,?_⟩
  filter_upwards [hm] with u hm k hk hl hr γ H d n hd hd' hn hγ hH he
  have hH' := lt_of_lt_of_le (by positivity : 0 < 2*γ) hH
  let h := 2*γ/H
  have hh : 0 < h := by unfold h; positivity
  have hh' : h ≤ 1 := (div_le_one hH').mpr hH
  have hc : 3*γ + 2*h^2*d ≤ 2*h*H := by
    unfold h
    field_simp
    linarith only [he]
  let S := latticeSites 0 u
  let F (a : ℕ) (p : Path × Path) :=
    γ*((rampBad S (u*k) γ (H/2^a) (d/256^a) (n*256^a) (linePath p)).card:ℝ)
  let B := K*(1+h)*h^2*√d
  have hB : 0 < B := by unfold B; positivity
  have hv (a : ℕ) : ∃ V : Path × Path → ℝ, Integrable V lineLaw ∧
      (∫ p, V p ∂lineLaw) ≤ B/2^a ∧ ∀ᵐ p ∂lineLaw, 0 ≤ V p ∧ F a p ≤ V p := by
    obtain ⟨ha,hb,hc'⟩ := ramp_subgrid hd hd' n a
    obtain ⟨V,hi,hv,hg⟩ := hm k hk hl hr ha hb (hc'.le.trans hn) hγ (by positivity)
      (ramp_subgrid_cost hd hc a)
    exact ⟨V,hi,hv.trans (ramp_subgrid_mean hK hh.le hd a),hg⟩
  obtain ⟨E,hE,hf⟩ := ramp_series F hB hq hv
  refine ⟨E,hE,?_⟩
  intro p hp
  obtain ⟨N,hN⟩ := rampCells_card S (u*k) γ hd hH' n (linePath p)
  have ht := hf p hp N
  unfold F at ht
  rw [← mul_sum,← Nat.cast_sum] at ht
  apply le_of_mul_le_mul_left _ hγ
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN) hγ.le).trans (ht.trans ?_)
  unfold B
  calc
    _ ≤ 2*(K*2*h^2*√d)/q := by gcongr; linarith only [hh']
    _ = _ := by unfold h; field_simp; ring

end OracleCount.GridCone
