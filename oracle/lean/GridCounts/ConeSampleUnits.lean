module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Uniform sample lengths and grid thresholds

For oracle/notes/ratio-one-general.md, §3, Lemma 1. When the absolute
reference slope and density are bounded above and away from zero, the
physical trial length is comparable with the inverse cube root of the
sample size. The constants can be chosen before the trial centers.
-/

open Set Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem sample_units {m M δ Δ : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hδ : 0 < δ) (hΔ : δ ≤ Δ) :
    ∃ l H : ℝ, 0 < l ∧ l ≤ H ∧ ∀ {N : ℕ} {τ σ y : ℝ},
      0 < τ → (N:ℝ)*τ^3 = 1 → δ ≤ |σ| → |σ| ≤ Δ → m ≤ y → y ≤ M →
        ∃ h : ℝ, l*τ ≤ h ∧ h ≤ H*τ ∧ (N:ℝ)*h^3*σ^2 = y := by
  have hΔ' := hδ.trans_le hΔ
  let l := min 1 (m/Δ^2)
  let H := max 1 (M/δ^2)
  have hl : 0 < l := by unfold l; positivity
  have hl' : l ≤ 1 := min_le_left _ _
  have hH : 1 ≤ H := le_max_left _ _
  have hH' : 0 < H := (div_pos (hm.trans_le hM) (sq_pos_of_pos hδ)).trans_le (le_max_right _ _)
  have hle := hl'.trans hH
  refine ⟨l,H,hl,hle,?_⟩
  intro N τ σ y hτ hn hs hs' hy hy'
  have hlb : l^3 * Δ^2 ≤ m := by
    apply (le_div_iff₀ (by positivity : 0 < Δ^2)).mp
    exact (pow_le_of_le_one hl.le hl' (by decide)).trans (min_le_right _ _)
  have hub : M ≤ H^3 * δ^2 := by
    apply (div_le_iff₀ (by positivity : 0 < δ^2)).mp
    exact (le_max_right _ _).trans (le_self_pow₀ hH (by decide))
  have hs₁ : δ^2 ≤ σ^2 := by simpa using pow_le_pow_left₀ hδ.le hs 2
  have hs₂ : σ^2 ≤ Δ^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hs' 2
  obtain ⟨s,⟨ha,hb⟩,he⟩ := intermediate_value_Icc (f := fun z => z^3*σ^2)
    hle (by fun_prop) (show y ∈ Icc (l^3*σ^2) (H^3*σ^2) from
      ⟨(mul_le_mul_of_nonneg_left hs₂ (by positivity)).trans (hlb.trans hy),
        (hy'.trans hub).trans (mul_le_mul_of_nonneg_left hs₁ (by positivity))⟩)
  refine ⟨s*τ,mul_le_mul_of_nonneg_right ha hτ.le,mul_le_mul_of_nonneg_right hb hτ.le,?_⟩
  calc
    _ = ((N:ℝ)*τ^3)*(s^3*σ^2) := by ring
    _ = y := by rw [hn,one_mul]; exact he

end OracleCount.GridCone
