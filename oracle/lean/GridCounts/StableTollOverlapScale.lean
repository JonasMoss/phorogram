module
public import GridCounts.StableTollOverlapOff
import Mathlib.Tactic

/-! # Balancing the width and oscillation bounds locally

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use s = K/t. A cell has length proportional to s². The allowed
zero-price excess is proportional to hsu.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u h s t D M α ε δ η B C q c R V : ℝ} {K k : ℕ}

theorem toll_overlap_scale (hD : 0 < D) (hM : 4 ≤ M) (hm : 8*D^2 ≤ M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : δ ≤ α*c/(16*4096^2*M)) (hu : 0 < u) (hus : u ≤ s)
    (hs : s ≤ 1/D) (hh : 0 < h) (hh' : h ≤ 1) :
    let d := (D*s)^2
    let γ := δ*(h*s*u)
    let H := √(M*γ*s^2)
    d ≤ 1 ∧ 2*γ ≤ H ∧ 8*γ*d ≤ H^2 ∧
      16*(4096*H)^2 ≤ α*(h*s*u)*(c*s^2) := by
  intro d γ H
  have hpos := hu.trans_le hus
  have hm' : 0 < M := by linarith only [hM]
  have hg : 0 < γ := by unfold γ; positivity
  have h₁ : γ ≤ s^2 := by
    have h₂ : γ ≤ h*s*u := mul_le_of_le_one_left (by positivity) hδ'
    rw [sq]
    exact h₂.trans (mul_le_mul (mul_le_of_le_one_left hpos.le hh') hus hu.le hpos.le)
  have hH : H^2 = M*γ*s^2 := Real.sq_sqrt (by positivity)
  refine ⟨pow_le_one₀ (by positivity) (by rw [mul_comm]; exact (le_div_iff₀ hD).mp hs),
    ?_,?_,?_⟩
  · apply le_of_sq_le_sq _ (by unfold H; positivity)
    rw [hH]
    calc
      _ = 4*γ*γ := by ring
      _ ≤ M*γ*s^2 := by gcongr
  · rw [hH]
    unfold d
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ γ*s^2 by positivity)]
  rw [mul_pow,hH]
  have h₂ := (le_div_iff₀ (by positivity : 0 < 16*4096^2*M)).mp he
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ h*s*u*s^2 by positivity)
  unfold γ
  linarith only [h₃]

theorem toll_overlap_budget (hD : 0 < D) (hM : 0 < M)
    (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ)
    (h₁ : 4*B/ε ≤ D) (h₂ : 16*C*D^3/(ε*c) ≤ M)
    (hu : 0 < u) (ht : 0 < t) (hK : 0 < K) (hs : s = (K:ℝ)/t)
    (hs' : s ≤ ε*c/(16*D^2)) (hh : 0 < h) :
    let d := (D*s)^2
    let γ := δ*(h*s*u)
    let H := √(M*γ*s^2)
    B*K/√d + (C*γ*√d/H^2+1)*(4*d/(c*s^2)*K) + ε*δ/4*h*(K*u)/γ ≤ ε*t := by
  intro d γ H
  have hs₀ : 0 < s := by rw [hs]; positivity
  have hg : 0 < γ := by unfold γ; positivity
  have hH : H^2 = M*γ*s^2 := Real.sq_sqrt (by positivity)
  have hd : √d = D*s := Real.sqrt_sq (by positivity)
  rw [hd,hH,add_mul (C*γ*(D*s)/_),one_mul]
  have h₃ : B*K/(D*s) ≤ ε*t/4 := by
    rw [hs]
    have h₁' := (div_le_iff₀ hε).mp h₁
    field_simp
    linarith only [h₁']
  have h₄ : C*γ*(D*s)/(M*γ*s^2)*(4*d/(c*s^2)*K) ≤ ε*t/4 := by
    unfold d
    rw [hs]
    have h₂' := (div_le_iff₀ (mul_pos hε hc)).mp h₂
    field_simp
    linarith only [h₂']
  have h₅ : 4*d/(c*s^2)*K ≤ ε*t/4 := by
    unfold d
    rw [hs] at hs' ⊢
    field_simp at hs' ⊢
    linarith only [hs']
  have h₆ : ε*δ/4*h*(K*u)/γ = ε*t/4 := by
    unfold γ
    rw [hs]
    field_simp
  linarith only [h₃,h₄,h₅,h₆]

end OracleCount.GridCone
