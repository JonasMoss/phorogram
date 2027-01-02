module
public import GridCounts.StableRampLimit
import Mathlib.Tactic

/-! # Scales for the ramp test along runs of bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
In fine width units the cell has width B^140. A run of B^70 times a
polynomial in d bins pays for starts near each exceptional cell. Its
length is eventually at most B^71, against an exceptional cell rate
of order B^(-74). The shorter B^69 runs pay for excessive span.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem rampSpan_bound : ∀ᶠ d : ℕ in atTop,
    ((2^(70*d)*(70*d+1)^4 : ℕ):ℝ)+1 ≤ ((2:ℝ)^d)^71 := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ) < 2)).eventually
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/(71^4+1)))] with d hd h
  have h₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h₂ : (d:ℝ)^4 ≤ 1/(71^4+1)*2^d := (div_le_iff₀ (by positivity)).mp h
  have h₃ : (70*(d:ℝ)+1)^4+1 ≤ 2^d := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 70*(d:ℝ)+1)
      (show 70*(d:ℝ)+1 ≤ 71*d by linarith) 4
    linarith only [hh,h₂,one_le_pow₀ (n := 4) h₁]
  push_cast
  rw [← pow_mul,show d*71 = 70*d+d by omega,pow_add]
  linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (2:ℝ)^(70*d)),
    one_le_pow₀ (n := 70*d) (by norm_num : (1:ℝ) ≤ 2)]

variable {B G t K J ε : ℝ}

theorem ramp_run_scale (hB : 1 ≤ B) (hG : 0 < G) (hg : 8*G ≤ B) (ht : B^140 ≤ t) :
    let Z := B^140/t^2
    let H := B^72/t^4
    let γ := G/t^6
    Z ≤ 1 ∧ 2*γ ≤ H ∧ 8*γ*Z ≤ H^2 ∧ γ*√Z/H^2 = G*t/B^74 ∧ √Z = B^70/t := by
  have hB' := zero_lt_one.trans_le hB
  have ht₁ := (one_le_pow₀ hB).trans ht
  have ht' := zero_lt_one.trans_le ht₁
  have hs : √(B^140/t^2) = B^70/t := by
    rw [sqrt_div (by positivity),sqrt_sq ht'.le,show B^140 = (B^70)^2 by ring,
      sqrt_sq (by positivity)]
  refine ⟨(div_le_one (by positivity)).mpr (ht.trans (le_self_pow₀ ht₁ (by norm_num))),?_,?_,?_,hs⟩
  · have h : 2*G ≤ B^72*t^2 :=
      le_trans (by linarith only [hG,hg] : 2*G ≤ B)
        ((le_self_pow₀ hB (by norm_num : 72 ≠ 0)).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht₁)))
    field_simp
    linarith only [h]
  · have h := hg.trans (le_self_pow₀ hB (by norm_num : 4 ≠ 0))
    field_simp
    linarith only [h]
  · rw [hs]
    field_simp

theorem ramp_run_budget {P M : ℕ} (hB : 1 ≤ B) (hG : 0 < G) (ht : B^140 ≤ t)
    (hK : 0 < K) (hJ : 0 < J) (hP : (P:ℝ)+1 ≤ B^71) (hM : (M:ℝ) ≤ B^69)
    (he : (4*(K*G+1)+J)/ε ≤ B) (hε : 0 < ε) :
    4*((P:ℝ)+1)*(K*(G*t/B^74)+1) + J*M/(B^70/t) ≤ ε*t := by
  have hB' := zero_lt_one.trans_le hB
  have ht' := lt_of_lt_of_le (by positivity) ht
  have ht₁ : 1 ≤ t/B^74 := (one_le_div (by positivity)).mpr
    ((pow_le_pow_right₀ hB (by norm_num : 74 ≤ 140)).trans ht)
  have ha := (div_le_iff₀ hε).mp he
  calc
    _ ≤ 4*B^71*(K*(G*t/B^74)+t/B^74) + J*B^69/(B^70/t) := by gcongr
    _ = (4*(K*G+1)+J*B^2)*t/B^3 := by field_simp
    _ ≤ (4*(K*G+1)+J)*B^2*t/B^3 := by
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) hB) (show 0 ≤ 4*(K*G+1) by positivity)]
    _ ≤ B*ε*B^2*t/B^3 := by gcongr
    _ = _ := by field_simp

end OracleCount.GridCone
