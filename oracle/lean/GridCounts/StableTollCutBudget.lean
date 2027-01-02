module
public import GridCounts.StableTollFixedCut
import Mathlib.Tactic

/-! # Balancing the costs for exact interval cuts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The count bound pays for the correction to the nearby wide edge.
The relative size of the search interval precedes the mesh.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v P d e D M B : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j m a b i k K N : ℕ} {I J : Finset ℕ}
variable {R u t h δ ε ρ c L : ℝ}

theorem toll_cut_budget (hε : 0 < ε) (hδ : 0 < δ) (hB : 0 < B)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hl : L ≤ R) (ht : 0 < t)
    (hu : 0 < u) (hh : 0 < h) (hv : |v| *t = 2*h*u)
    (hK : 0 < K) (hN : (N:ℝ) ≤ ε/(8*B)*K) (hj : (j:ℝ) ≤ B*t) {G : ℝ}
    (hg : G ≤ B*(2*h)*u) :
    (N:ℝ)*(K*G) + K*(j*(ε/(4*B)*(h*((K:ℝ)/t)*u)) +
        ((K+1:ℝ)*(ε/(16*R)*L*t*|v|) + (2*(ε*δ/(16*B))*t)*(K*(B/δ*|v|)))) ≤
        ε*h*u*K^2 := by
  have hr := zero_lt_one.trans_le hR
  have h₁ : (N:ℝ)*(K*G) ≤ ε*h*u*K^2/4 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg
      (Nat.cast_nonneg K)) (Nat.cast_nonneg N)).trans ?_
    refine (mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ (K:ℝ)*(B*(2*h)*u))).trans_eq ?_
    field_simp
    ring
  have h₂ : (j:ℝ)*(ε/(4*B)*(h*((K:ℝ)/t)*u)) ≤ ε*h*u*K/4 := by
    refine (mul_le_mul_of_nonneg_right hj (by positivity)).trans_eq ?_
    field_simp
  have h₃ : (K+1:ℝ)*(ε/(16*R)*L*t*|v|) ≤ ε*h*u*K/4 := by
    have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
    have hl' := zero_lt_one.trans_le hL
    calc
      _ ≤ (2*K:ℝ)*(ε/(16*R)*R*t*|v|) := by gcongr; linarith only [hk]
      _ = ε/(16*R)*R*(|v| *t)*(2*K) := by ring
      _ = _ := by rw [hv]; field_simp; ring
  have h₄ : (2*(ε*δ/(16*B))*t)*(K*(B/δ*|v|)) = ε*h*u*K/4 := by
    rw [show (2*(ε*δ/(16*B))*t)*(K*(B/δ*|v|)) = ε*(|v| *t)*K/8 by field_simp; ring,hv]
    ring
  rw [h₄]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg K),
    mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg K)]

theorem toll_cut_length (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hK : 2 ≤ ρ*K)
    (ht : 0 < t) (hKt : (K:ℝ) ≤ t) (hc : 0 < c) :
    let N := ⌊ρ*K⌋₊
    0 < N ∧ (N:ℝ) ≤ t ∧ (N:ℝ) ≤ ρ*K ∧
      c*(ρ/2)^2*((K:ℝ)/t)^2 ≤ c*(N:ℝ)^2/t^2 := by
  intro N
  have hn : (N:ℝ) ≤ ρ*K := Nat.floor_le (by positivity)
  have hn' : ρ*K < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have hr : ρ/2*K ≤ (N:ℝ) := by linarith only [hK,hn']
  refine ⟨Nat.cast_pos.mp (by linarith only [hK,hn'] : (0:ℝ) < N),
    hn.trans ((mul_le_of_le_one_left (Nat.cast_nonneg K) hρ').trans hKt),hn,?_⟩
  rw [div_pow (K:ℝ) t,← mul_div_assoc,mul_assoc c,← mul_pow]
  gcongr

end OracleCount.GridCone
