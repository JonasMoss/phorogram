module
public import GridCounts.StableTollBandNecessary
import Mathlib.Tactic

/-! # One good price on the finite list suffices

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The weighted costs plus the two omitted-length bounds control even
imposing the reference knots on both signed minimizers.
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
variable {F : ℕ → ℕ → ℝ} {U : ℕ → ℝ} {L n : ℕ}
variable {R u t h ε q ρ η μ c L : ℝ}

variable {p : Path × Path}

theorem tollBandSuccess.pins (hs : tollBandSuccess n u (2*h) (c/2) η (ε/2) p)
    (hu : 0 < u) (hh : 0 < h) (hε : 0 < ε) (hL : 1 ≤ (n:ℝ)*u)
    (ha : 2*h ∈ Icc d e) (hc : 0 < c) (hsmall : h ≤ c/8)
    (hr : ⌈c/2/(2*h)⌉₊ ≤ ⌈η*((1/u)^((1:ℝ)/5))⌉₊)
    (hband : let S := latticeSites 0 u
      let v := linePrice u (2*h)
      ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*n) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ ⦃w : ℝ⦄, (w = -v ∨ w = v) → ∀ K N : ℕ, 0 < K → K ≤ N →
          (K+1:ℝ)*(2*h) ≤ c → η*((1/u)^((1:ℝ)/5)) ≤ (N:ℝ) →
          tollGain S 0 x (fee (linePath p) id w) j -
            tollBand j N (tollData S (linePath p) x w) K N ≤ ε/2*h*u) :
    pinSuccess n u 1 d e ε p := by
  let K := ⌈c/2/(2*h)⌉₊
  let N := ⌈η*((1/u)^((1:ℝ)/5))⌉₊
  have hK : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hK' : (K+1:ℝ)*(2*h) ≤ c := by
    have h₁ : (K:ℝ) < c/2/(2*h)+1 := Nat.ceil_lt_add_one (by positivity)
    have h₂ := (lt_div_iff₀ (by positivity : 0 < 2*h)).mp
      (show (K:ℝ)-1 < c/2/(2*h) by linarith only [h₁])
    linarith only [h₂,hsmall]
  obtain ⟨x,j,hx,ox,hcost⟩ := hs
  have h₁ := hband hx ox (.inl rfl) K N hK hr hK' (Nat.le_ceil _)
  have h₂ := hband hx ox (.inr rfl) K N hK hr hK' (Nat.le_ceil _)
  refine ⟨x,j,hx,ox,2*h,ha,(hx.toll_pin_gain (sampleSites_finite 0 0 _ hu) _ _ _).trans ?_⟩
  unfold tollPairBand at hcost
  dsimp [K,N] at h₁ h₂
  linarith only [h₁,h₂,hcost,mul_le_mul_of_nonneg_left hL (show 0 ≤ ε*h*u by positivity)]

end OracleCount.GridCone
