module
public import GridCounts.StableTollWeightedProb
import Mathlib.Tactic

/-! # Controlling every cut over a bounded ratio of lengths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The sum of the weights for normalized costs stays bounded independently
of the mesh and of the number of lengths in the band.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v h u M B ε q R η : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j m a b i k K N n : ℕ} {I : Finset ℕ} {g : ℕ → ℝ}

/-- The weights multiplying costs already divided by squared length. -/
def tollWeight (i : ℕ) : ℝ := 2*(i+1:ℝ)/(i*(i+2:ℝ))

theorem tollWeight.nonneg (i : ℕ) : 0 ≤ tollWeight i := by unfold tollWeight; positivity

theorem tollWeight.sum {C : ℝ} (hK : 0 < K) (hC : 0 < C) (hn : (N:ℝ) ≤ C*K) :
    ∑ i ∈ Finset.Ico K N, tollWeight i ≤ 2*C := by
  have hk : (0:ℝ) < K := by positivity
  calc
    _ ≤ ∑ _i ∈ Finset.Ico K N, 2/(K:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have hl : (K:ℝ) ≤ i := Nat.cast_le.mpr (mem_Ico.mp hi).1
      have hi' := hk.trans_le hl
      unfold tollWeight
      rw [div_le_div_iff₀ (by positivity) hk]
      nlinarith only [hi',mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (i+1:ℝ))]
    _ ≤ N * (2/(K:ℝ)) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2/(K:ℝ))).trans_eq
      (by field_simp)

theorem tollCoreBand.weighted {F : ℕ → ℕ → ℝ} (hK : 0 < K) :
    tollCoreBand j F K N = tollWeighted j F (Finset.Ico K N) tollWeight := by
  refine sum_congr rfl fun i hi => ?_
  have hi' : 0 < i := hK.trans_le (mem_Ico.mp hi).1
  unfold tollWeight
  field_simp

/-- The whole weighted band can be made small, provided the ratio N/K
has an assigned upper bound. One price works for every sub-band. -/
theorem stable_toll_ratio {C : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) (hC : 0 < C) :
    ∃ η > (0:ℝ), ∃ K₀ : ℕ, ∃ n : ℕ, 0 < n ∧ ∃ a₀ > (0:ℝ),
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      ∀ K N : ℕ, K₀ ≤ K → (N:ℝ) ≤ C*K → (N:ℝ)/t ≤ η →
      ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ f < n,
      let h := a/2^f
      let S := latticeSites 0 u
      let v := linePrice u (2*h)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ ⦃w : ℝ⦄, (w = -v ∨ w = v) → ∀ l r : ℕ, K ≤ l → r ≤ N →
          tollCoreBand j (tollData S (linePath p) x w) l r ≤ ε*h*u := by
  obtain ⟨η,hη,K₀,n,hn,a₀,ha₀,hh⟩ := stable_toll_weighted hR
    (show 0 < ε/(2*C) by positivity) hq
  refine ⟨η,hη,K₀+1,n,hn,a₀,ha₀,?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with u hh hu k hk hl hr t K N hK hN hs a ha ha'
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hk' : 0 < K := by omega
  obtain ⟨f,hf,E,hE,he⟩ := hh k hk hl hr (Finset.Ico K N) tollWeight (2*C)
    (by positivity) (tollWeight.sum hk' hC hN) (fun i _ => tollWeight.nonneg i)
    (by
      intro i hi
      obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
      refine ⟨by omega,le_trans ?_ hs⟩
      apply div_le_div_of_nonneg_right _ ht.le
      exact_mod_cast hi₂) a ha ha'
  refine ⟨f,hf,?_⟩
  intro h S v
  refine ⟨E,hE,?_⟩
  intro p hp x j hx ox w hw l r h₁ h₂
  have hb := he p hp hx ox hw
  rw [div_mul_cancel₀ _ (by positivity : 2*C ≠ 0)] at hb
  refine le_trans (tollCoreBand.mono (fun _ _ _ h₃ h₄ h₅ =>
    hx.toll_data_split (sampleSites_finite 0 0 _ hu) h₃ h₄ h₅ (linePath p) w) h₁ h₂) ?_
  rw [tollCoreBand.weighted hk']
  exact hb

end OracleCount.GridCone
