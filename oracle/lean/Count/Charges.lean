module

public import Count.LeafBound

/-! Choose the window costs before the histogram. The almost-sure
inequality holds for every partition, even if knots depend on the sample. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

theorem dyadic_charges :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) (T : ℝ), 2 ≤ T → (n:ℝ) = T^3 →
    ∃ (d J : ℕ) (K : ∀ j : ℕ, Fin (2^(d+j)) → (Fin n → ℝ) → ℝ),
      (2:ℝ)^d ≤ 2*T ∧
      (∀ j < J+1, ∀ i, Measurable (K j i)) ∧
      (∀ j < J+1, ∀ i X, 0 ≤ K j i X) ∧
      (∀ j < J+1, ∀ i, Integrable (fun X => K j i X ^ 4) (iidLaw linearLaw n)) ∧
      (∀ j < J+1, ∀ i, (∫ X, K j i X ^ 4 ∂iidLaw linearLaw n) ≤ M) ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ allowed B, PartitionOn allowed B →
        ∃ L : ∀ j : ℕ, Finset (Fin (2^(d+j))),
          (∀ j < J+1, ((L j).card:ℝ) ≤ 2*T + 4*((n:ℝ)*totalLoss X B)) ∧
          (occupied X B:ℝ) ≤ ∑ j ∈ Finset.range (J+1), ∑ i ∈ L j,
            T / √((2:ℝ)^j) * K j i X := by
  obtain ⟨M,hM,h⟩ := potential_charge
  refine ⟨M,hM,?_⟩
  intro n T hT hn
  have ht : 0 < T := by linarith
  have hn' : 0 < n := by exact_mod_cast (show (0:ℝ) < n by rw [hn]; positivity)
  obtain ⟨d,J,hd,hlast,hs⟩ := upper_scales hT hn
  have hwin (j : ℕ) (hj : j < J+1) (i : Fin (2^(d+j))) :=
    h n hn' (left (d+j) i) (width (d+j)) (left_nonneg _ _) (width_pos _)
      (by linarith only [right_le i.isLt,right_sub_left (d+j) i])
      (hs j (Nat.le_of_lt_succ hj)).1 (hs j (Nat.le_of_lt_succ hj)).2.1
  choose! K hm h0 hi h4 hgood using hwin
  refine ⟨d,J,K,hd,hm,h0,hi,h4,?_⟩
  have hall : ∀ᵐ X ∂iidLaw linearLaw n, ∀ j, ∀ _ : j < J+1, ∀ i : Fin (2^(d+j)),
      ∀ v s l, Starts (sampleTimes n X) v s l →
      ((n:ℝ)*width (d+j) ≤ 2 ∨
        HasEnergyOn v (left (d+j) i) (left (d+j) i + width (d+j)) 1) →
      ((inWindow s (left (d+j) i) (width (d+j))).card:ℝ) ≤
        √((n:ℝ)*width (d+j)) * K j i X :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => ae_all_iff.mpr (hgood j hj)
  filter_upwards [hall,linearLaw_pi_interior n] with X hX hx
  intro allowed B hB
  obtain ⟨v,s,l,hv,hcard,hstart⟩ := hB.starts hx ht hn
  obtain ⟨L,hL,hstop,hcover⟩ := energy_stopping hv d J
  refine ⟨L,fun j hj => (hL j (Nat.le_of_lt_succ hj)).trans (by linarith only [hd]),?_⟩
  rw [← hcard]
  refine (starts_cover hstart L hcover).trans (Finset.sum_le_sum fun j hj =>
    Finset.sum_le_sum fun i hi => ?_)
  have hj' := Finset.mem_range.mp hj
  have hj'' := Nat.le_of_lt_succ hj'
  refine le_trans (hX j hj' i v s l hstart ?_)
    (mul_le_mul_of_nonneg_right (hs j hj'').2.2 (h0 j hj' i X))
  rcases hstop j hj'' i hi with rfl|hu
  · exact Or.inl hlast
  · exact Or.inr hu

end OracleCount
