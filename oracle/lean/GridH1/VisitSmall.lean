module

public import GridH1.VisitFrom

/-! # The bound for the visited cells of a small fixed set

The main estimate, `visited_in`. See the text at the top of `VisitCells`. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

/-- The levels above the last `skip μ` ones. -/
theorem upper_levels {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1) (N : ℕ) :
    ∑ i ∈ Finset.range (N+1-skip μ), √((2:ℝ)^i) ≤ 6*(√((2:ℝ)^N)*μ^(1/8:ℝ)) := by
  rcases le_total (skip μ) (N+1) with h | h
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [show N+1-skip μ = k by omega]
    refine (geometric_sqrt k).trans ?_
    have h2 : (2:ℝ)^k ≤ 2*(2^N*μ^(1/4:ℝ)) := by
      have h3 := skip_small h0 h1
      have h4 : (2:ℝ)^(N+1) = 2^(skip μ)*2^k := by rw [hk, pow_add]
      calc (2:ℝ)^k = 2^(N+1)*(1/2)^(skip μ) := by
            rw [h4, mul_right_comm, ← mul_pow]; norm_num
        _ ≤ 2^(N+1)*μ^(1/4:ℝ) := by gcongr
        _ = _ := by rw [pow_succ]; ring
    have h5 : √((2:ℝ)^k) ≤ 2*(√((2:ℝ)^N)*μ^(1/8:ℝ)) := by
      rw [sqrt_le_left (by positivity), mul_pow, mul_pow, sq_sqrt (by positivity),
        ← rpow_natCast (μ^(1/8:ℝ)), ← rpow_mul h0.le]
      have h6 : 0 ≤ 2^N*μ^(1/4:ℝ) := by positivity
      rw [show (1/8:ℝ)*(2:ℕ) = 1/4 by norm_num]
      linarith
    linarith
  · rw [show N+1-skip μ = 0 by omega, Finset.range_zero, Finset.sum_empty]
    positivity

theorem visited_in {A₀ : ℝ} (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ) (d J : ℕ),
    1 ≤ T → T ≤ 2^d → Scales n T d J → ∀ {f g : ℝ → ℝ} {lam : ℝ}, PosDens f g lam →
    ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T →
    ∀ N ≤ d+J, ∀ (S₀ : Finset ℕ) (μ : ℝ), 0 < μ → μ ≤ 1 → (S₀.card:ℝ) ≤ μ*2^N →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ A*(√T*√((2:ℝ)^N)*μ^(1/8:ℝ) + (1+log n)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ P : Finset ℝ,
        Knots f X v P → ((P.image (cellOf N) ∩ S₀).card:ℝ) ≤ V X := by
  obtain ⟨A, hA, hall⟩ := curve_cells_all hA₀
  obtain ⟨A', hA', hgood⟩ := good_cells_in (β := 3/20) hA₀ (by norm_num) (by norm_num)
  obtain ⟨R, hR, hvis⟩ := visited_scales
  refine ⟨2+84*A'+R+6*A, by positivity, ?_⟩
  intro n T d J hT hTd hs f g lam hf D hD hD0 hDi hDm N hN S₀ μ hμ hμ1 hS₀
  have := hf.prob
  have hT' : 0 < T := by linarith
  rcases lt_or_ge N d with hNd | hNd
  · refine ⟨fun _ => S₀.card, integrable_const _, fun _ => Nat.cast_nonneg _, ?_, ?_⟩
    · rw [integral_const, probReal_univ, one_smul]
      have h1 := few_above hT' hs.root hNd hμ hμ1 (show (1/8:ℝ) ≤ 1 by norm_num) hS₀
      have hlog : 0 ≤ log n := log_natCast_nonneg n
      have h2 : 0 ≤ (84*A'+R+6*A)*(√T*√((2:ℝ)^N)*μ^(1/8:ℝ)) := by positivity
      have h3 : 0 ≤ (2+84*A'+R+6*A)*(1+log n) := by positivity
      linarith
    · refine ae_of_all _ fun X v _ P _ => ?_
      exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNd
  have hmJ : m ≤ J := by omega
  obtain ⟨H, hH, hHa⟩ := hall n T d J hT hTd hs hf D hD hD0 hDi hDm
  obtain ⟨U, hU, hU0, hUm, hUa⟩ := hgood n T d J hT hs hf.toDens D hD0 hDi hDm m hmJ S₀ μ (skip μ+1)
    hμ hS₀ (by linarith [Nat.cast_nonneg (α := ℝ) (skip μ)])
  obtain ⟨V, h1, h2, h3, h4⟩ := hvis hT' hTd hs hmJ hA hA' hμ (skip_le hμ hμ1) (upper_levels hμ hμ1 _)
    hf.toDens (fun X v _ W => HasEnergyOn v 0 1 (2*D X) ∧ W ⊆ S₀) U H hU hU0 hUm hH
    (by filter_upwards [hUa] with X hX v P W hQ S hS using hX v hQ.1 S (hS.trans hQ.2))
    (by filter_upwards [hHa] with X hX v P W hQ hP using hX v hQ.1 P hP)
  refine ⟨V, h1, h2, h3, ?_⟩
  filter_upwards [h4] with X hX v hv P hP
  have h5 := hX v P _ ⟨hv, Finset.inter_subset_right⟩ hP Finset.inter_subset_left
  exact h5.1

end OracleCount.GridH1
