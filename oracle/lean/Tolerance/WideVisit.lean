module

public import GridH1.VisitSmall
public import Tolerance.WideGood
import Mathlib.Tactic

/-! # Visited cells of a small fixed set, with the exponent 17/100

`visited_in` of `GridH1/VisitSmall.lean` with `wide_good`. The exponent is above 1/6. This is needed
if only ∫ f'^2 is known to be finite. -/

open MeasureTheory Set Real OracleCount.Dyadic OracleCount.GridH1
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance

theorem wide_levels {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1) (N : ℕ) :
    ∑ i ∈ Finset.range (N+1-skip (μ^2)), √((2:ℝ)^i) ≤ 6*(√((2:ℝ)^N)*μ^(17/100:ℝ)) := by
  refine (upper_levels (by positivity) (pow_le_one₀ h0.le h1) N).trans ?_
  have h2 : (μ^2)^(1/8:ℝ) ≤ μ^(17/100:ℝ) := by
    rw [← rpow_natCast, ← rpow_mul h0.le]
    exact rpow_le_rpow_of_exponent_ge h0 h1 (by norm_num)
  gcongr

theorem wide_skip {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1) :
    ((skip (μ^2):ℝ)+1)*μ^(11/50:ℝ) ≤ 42*μ^(17/100:ℝ) := by
  have h2 := skip_le (μ := μ^2) (by positivity) (pow_le_one₀ h0.le h1)
  have e1 : (μ^2)^(3/20:ℝ) = μ^(11/50:ℝ)*μ^(2/25:ℝ) := by
    rw [← rpow_natCast, ← rpow_mul h0.le, ← rpow_add h0]; norm_num
  have e2 : (μ^2)^(1/8:ℝ) = μ^(17/100:ℝ)*μ^(2/25:ℝ) := by
    rw [← rpow_natCast, ← rpow_mul h0.le, ← rpow_add h0]; norm_num
  rw [e1, e2, ← mul_assoc, ← mul_assoc] at h2
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- **Visited cells of a small set S₀**, for all curves of bounded energy at once: at most
A √(T 2^N) μ^(17/100) in mean, up to a logarithm. The same variable bounds the number of ancestors,
up to a factor of the order log(1/μ). -/
theorem wide_visit {A₀ : ℝ} (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ) (d J : ℕ),
    1 ≤ T → T ≤ 2^d → Scales n T d J → ∀ {f g : ℝ → ℝ} {lam : ℝ}, PosDens f g lam →
    ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) → Integrable D (iidLaw (densLaw f) n) →
    ∫ X, D X ∂iidLaw (densLaw f) n ≤ A₀*T →
    ∀ N ≤ d+J, ∀ (S₀ : Finset ℕ) (μ : ℝ), 0 < μ → μ ≤ 1 → (S₀.card:ℝ) ≤ μ*2^N →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ A*(√T*√((2:ℝ)^N)*μ^(17/100:ℝ) + (1+log n)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ v : ℝ → ℝ, HasEnergyOn v 0 1 (2*D X) → ∀ P : Finset ℝ,
        Knots f X v P → ((P.image (cellOf N) ∩ S₀).card:ℝ) ≤ V X ∧
        (d ≤ N → (nodes N (P.image (cellOf N) ∩ S₀):ℝ) ≤ (skip (μ^2)+1)*V X) := by
  obtain ⟨A, hA, hall⟩ := curve_cells_all hA₀
  obtain ⟨A', hA', hgood⟩ := wide_good hA₀
  obtain ⟨R, hR, hvis⟩ := visited_scales
  refine ⟨2+84*A'+R+6*A, by positivity, ?_⟩
  intro n T d J hT hTd hs f g lam hf D hD hD0 hDi hDm N hN S₀ μ hμ hμ1 hS₀
  have := hf.prob
  have hT' : 0 < T := by linarith
  rcases lt_or_ge N d with hNd | hNd
  · refine ⟨fun _ => S₀.card, integrable_const _, fun _ => Nat.cast_nonneg _, ?_, ?_⟩
    · rw [integral_const, probReal_univ, one_smul]
      have h1 := few_above hT' hs.root hNd hμ hμ1 (show (17/100:ℝ) ≤ 1 by norm_num) hS₀
      have hlog : 0 ≤ log n := log_natCast_nonneg n
      have h2 : 0 ≤ (84*A'+R+6*A)*(√T*√((2:ℝ)^N)*μ^(17/100:ℝ)) := by positivity
      have h3 : 0 ≤ (2+84*A'+R+6*A)*(1+log n) := by positivity
      linarith
    · refine ae_of_all _ fun X v _ P _ => ⟨?_, fun h => absurd h (not_le.mpr hNd)⟩
      exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNd
  have hmJ : m ≤ J := by omega
  obtain ⟨H, hH, hHa⟩ := hall n T d J hT hTd hs hf D hD hD0 hDi hDm
  obtain ⟨U, hU, hU0, hUm, hUa⟩ := hgood n T d J hT hs hf.toDens D hD0 hDi hDm m hmJ S₀ μ (skip (μ^2)+1)
    hμ hS₀ (by linarith [Nat.cast_nonneg (α := ℝ) (skip (μ^2))])
  obtain ⟨V, h1, h2, h3, h4⟩ := hvis hT' hTd hs hmJ hA hA' hμ (wide_skip hμ hμ1) (wide_levels hμ hμ1 _)
    hf.toDens (fun X v _ W => HasEnergyOn v 0 1 (2*D X) ∧ W ⊆ S₀) U H hU hU0 hUm hH
    (by filter_upwards [hUa] with X hX v P W hQ S hS using hX v hQ.1 S (hS.trans hQ.2))
    (by filter_upwards [hHa] with X hX v P W hQ hP using hX v hQ.1 P hP)
  refine ⟨V, h1, h2, h3, ?_⟩
  filter_upwards [h4] with X hX v hv P hP
  have h5 := hX v P _ ⟨hv, Finset.inter_subset_right⟩ hP Finset.inter_subset_left
  exact ⟨h5.1, fun _ => h5.2⟩

end OracleCount.Tolerance
