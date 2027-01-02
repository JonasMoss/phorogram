module

public import PseudoRegular.RunCell
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ}

def BlockGood (θ : ℝ) (f g : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (N T k J : ℕ) (ε η ω R : ℝ) : Prop :=
  ∀ (_ : ∀ i, 0 ≤ X i) (B : Bins), FreePartition B →
    blockU θ f X N (T*k) J ≤
      (1+3*ε) * (n * ∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, (histogram X B x - f x)^2) +
      ω + R + 2*η*n/((N:ℝ)^2*T) * (∫ x in (J:ℝ)/N..((J:ℝ)+1)/N, g x ^ 2) +
      9*n/((N:ℝ)*T)^2 * ((∫ x in (J:ℝ)/N..(J:ℝ)/N+3/((N:ℝ)*T), g x ^ 2) +
        ∫ x in ((J:ℝ)+1)/N-3/((N:ℝ)*T)..((J:ℝ)+1)/N, g x ^ 2) +
      θ*(((runStarts B).filter fun e => (J:ℝ)/N ≤ e.1 ∧ e.1 < ((J:ℝ)+1)/N).card + 6)

def RunErrors (θ : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ (T : ℕ) (ε η ς : ℝ), 5 ≤ T → 0 < ε → ε ≤ 1/3 → 0 < η → η ≤ 1 → 0 < ς →
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, ∀ J < blocks T n, ∃ ω R : (Fin n → ℝ) → ℝ,
      (∀ X, 0 ≤ ω X) ∧ (∀ X, 0 ≤ R X) ∧
      Integrable ω (iidLaw (densLaw f) n) ∧ Integrable R (iidLaw (densLaw f) n) ∧
      (∀ᵐ X ∂iidLaw (densLaw f) n, BlockGood θ f g X (blocks T n) T k J ε η (ω X) (R X)) ∧
      (∫ X, ω X ∂iidLaw (densLaw f) n) ≤ T*ς ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤
        16*√M * (3*(2 + ∫ x in (0:ℝ)..1, g x ^ 2)*√T + 2*((blocks T n:ℝ)*T/n))

theorem compare_sumU {θ : ℝ} (hθ : 0 ≤ θ) (hD : Dens f g) {ς δ : ℝ}
    (hδ : ∀ (N : ℕ) (a : ℕ → ℝ) (w : ℝ), 0 ≤ w →
      N*w ≤ δ → (∀ J < N, 0 ≤ a J ∧ a J + w ≤ 1) → (∀ i j, i < j → j < N → a i + w ≤ a j) →
      ∑ J ∈ Finset.range N, ∫ x in a J..a J + w, g x ^ 2 ≤ ς)
    {n : ℕ} (_hn : 0 < n) {X : Fin n → ℝ} (hX : ∀ i, 0 ≤ X i) {N T k : ℕ} (hN : 0 < N)
    (hT : 5 ≤ T) (hTδ : 3/T ≤ δ) (_hk : 0 < k) {ω R : ℕ → ℝ}
    {ε η : ℝ} (hb : ∀ J < N, BlockGood θ f g X N T k J ε η (ω J) (R J)) {B : Bins} (hB : FreePartition B) :
    ∑ J ∈ Finset.range N, blockU θ f X N (T*k) J ≤
      (1+3*ε) * (n * histLoss f X B) + (∑ J ∈ Finset.range N, ω J) +
      (∑ J ∈ Finset.range N, R J) + 2*η*n/((N:ℝ)^2*T) * (∫ x in (0:ℝ)..1, g x ^ 2) +
      9*n/((N:ℝ)*T)^2 * (2*ς) + θ*(runs B + 6*N) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hT' : (5:ℝ) ≤ T := by exact_mod_cast hT
  have hw : 3/((N:ℝ)*T) ≤ 1/N := by
    rw [div_le_div_iff₀ (by positivity) hN']; nlinarith
  have hNw : (N:ℝ)*(3/((N:ℝ)*T)) ≤ δ := by
    refine le_of_eq_of_le ?_ hTδ; field_simp
  have hcell (J : ℕ) (hJ : J < N) : ((J:ℝ)+1)/N ≤ 1 := by
    rw [div_le_one hN']; exact_mod_cast hJ
  have hstep (i j : ℕ) (hij : i < j) : ((i:ℝ)+1)/N ≤ (j:ℝ)/N := by
    gcongr; exact_mod_cast hij
  have h1 := hδ N (fun J => (J:ℝ)/N) (3/((N:ℝ)*T)) (by positivity) hNw
    (fun J hJ => ⟨by positivity, by
      have := hcell J hJ; rw [add_div] at this; linarith⟩)
    fun i j hij _ => by have := hstep i j hij; rw [add_div] at this; linarith
  have h2 := hδ N (fun J => ((J:ℝ)+1)/N - 3/((N:ℝ)*T)) (3/((N:ℝ)*T)) (by positivity) hNw
    (fun J hJ => ⟨by have : 0 ≤ (J:ℝ)/N := by positivity
                     rw [add_div]; linarith, by linarith [hcell J hJ]⟩)
    fun i j hij _ => by have := hstep i j hij; rw [add_div (j:ℝ)]; linarith
  simp only [sub_add_cancel] at h2
  have h3 := Finset.sum_le_sum fun J (hJ : J ∈ Finset.range N) =>
    hb J (Finset.mem_range.mp hJ) hX B hB
  have h4 := sum_blocks hN (hist_err_int hD.cont X hB le_rfl zero_le_one le_rfl)
  have h5 := sum_blocks hN (hD.sq 0 1)
  have hstarts : (∑ J ∈ Finset.range N, (((runStarts B).filter fun e => (J:ℝ)/N ≤ e.1 ∧
      e.1 < ((J:ℝ)+1)/N).card : ℝ)) ≤ (runStarts B).card := by
    have h := Threshold.sum_starts (z := fun J : ℕ => (J:ℝ)/N)
      (fun i j hij => by dsimp only; gcongr) N (runStarts B)
    push_cast at h
    exact_mod_cast h
  have hθs := mul_le_mul_of_nonneg_left hstarts hθ
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h4, h5, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h3
  refine h3.trans ?_
  have h6 : 0 ≤ 9*(n:ℝ)/((N:ℝ)*T)^2 := by positivity
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) h6
  change _ ≤ (1+3*ε) * (n * ∫ x in (0:ℝ)..1, (histogram X B x - f x)^2) + _ + _ + _ + _ + _
  unfold runs
  linarith

end OracleCount.PseudoRegular
