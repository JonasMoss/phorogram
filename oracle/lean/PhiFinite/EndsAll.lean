module

public import PhiFinite.EndsCore
import Mathlib.Tactic

/-! # The ends of [0,1] for all small taxes

9.4 of `oracle/notes/phi-law-finite.md`. Here `core` is the conclusion of `ends_core`.

* `ends_small_of`: `ends_small`, with θ = θ₀.
* `ends_small_all_of`: θ₀ does not depend on e. It is chosen for one e₀ of size ε². A smaller e
  changes all mean costs by at most the price for e₀, and this is a small part of ε√δ per unit
  length. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- The conclusion of `ends_core`. -/
def EndsCore : Prop := ∀ e ε : ℝ, 0 < e → e ≤ 1 → 0 < ε →
    ∃ θ₀ δ₀ L : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1/2 ∧ 0 < δ₀ ∧ 1 ≤ L ∧ ∀ (θ δ : ℝ) (N m : ℕ), 0 < θ → θ ≤ θ₀ →
      0 < δ → δ ≤ δ₀ → 0 < N → Even N → L ≤ δ*(N*m : ℕ) →
        let F := fun T => meanCost δ e (odds N T) (N*m)
        winMean m θ F - F ∅ ≤ ε * √δ * (δ*(N*m : ℕ)) ∧
          F (Finset.range m) - winMean m (1 - θ) F ≤ ε * √δ * (δ*(N*m : ℕ))

theorem ends_small_of (core : EndsCore) : ∀ e ε : ℝ, 0 < e → e ≤ 1 → 0 < ε →
    ∃ θ₀ δ₀ L : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1/2 ∧ 0 < δ₀ ∧ 1 ≤ L ∧ ∀ (δ : ℝ) (N m : ℕ), 0 < δ → δ ≤ δ₀ →
      0 < N → Even N → L ≤ δ*(N*m : ℕ) →
        let F := fun T => meanCost δ e (odds N T) (N*m)
        winMean m θ₀ F - F ∅ ≤ ε * √δ * (δ*(N*m : ℕ)) ∧
          F (Finset.range m) - winMean m (1 - θ₀) F ≤ ε * √δ * (δ*(N*m : ℕ)) := by
  intro e ε he he1 hε
  obtain ⟨θ₀, δ₀, L, h1, h2, h3, h4, H⟩ := core e ε he he1 hε
  exact ⟨θ₀, δ₀, L, h1, h2, h3, h4, fun δ N m => H θ₀ δ N m h1 le_rfl⟩

/-- The price of e₀ against a smaller e, in the mean. -/
theorem mean_price_le {δ e e₀ ε : ℝ} {M : ℕ} {S : Set ℕ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1/8) (hδε : √δ ≤ ε/4) (he : 0 < e) (hee : e ≤ e₀) (he1 : e₀ ≤ 1)
    (heε : √e₀ ≤ ε/24) (hS : ∀ k ∈ S, Odd k) (hM : Even M) (hl : 1 ≤ δ*M) :
    meanCost δ e S M ≤ meanCost δ e₀ S M ∧
      meanCost δ e₀ S M ≤ meanCost δ e S M + ε/2 * √δ * (δ*M) := by
  have he0 : 0 < e₀ := he.trans_le hee
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | h
    · norm_num at hl
    · exact h
  have hM1 : (0:ℝ) < M := Nat.cast_pos.2 hM0
  have i1 := (cost_integrable hδ hδ1 he (hee.trans he1) hS hM hl).1
  have i2 := (cost_integrable hδ hδ1 he0 he1 hS hM hl).1
  refine ⟨integral_mono i1 i2 fun g => cost_mono_e hδ he hee he1 hS hM hM0 g, ?_⟩
  have h1 : 6 * √(e₀*δ) * (δ*M) ≤ ε/4 * √δ * (δ*M) := by
    rw [Real.sqrt_mul he0.le]
    calc _ = 6*√e₀*√δ*(δ*M) := by ring
      _ ≤ 6*(ε/24)*√δ*(δ*M) := by gcongr
      _ = _ := by ring
  have h2 : e₀/M ≤ ε/4 * √δ * (δ*M) := by
    have h3 : 1/(M:ℝ) ≤ δ := by rw [div_le_iff₀ hM1]; exact hl
    calc e₀/M ≤ 1/M := by gcongr
      _ ≤ √δ*√δ := by rwa [Real.mul_self_sqrt hδ.le]
      _ ≤ ε/4*√δ*1 := by rw [mul_one]; gcongr
      _ ≤ _ := by gcongr
  have h3 : ∫ g, (cost δ e S M g + ε/2 * √δ * (δ*M)) ∂gaussLaw =
      meanCost δ e S M + ε/2 * √δ * (δ*M) := by
    rw [integral_add i1 (integrable_const _)]; simp [meanCost]
  rw [← h3]
  refine integral_mono i2 (i1.add (integrable_const _)) fun g => ?_
  have h4 := cost_price hδ he hee he1 hS hM hM0 g
  change cost δ e₀ S M g ≤ cost δ e S M g + ε/2 * √δ * (δ*M)
  linarith

theorem ends_small_all_of (core : EndsCore) :
    ∀ ε : ℝ, 0 < ε → ∃ θ₀ e₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1/2 ∧ θ₀ ≤ ε ∧
    0 < e₀ ∧ e₀ ≤ 1 ∧ ∃ δ₀ L : ℝ, 0 < δ₀ ∧ 1 ≤ L ∧ ∀ (e δ : ℝ) (N m : ℕ), 0 < e → e ≤ e₀ →
      0 < δ → δ ≤ δ₀ → 0 < N → Even N → L ≤ δ*(N*m : ℕ) →
        let F := fun T => meanCost δ e (odds N T) (N*m)
        winMean m θ₀ F - F ∅ ≤ ε * √δ * (δ*(N*m : ℕ)) ∧
          F (Finset.range m) - winMean m (1 - θ₀) F ≤ ε * √δ * (δ*(N*m : ℕ)) := by
  intro ε hε
  have he0 : 0 < min 1 ((ε/24)^2) := by positivity
  obtain ⟨θ₁, δ₁, L, h1, h2, h3, h4, H⟩ := core (min 1 ((ε/24)^2)) (ε/2) he0 (min_le_left _ _)
    (by positivity)
  refine ⟨min θ₁ ε, min 1 ((ε/24)^2), by positivity, (min_le_left _ _).trans h2, min_le_right _ _,
    he0, min_le_left _ _, min δ₁ (min (1/8) ((ε/4)^2)), L, by positivity, h4,
    fun e δ N m he hee hδ hδ0 hN hNe hl => ?_⟩
  have d1 : δ ≤ 1/8 := hδ0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d2 : √δ ≤ ε/4 := (Real.sqrt_le_left (by positivity)).2
    (hδ0.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hθ : 0 < min θ₁ ε := by positivity
  have hθ1 : min θ₁ ε ≤ 1/2 := (min_le_left _ _).trans h2
  obtain ⟨a1, a2⟩ := H (min θ₁ ε) δ N m hθ (min_le_left _ _) hδ (hδ0.trans (min_le_left _ _)) hN hNe
    hl
  have P (T : Finset ℕ) := mean_price_le (S := odds N T) hε hδ d1 d2 he hee (min_le_left _ _)
    ((Real.sqrt_le_left (by positivity)).2 (min_le_right _ _)) (fun k hk => hk.1)
    (hNe.mul_right m) (h4.trans hl)
  have b1 := winMean_mono (m := m) hθ.le (by linarith) fun T _ => (P T).1
  have b2 := winMean_mono (m := m) (θ := 1 - min θ₁ ε) (by linarith) (by linarith)
    fun T _ => (P T).2
  rw [winMean_add, winMean_const] at b2
  have c1 := (P ∅).2
  have c2 := (P (Finset.range m)).1
  intro F
  constructor
  · change winMean m _ (fun T => meanCost δ e (odds N T) (N*m)) - meanCost δ e (odds N ∅) (N*m) ≤ _
    linarith
  · change meanCost δ e (odds N (Finset.range m)) (N*m) -
      winMean m _ (fun T => meanCost δ e (odds N T) (N*m)) ≤ _
    linarith

end OracleCount.PhiFinite
