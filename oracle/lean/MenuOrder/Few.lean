import MenuOrder.Step

/-! # Grids with at most a multiple of n cells -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral GridH1

variable {f f' : ℝ → ℝ} {σ : ℝ} {n m G : ℕ} {T : ℝ}

theorem nu_double (n N : ℕ) : nu n (2*N) ≤ 3/4 * nu n N := by
  have h : 0 ≤ nu n N := Real.sqrt_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, nu_sq]
  have h0 : (0:ℝ) ≤ n/N := by positivity
  push_cast
  rw [mul_comm (2:ℝ), ← div_div]
  linarith

theorem fine_many (hD : Dens f f') (h1 : ∀ x, 1 < x → f' x = 0) (hT : 1 ≤ T) (hn : (n:ℝ) = T^3)
    (j : ℕ) : ∀ G : ℕ, 2^15 * T ≤ G → ((2^j * G:ℕ):ℝ) ≤ wid σ * n →
    n * ∫ X, gridLoss f X G ∂iidLaw (densLaw f) n -
      n * ∫ X, gridLoss f X (2^j*G) ∂iidLaw (densLaw f) n ≤ 3 * cst f' σ * nu n G := by
  have hc : 0 ≤ cst f' σ := by
    have := top_ge f'; have := wid_ge σ; have := cmo_pos f' σ 2; have := cmo_pos f' σ 3; have := cbd_pos f' σ
    have := clv_pos f' σ (show 0 ≤ 400 * (wid σ * top f') by positivity)
    unfold cst; positivity
  induction j with
  | zero =>
    intro G _ _
    have h : 0 ≤ nu n G := Real.sqrt_nonneg _
    rw [pow_zero, one_mul, sub_self]; positivity
  | succ j ih =>
    intro G hG hj
    have hG0 : 0 < G := by exact_mod_cast (show (0:ℝ) < G by linarith)
    rw [pow_succ, mul_assoc] at hj ⊢
    have h2 : ((2*G:ℕ):ℝ) ≤ wid σ * n :=
      (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by positivity))).trans hj
    have h3 := fine_step hD h1 hG0 h2 hT hn (by linarith)
    have h4 := ih (2*G) (by push_cast; linarith) hj
    have h5 := mul_le_mul_of_nonneg_left (nu_double n G) hc
    linarith

/-- **The grid with at most n cells against finer grids with at most `wid σ * n` cells.** -/
theorem few_cells (hD : Dens f f') (h1 : ∀ x, 1 < x → f' x = 0) (hT : 1 ≤ T) (hn : (n:ℝ) = T^3)
    (hG : T ≤ G) (j : ℕ) (hj : ((2^j * G:ℕ):ℝ) ≤ wid σ * n) :
    n * ∫ X, gridLoss f X G ∂iidLaw (densLaw f) n -
      n * ∫ X, gridLoss f X (2^j*G) ∂iidLaw (densLaw f) n ≤
      (3 * cst f' σ + 1024 * top f') * nu n G := by
  have hc : 0 ≤ cst f' σ := by
    have := top_ge f'; have := wid_ge σ; have := cmo_pos f' σ 2; have := cmo_pos f' σ 3; have := cbd_pos f' σ
    have := clv_pos f' σ (show 0 ≤ 400 * (wid σ * top f') by positivity)
    unfold cst; positivity
  have ht := top_ge f'
  have hν : 0 ≤ nu n G := Real.sqrt_nonneg _
  rcases le_total (2^15*T) (G:ℝ) with h | h
  · have := fine_many hD h1 hT hn j G h hj
    have : 0 ≤ 1024 * top f' * nu n G := by positivity
    linarith
  · have h2 := cheap hD hT hn hG
    have h3 : 0 ≤ n * ∫ X, gridLoss f X (2^j*G) ∂iidLaw (densLaw f) n :=
      mul_nonneg n.cast_nonneg (integral_nonneg fun X => gridLoss_nonneg _ _ _)
    have hG0 : (0:ℝ) < G := by linarith
    have h4 : T ≤ 2^8 * nu n G := by
      have : T/2^8 ≤ nu n G := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [hn, le_div_iff₀ hG0]
        calc (T/2^8)^2 * G ≤ (T/2^8)^2 * (2^15*T) := mul_le_mul_of_nonneg_left h (by positivity)
          _ ≤ T^3 := by have : 0 < T^3 := by positivity
                        nlinarith
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * top f' by linarith)
    have : 0 ≤ 3 * cst f' σ * nu n G := by positivity
    linarith

end OracleCount.MenuOrder
