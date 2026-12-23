module

public import SampleMenu.Sums

/-! # The total error of the good blocks

`phase_total`: for all placements that are close to r on a good block, the best cost of the window
is close to one number, with errors whose means have a sum of at most ε₁ n^(1/3). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral
variable {f g r : ℝ → ℝ} {c l : ℝ} {G : ℕ → ℕ}

theorem sqrt_le_lin {τ y : ℝ} (hτ : 0 < τ) (hy : 0 ≤ y) : √y ≤ τ*y + 1/τ := by
  have h1 := Real.sq_sqrt hy
  have h2 : 0 ≤ (τ*√y - 1)^2/τ := by positivity
  have e : (τ*√y - 1)^2/τ = τ*√y^2 - 2*√y + 1/τ := by field_simp; ring
  have := Real.sqrt_nonneg y
  rw [e, h1] at h2; linarith

theorem sqrt_add_le' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x+y) ≤ √x + √y := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  have : 0 ≤ √x * √y := by positivity
  nlinarith

/-- The bound for one block, with free constants τ and κ. -/
theorem phaseBound_le {M ε V κ b τ σ u d : ℝ} {n K m : ℕ} (hM : 1 ≤ M) (hK : 0 < K) (hτ : 0 < τ)
    (hε : 0 < ε) (hκ : 0 < κ) (hnd : 0 < n*d) (hσ : √(M/√(n*d)) ≤ σ) (h1 : 1/(n*d) ≤ 1/K)
    (hP : ∀ j ≤ K, 0 ≤ phaseMean f n u d K m j) :
    phaseBound f g M n u d K m ε V κ b ≤
      64*supBd g*τ * ∑ j ∈ Finset.range (K+1), phaseMean f n u d K m j +
      2 * ∑ j ∈ Finset.range (K+1), |phaseMean f n u d K m j - V| + (K+1)*((2+4*M)/τ) +
      ((K+1)*(2*σ + 4*M*τ) + 3*κ/2 + 24*M/(ε^2*κ*K)) * (m+1) + b := by
  have hS := supBd_pos g
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hm : (0:ℝ) ≤ m := m.cast_nonneg
  have hM0 : 0 ≤ M := by linarith
  have a1 : ∀ j ∈ Finset.range (K+1), 2 * (√(32 * supBd g * phaseMean f n u d K m j +
      (m+1)^2 * (M / √(n*d))) + |phaseMean f n u d K m j - V|) + 4 * (M * √m) ≤
      64*supBd g*τ * phaseMean f n u d K m j + 2 * |phaseMean f n u d K m j - V| +
        ((2+4*M)/τ + (2*σ + 4*M*τ) * (m+1)) := fun j hj => by
    have h2 := hP j (Finset.mem_range_succ_iff.1 hj)
    have h3 := sqrt_le_lin hτ (show 0 ≤ 32 * supBd g * phaseMean f n u d K m j by positivity)
    have h4 := sqrt_le_lin hτ hm
    have h5 : √((m+1)^2 * (M / √(n*d))) ≤ (m+1) * σ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      exact mul_le_mul_of_nonneg_left hσ (by positivity)
    have h6 := sqrt_add_le' (show 0 ≤ 32 * supBd g * phaseMean f n u d K m j by
      positivity) (show 0 ≤ ((m:ℝ)+1)^2 * (M / √(n*d)) by positivity)
    have h7 : M * √m ≤ M * (τ*(m+1) + 1/τ) := by
      refine mul_le_mul_of_nonneg_left (h4.trans ?_) hM0
      linarith [mul_nonneg hτ.le hm]
    have e : (2+4*M)/τ = 2*(1/τ) + 4*M*(1/τ) := by ring
    rw [e]
    linarith
  have a2 : (K+1) * (M/(ε^2*κ) * (m+1) * (1/K + 1/(n*d))^2) ≤ 8*M/(ε^2*κ*K) * (m+1) := by
    have h2 : (1/(K:ℝ) + 1/(n*d))^2 ≤ (2/K)^2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have : (2:ℝ)/K = 1/K + 1/K := by ring
      linarith
    calc _ ≤ (2*(K:ℝ)) * (M/(ε^2*κ) * (m+1) * (2/K)^2) := by gcongr; linarith
      _ = _ := by field_simp; ring
  have a3 := (Finset.sum_le_sum a1).trans_eq (Finset.sum_add_distrib)
  rw [Finset.sum_add_distrib (f := fun j => 64*supBd g*τ * phaseMean f n u d K m j),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at a3
  push_cast at a3
  have e : 24*M/(ε^2*κ*K) = 3*(8*M/(ε^2*κ*K)) := by ring
  unfold phaseBound
  rw [e]
  linarith

/-- The window of the block J. -/
def cells (r : ℝ → ℝ) (c : ℝ) (G : ℕ → ℕ) (T n J : ℕ) : ℕ :=
  blockM r (1/(c*G n)) (blocks T n) (G n) J

/-- The mean cost of the phase j in the block J. -/
def blockMean (f r : ℝ → ℝ) (c : ℝ) (G : ℕ → ℕ) (T K n j J : ℕ) : ℝ :=
  phaseMean f n ((J:ℝ)/blocks T n) (blockD r (blocks T n) (G n) J) K (cells r c G T n J) j

/-- The good blocks for the sample size n. -/
def goodN (f r : ℝ → ℝ) (R ϑ : ℝ) (G : ℕ → ℕ) (T K n : ℕ) : Finset ℕ :=
  goodSet f r R (ϑ/cb n) (1/(4*K)) (blocks T n) (G n)

/-- **One block, all placements.** -/
theorem phase_one (hD : Dens f g) (hr : Placement r c) (hc : 0 < c) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ (n K T : ℕ) (R ϑ ε κ : ℝ) (J : ℕ), 2 ≤ n → 0 < K → 0 < T → 0 < G n → 0 ≤ ϑ → 0 < ε →
    ε ≤ 1/3 → 16/K ≤ ε → 0 < κ → 10*(1/(c*G n)) ≤ 1/blocks T n →
    1 ≤ n * blockD r (blocks T n) (G n) J → supBd g * (4*(1/(c*G n))) ≤ 1/2 →
    J ∈ goodN f r R ϑ G T K n →
    ∃ Φ : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Φ X) ∧ Integrable Φ (iidLaw (densLaw f) n) ∧
      ∫ X, Φ X ∂iidLaw (densLaw f) n ≤ phaseBound f g M n ((J:ℝ)/blocks T n)
        (blockD r (blocks T n) (G n) J) K (cells r c G T n J) ε (blockMean f r c G T K n 0 J) κ
        (3*(cells r c G T n J+1)*(4*T*ϑ*(R*T + ϑ))) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ s p, Placement s c → Mesh p (G n) →
        (∀ i ≤ G n, prim s (p i) = i / G n) → J ∉ farSet r s (1/(4*K)/G n) (blocks T n) →
        GoodBlock f X p (G n) (blocks T n) ε (cells r c G T n) (blockD r (blocks T n) (G n))
          (blockMean f r c G T K n 0) (fun _ => Φ X) J := by
  obtain ⟨M, hM, h⟩ := phase_mean hD
  refine ⟨M, hM, fun n K T R ϑ ε κ J hn hK hT hG hϑ hε hε1 hKε hκ h10 hnd hSw hJ => ?_⟩
  have hn0 : 0 < n := by omega
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hG' : (0:ℝ) < G n := by exact_mod_cast hG
  have hN := blocks_pos hT hn0
  have hN' : (0:ℝ) < blocks T n := by exact_mod_cast hN
  have hS := supBd_pos g
  classical
  obtain ⟨hJ1, hnear, -, α, β, hβ, hl⟩ := Finset.mem_filter.1 hJ
  have hJ2 := Finset.mem_range.1 hJ1
  obtain ⟨hd, hdw, hm, -, hh, -⟩ := block_fit hr hc hG hN hJ2 rfl h10
  have hu : 0 ≤ (J:ℝ)/blocks T n := by positivity
  have hu1 : (J:ℝ)/blocks T n + 1/blocks T n ≤ 1 := by
    rw [← add_div]; exact (div_le_one hN').2 (by exact_mod_cast hJ2)
  have hb : 0 ≤ 3*((cells r c G T n J:ℝ)+1)*(n*linErr β (ϑ/cb n) (1/blocks T n)) := by
    have := cb_nonneg n
    unfold linErr; positivity
  have hb1 := linErr_bound (R := R) hT hn0 hβ hϑ
  have hSd : supBd g * (2*(2/K*blockD r (blocks T n) (G n) J)) ≤ 1/2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hS.le) hSw
    have h2 : 2/(K:ℝ) ≤ 2 := div_le_self zero_le_two hK1
    have := mul_le_mul h2 hdw hd.le zero_le_two
    linarith
  obtain ⟨W, hW0, hW, hΦ0, hΦi, hΦe⟩ := h n K (cells r c G T n J) _ (1/blocks T n) _ ε
    (blockMean f r c G T K n 0 J) κ _ hn hu hu1 hd hK hm hh hε hκ hnd hSd hb
  refine ⟨_, hΦ0, hΦi, hΦe.trans ?_, ?_⟩
  · unfold phaseBound
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left hb1 (by positivity))
  · filter_upwards [hW] with X hX s p hs hp hpm hfar
    have h1 : ∫ t in ((J:ℝ)/blocks T n)..((J:ℝ)/blocks T n + 1/blocks T n), |s t - r t| ≤
        1/(4*K)/G n := by
      by_contra h2
      exact hfar (Finset.mem_filter.2 ⟨hJ1, not_le.1 h2⟩)
    have h2 := hnear.other hr hs hu hu1 h1
    have e : 1/(4*(K:ℝ))/G n + 1/(4*K)/G n = 1/(2*K)/G n := by field_simp; norm_num
    rw [e] at h2
    have hρ : 0 < blockRho r (blocks T n) J := hc.trans_le (rho_ge hr hc hN hJ2)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := block_bounds (V := blockMean f r c G T K n 0 J)
      (a := κ*(cells r c G T n J+1)) (e := ϑ/cb n) (W := W X) hs hc hG hp hpm hu hu1 hρ
      (show 0 ≤ 1/(2*(K:ℝ)) by positivity) h2 rfl hK le_rfl hh hε hε1 hKε hl hX hD.cont hn0
      (div_nonneg hϑ (cb_nonneg n)) hm (by positivity) (hW0 X)
    exact ⟨hm, b1, b2, b3, b4, b5, b6⟩

end OracleCount.SampleMenu
