module

public import JumpRisk.Weights.MixtureRisk
public import JumpRisk.Weights.NearError
public import JumpRisk.Weights.Cost

/-! # The Hellinger risk of the average over all trees

`tree_bound` puts the pieces together for one tree. `tree_rate`: the risk is o(n^{-2/3}), if the
mixture of the density with the uniform density has bounded variation and is bounded away from
zero. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.Weights
open GeneralPilot

variable {f U : ℝ → ℝ} {θ c M α : ℝ} {n J : ℕ}

/-- **The average over all trees of depth J**, weighted by the likelihood to the power α. -/
def treeMix (α θ : ℝ) (J : ℕ) (X : Fin n → ℝ) : ℝ → ℝ :=
  mix (prior (n / (1-θ)) J 1) (fun m => dens J m 0 1) α θ X

theorem dens_fam {N : ℝ} (hN : 0 ≤ N) (J : ℕ) :
    Fam (prior N J 1) (fun m => dens J m 0 1) (2 ^ J) where
  meas := dens_meas J 0 1
  model := (prior_valid hN J zero_le_one).mono fun m hm => by
    obtain ⟨l, p, b⟩ := dens_bounds J m 0 one_pos hm
    rw [zero_add] at b
    refine ⟨l, dens_meas_x m 0 1, p, fun x hx => (b x hx).1, fun x hx => (b x hx).2, ?_⟩
    rw [← interval_eq]
    simpa using dens_int J m 0 one_pos hm

/-- The constant of the price of one piece. -/
def pieceK (c M : ℝ) : ℝ := Real.log (64 / (c / (8 * M)))

/-- **The bound for one tree T** of depth at most d ≤ J - 1. -/
theorem tree_bound (s : Setup f θ c M) (hs : Shape (mixed θ f) U c (M+1)) (h0 : 0 < α) (h1 : α < 1)
    {T : Tree} {d I : ℕ} (hf : Fits (d+1) T) (hd : (2:ℝ) ^ d ≤ n / (1-θ)) (hJ : d + 1 ≤ J) :
    Integrable (fun X => hell (treeMix α θ J X) (mixed θ f)) (sampleLaw f n) ∧
    min α (1-α) * ∫ X, hell (treeMix α θ J X) (mixed θ f) ∂sampleLaw f n ≤
      α / (c / 2 * Real.exp (-4)) *
        (2 * err (mixed θ f) T 0 1 + errC (M+1) * T.leaves / (n / (1-θ))) +
      (2 * T.leaves * (pieceK c (M+1) +
        3 * Real.log (1 + √(2 * (n / (1-θ)) / 2 ^ I) / 2 ^ I)) +
        (12 + 54 / c * (U 1 - U 0)) * 2 ^ I) / (n / (1-θ)) := by
  have hc := s.c0
  set N : ℝ := n / (1-θ) with hNd
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hd
  have hM : 0 < M + 1 := hc.trans_le hs.le
  set η := c / (8 * (M+1)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith [hs.le]
  obtain ⟨J, rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  have hp := prior_prob hN.le (J+1) zero_le_one
  set A := near N η (mixed θ f) (J+1) T 0 1
  have hmean : mean (mixed θ f) 0 1 = 1 := by
    rw [mean, zero_add, interval_eq, s.mixed_mass, div_one]
  have hmass := near_mass hs hN.le hη0 hη1 (J+1) T 0 1 le_rfl one_pos (by norm_num)
    (hf.mono hJ)
  have hA := (Real.exp_pos _).trans_le hmass
  have hl0 : 0 ≤ level N 1 := by unfold level; positivity
  have key : ∀ m ∈ A, _ := fun m hm => near_err hs hN hη0 le_rfl J d T 0 1 1 m le_rfl one_pos
    (by norm_num) (by omega) hf (by simpa using hd) hm
    (by rw [hmean, mul_one]; exact Real.exp_le_one_iff.2 (by linarith))
    (by rw [hmean, mul_one]; exact Real.one_le_exp (by linarith))
  simp only [one_mul, zero_add] at key
  have hb := mixture_bound (μ := prior N (J+1) 1) (A := A) (e := 2 * err (mixed θ f) T 0 1 +
    errC (M+1) * T.leaves / N) s (dens_fam hN.le (J+1)) h0 h1 n hA
    (by positivity : 0 < c / 2 * Real.exp (-4)) (fun m hm x hx => ((key m hm).1 x hx).1)
    (near_meas _ _ _ _) (fun m hm => by rw [← interval_eq]; exact (key m hm).2)
  refine ⟨hb.1, ?_⟩
  have h2 := hb.2
  rw [← hNd] at h2
  have h3 : Real.log (1 / (prior N (J+1) 1).real A) ≤
      cost N (pieceK c (M+1)) (mixed θ f) T 0 1 := by
    rw [Real.log_div one_ne_zero hA.ne', Real.log_one, zero_sub]
    have := Real.log_le_log (Real.exp_pos _) hmass
    rw [Real.log_exp] at this
    exact neg_le.2 this
  have hK : 0 ≤ pieceK c (M+1) := Real.log_nonneg (by
    rw [one_le_div hη0]; linarith)
  have h4 := cost_le (I := I) hs hK hf hd
  have h5 := h2.trans (add_le_add_right (h3.trans h4) _)
  refine le_of_mul_le_mul_left ?_ hN
  refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_))
  · unfold treeMix; ring
  · rw [mul_add N, mul_div_cancel₀ _ hN.ne']; congr 1; ring

/-- The scaled bound. Here p = 2^I is within a factor 2 of 4^{-k} N^{1/3}. -/
theorem scaled_bound {r p N L V A₀ E₀ K K' ε e : ℝ} {k : ℕ} (hr : 0 < r) (hp : 0 < p)
    (hN : N = r ^ 3) (h1 : p ≤ (1/4) ^ k * r) (h2 : (1/4) ^ k * r < 2 * p) (hL : L ≤ 3 * p)
    (he : e ≤ ε / p ^ 2 + V ^ 2 / p ^ 3) (hA : 0 ≤ A₀) (hE : 0 ≤ E₀) (hK : 0 ≤ K)
    (hK' : 0 ≤ K') (hε : 0 ≤ ε) :
    r ^ 2 * (A₀ * (2 * e + E₀ * L / N) +
      (2 * L * (K + 3 * Real.log (1 + √(2 * N / p) / p)) + K' * p) / N) ≤
    A₀ * (8 * ε * 16 ^ k + 16 * V ^ 2 * 64 ^ k / r) +
      (3 * A₀ * E₀ + 6 * K + 54 + K') * (1/2) ^ k := by
  have h4 : (0:ℝ) < 4 ^ k := by positivity
  have hN0 : 0 < N := by rw [hN]; positivity
  have e4 : (1/4:ℝ) ^ k * 4 ^ k = 1 := by rw [← mul_pow]; norm_num
  have hrp : r ≤ 2 * 4 ^ k * p := by
    have := mul_le_mul_of_nonneg_left h2.le h4.le
    calc r = 4 ^ k * ((1/4) ^ k * r) := by rw [← mul_assoc, mul_comm (4 ^ k), e4, one_mul]
      _ ≤ _ := this.trans_eq (by ring)
  have e16 : (16:ℝ) ^ k = (4 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e64 : (64:ℝ) ^ k = (4 ^ k) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hd : (1/4:ℝ) ^ k ≤ (1/2) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hkd : ((k:ℝ) + 1) * (1/4) ^ k ≤ (1/2) ^ k := by
    have h5 : (k:ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    calc _ ≤ (2:ℝ) ^ k * (1/4) ^ k := by gcongr
      _ = _ := by rw [← mul_pow]; norm_num
  have hrr : r ^ 2 * (p / N) ≤ (1/4) ^ k := by
    rw [hN]
    have : r ^ 2 * (p / r ^ 3) = p / r := by field_simp
    rw [this, div_le_iff₀ hr]; exact h1
  have hlog : Real.log (1 + √(2 * N / p) / p) ≤ 3 * (k + 1) := by
    have h5 : √(2 * N / p) / p ≤ 4 * 8 ^ k := by
      rw [div_le_iff₀ hp, Real.sqrt_le_left (by positivity), div_le_iff₀ hp, hN]
      have h6 := pow_le_pow_left₀ hr.le hrp 3
      have e8 : (8:ℝ) ^ k ^ 1 * 8 ^ k = 64 ^ k := by rw [pow_one, ← mul_pow]; norm_num
      rw [pow_one] at e8
      calc 2 * r ^ 3 ≤ 2 * (2 * 4 ^ k * p) ^ 3 := by linarith
        _ = 16 * 64 ^ k * p ^ 3 := by rw [e64]; ring
        _ = _ := by rw [← e8]; ring
    have h6 : 1 + √(2 * N / p) / p ≤ 8 ^ (k+1) := by
      have : (1:ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith
    refine (Real.log_le_log (by positivity) h6).trans ?_
    rw [Real.log_pow, show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    have h7 : (0:ℝ) ≤ (k:ℝ) + 1 := by positivity
    nlinarith
  have hl0 : 0 ≤ Real.log (1 + √(2 * N / p) / p) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have t1 : r ^ 2 * (2 * e) ≤ 8 * ε * 16 ^ k + 16 * V ^ 2 * 64 ^ k / r := by
    have a1 : r ^ 2 * (ε / p ^ 2) ≤ 4 * ε * 16 ^ k := by
      rw [e16, mul_div_assoc', div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrp 2) hε
      calc _ = ε * r ^ 2 := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have a2 : r ^ 2 * (V ^ 2 / p ^ 3) ≤ 8 * V ^ 2 * 64 ^ k / r := by
      rw [e64, mul_div_assoc', div_le_div_iff₀ (by positivity) hr]
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrp 3) (sq_nonneg V)
      calc _ = V ^ 2 * r ^ 3 := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have a3 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ r ^ 2)
    calc _ = 2 * (r ^ 2 * e) := by ring
      _ ≤ 2 * (4 * ε * 16 ^ k + 8 * V ^ 2 * 64 ^ k / r) := by linarith
      _ = _ := by ring
  have t2 : r ^ 2 * (E₀ * L / N) ≤ 3 * E₀ * (1/2) ^ k := by
    calc _ ≤ r ^ 2 * (E₀ * (3 * p) / N) := by gcongr
      _ = 3 * E₀ * (r ^ 2 * (p / N)) := by ring
      _ ≤ _ := by gcongr; exact hrr.trans hd
  have t3 : r ^ 2 * ((2 * L * (K + 3 * Real.log (1 + √(2 * N / p) / p)) + K' * p) / N) ≤
      (6 * K + 54 + K') * (1/2) ^ k := by
    calc _ ≤ r ^ 2 * ((2 * (3 * p) * (K + 3 * (3 * (k + 1))) + K' * p) / N) := by
          gcongr
      _ = (6 * K + 54 * (k + 1) + K') * (r ^ 2 * (p / N)) := by ring
      _ ≤ (6 * K + 54 * (k + 1) + K') * (1/4) ^ k := by gcongr
      _ = (6 * K + K') * (1/4) ^ k + 54 * ((k + 1) * (1/4) ^ k) := by ring
      _ ≤ (6 * K + K') * (1/2) ^ k + 54 * (1/2) ^ k := by gcongr
      _ = _ := by ring
  have t4 := mul_le_mul_of_nonneg_left (add_le_add t1 t2) hA
  calc _ = A₀ * (r ^ 2 * (2 * e) + r ^ 2 * (E₀ * L / N)) +
        r ^ 2 * ((2 * L * (K + 3 * Real.log (1 + √(2 * N / p) / p)) + K' * p) / N) := by ring
    _ ≤ _ := add_le_add t4 t3
    _ = _ := by ring

end OracleCount.JumpRisk.Weights
