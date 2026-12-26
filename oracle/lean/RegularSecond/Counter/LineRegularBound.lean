module

public import RegularSecond.Counter.LineDefs

/-! # Uniform envelope for compactly supported increments on the line -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ContDiff
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open LineValues

variable {g g' ψ : ℝ → ℝ}


theorem Bump.deriv_zero (hb : Bump ψ) :
    (∀ x ∉ Icc (1/4:ℝ) (1/2), deriv ψ x = 0) ∧
    (∀ x ∉ Icc (1/4:ℝ) (1/2), deriv (deriv ψ) x = 0) := by
  have c1 : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hb.smooth).2
  have h1 := LineValues.deriv_zero
    (fun x => (hb.smooth.differentiable (by simp) x).hasDerivAt) hb.supp
  exact ⟨h1, LineValues.deriv_zero (fun x => (c1.differentiable (by simp) x).hasDerivAt) h1⟩

theorem Bump.bound_lip (hb : Bump ψ) :
    ∃ M > (0:ℝ), ∀ q ∈ ({ψ, deriv ψ, deriv (deriv ψ)} : Set (ℝ → ℝ)),
      (∀ x, |q x| ≤ M) ∧ (∀ x y, |q x - q y| ≤ M * |x-y|) := by
  have c1 : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hb.smooth).2
  have c2 : ContDiff ℝ ∞ (deriv (deriv ψ)) := (contDiff_infty_iff_deriv.mp c1).2
  have aux {q : ℝ → ℝ} (hc : ContDiff ℝ ∞ q) (hs : ∀ x ∉ Icc (1/4:ℝ) (1/2), q x = 0) :
      ∃ K > (0:ℝ), ∀ M, K ≤ M → (∀ x, |q x| ≤ M) ∧ (∀ x y, |q x - q y| ≤ M * |x-y|) := by
    have hk : HasCompactSupport q := HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (1/4:ℝ)) (b := 1/2)) fun x hx => by
        by_contra h; exact hx (hs x h)
    obtain ⟨L, hL⟩ := hc.lipschitzWith_of_hasCompactSupport hk (by simp)
    obtain ⟨B, hB, hu⟩ := (Ev.of_supp hc.continuous (R := 1) fun x hx => hs x fun h => by
      rw [abs_of_pos (show 0 < x by linarith [h.1])] at hx; linarith [h.2]).bound
    refine ⟨B + L + 1, by positivity, fun M hM => ⟨fun x => (hu x).trans (by linarith [L.2]), ?_⟩⟩
    intro x y
    have := hL.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  obtain ⟨M, hM, a⟩ := aux hb.smooth hb.supp
  obtain ⟨L, hL, b⟩ := aux c1 hb.deriv_zero.1
  obtain ⟨D, hD, c⟩ := aux c2 hb.deriv_zero.2
  refine ⟨M+L+D, by positivity, ?_⟩
  rintro q (rfl|rfl|hq)
  · exact a _ (by linarith)
  · exact b _ (by linarith)
  · rw [show q = deriv (deriv ψ) from hq]
    exact c _ (by linarith)

theorem size_coeff {n : ℕ} (hn : 16 ≤ n) :
    0 ≤ coeff n ∧ 1 ≤ π * ↑(2*n) ∧ π * ↑(2*n) ≤ 8 * (n:ℝ) ∧
    coeff n * (π * ↑(2*n)) ^ 2 ≤ 8 * env n := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hl := log_nonneg hn1
  refine ⟨by unfold coeff amp; positivity, ?_, ?_, ?_⟩
  · push_cast; nlinarith [pi_gt_three]
  · push_cast; nlinarith [pi_lt_four]
  · calc
      _ = amp n * (π * ↑(2*n)) := by rw [coeff]; push_cast; field_simp
      _ ≤ _ := by
        rw [coeff_eq hn1, env]
        gcongr <;> linarith [pi_lt_four]

theorem Bump.inc_bound (hb : Bump ψ) : ∃ C > (0:ℝ), ∀ n : ℕ, 16 ≤ n → ∀ x : ℝ,
    |inc ψ n x| ≤ C * env n ∧ |incD ψ n x| ≤ C * env n := by
  obtain ⟨M,hM,h⟩ := hb.bound_lip
  refine ⟨32 * M, by positivity, fun n hn x => ?_⟩
  obtain ⟨hc, hT, -, he⟩ := size_coeff hn
  let T := π * ↑(2*n)
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have ht' : T ≤ T^2 := le_self_pow₀ hT (by norm_num)
  have h1 : M ≤ T^2 * M := le_mul_of_one_le_left hM.le (hT.trans ht')
  have h2 : T * M ≤ T^2 * M := by gcongr
  have h3 : coeff n * (4 * (T^2*M)) ≤ 32 * M * env n := by
    calc _ = 4 * M * (coeff n * T^2) := by ring
         _ ≤ 4 * M * (8 * env n) := by gcongr
         _ = _ := by ring
  have aux {u v : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ 1) : |u * v| ≤ M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hu
  have a := (h ψ (by simp)).1 x
  have b := (h (deriv ψ) (by simp)).1 x
  have c := (h (deriv (deriv ψ)) (by simp)).1 x
  constructor
  · rw [inc, waveR, abs_mul, abs_of_nonneg hc]
    refine le_trans ?_ h3
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hc
    rw [abs_mul (π * _), abs_of_pos ht]
    calc _ ≤ M + T * M := add_le_add (aux b (abs_cos_le_one _))
           (mul_le_mul_of_nonneg_left (aux a (abs_sin_le_one _)) ht.le)
         _ ≤ _ := by linarith
  · rw [incD, waveR', abs_mul, abs_of_nonneg hc]
    refine le_trans ?_ h3
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)) hc
    rw [abs_mul (2 * (π * _)), abs_of_pos (by positivity : 0 < 2*T),
      abs_mul ((π * _) ^ 2), abs_of_nonneg (sq_nonneg T)]
    calc _ ≤ M + 2*T*M + T^2*M := add_le_add (add_le_add (aux c (abs_cos_le_one _))
           (mul_le_mul_of_nonneg_left (aux b (abs_sin_le_one _)) (by positivity)))
           (mul_le_mul_of_nonneg_left (aux a (abs_cos_le_one _)) (by positivity))
         _ ≤ _ := by linarith

end OracleCount.RegularSecond.Counter
