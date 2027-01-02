module

public import PseudoRegular.RunPrice
import Mathlib.Tactic

/-! Approximate the infimum uniformly on fine, long grids by repeating a near-optimal block. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

variable {s t a b : ℝ}

theorem runRisk_near (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) : ∃ δ₀ L : ℝ, 0 < δ₀ ∧ 0 < L ∧
    ∀ (δ : ℝ) (m : ℕ), 0 < δ → δ ≤ δ₀ → L ≤ m*δ →
      runRisk s 1 1 δ m ≤ (priceU s + ε) * (m*δ) := by
  obtain ⟨e, he, he1, hK⟩ := exists_tolerance hε (priceU s)
  obtain ⟨M, D, hM, hD, hA⟩ := priceU_exists s he
  have hC := priceU_nonneg hs
  set K := (1+e)^3 * (priceU s+e) with hKdef
  have hK0 : 0 ≤ K := by positivity
  set ρ := (2*(M*D))^3 / 12 + 1 + s with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨e*D, 2*ρ/ε, by positivity, by positivity, fun δ m hδ hδ0 hL => ?_⟩
  set q := ⌈D/δ⌉₊ with hq
  have hq0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have hq1 : D ≤ q*δ := (div_le_iff₀ hδ).1 (Nat.le_ceil _)
  have hq2 : q*δ ≤ (1+e)*D := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ D/δ by positivity)
    have h' : (q:ℝ)*δ ≤ (D/δ+1)*δ := mul_le_mul_of_nonneg_right h.le hδ.le
    rw [add_mul, div_mul_cancel₀ _ hδ.ne'] at h'
    linarith
  have hB : runRisk s 1 1 δ (q*M) ≤ K * (M*D) := by
    calc _ ≤ runRisk s 1 1 (q*δ) M := runRisk_refine s 1 1 δ hq0 M
      _ ≤ (1+e)^3 * runRisk s 1 1 D M := runRisk_widen hs (by positivity) (by linarith) hq2 M
      _ ≤ (1+e)^3 * ((priceU s+e) * (M*D)) := by gcongr
      _ = _ := by rw [hKdef]; ring
  set u := m / (q*M)
  set r := m % (q*M)
  have hqM : 0 < q*M := Nat.mul_pos hq0 hM
  have hm : u*(q*M) + r = m := Nat.div_add_mod' m (q*M)
  have hr : runRisk s 1 1 δ r ≤ ρ := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, runRisk_nil]; exact hρ0.le
    · have h1 := runRisk_one s 1 1 δ h
      have h2 : (r:ℝ)*δ ≤ 2*(M*D) := by
        have h3 : (r:ℝ) ≤ q*M := by exact_mod_cast (Nat.mod_lt m hqM).le
        calc (r:ℝ)*δ ≤ (q*M)*δ := by gcongr
          _ = M*(q*δ) := by ring
          _ ≤ M*(2*D) := by
            refine mul_le_mul_of_nonneg_left (hq2.trans ?_) (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_right (by linarith) hD.le
          _ = _ := by ring
      have h4 : ((r:ℝ)*δ)^3 ≤ (2*(M*D))^3 := by gcongr
      rw [hρ]; linarith
  have hu : (u:ℝ)*(M*D) ≤ m*δ := by
    have h1 : ((u*(q*M) : ℕ):ℝ) ≤ m := Nat.cast_le.2 (Nat.div_mul_le_self m (q*M))
    calc (u:ℝ)*(M*D) ≤ u*(M*(q*δ)) := by gcongr
      _ = ((u*(q*M) : ℕ):ℝ)*δ := by push_cast; ring
      _ ≤ _ := by gcongr
  have hmain : runRisk s 1 1 δ m ≤ K*(m*δ) + ρ := by
    calc runRisk s 1 1 δ m = runRisk s 1 1 δ (u*(q*M) + r) := by rw [hm]
      _ ≤ runRisk s 1 1 δ (u*(q*M)) + runRisk s 1 1 δ r := runRisk_add s 1 1 δ _ _
      _ ≤ u * runRisk s 1 1 δ (q*M) + ρ := add_le_add (runRisk_mul s 1 1 δ _ _) hr
      _ ≤ u * (K*(M*D)) + ρ := by gcongr
      _ = K*(u*(M*D)) + ρ := by ring
      _ ≤ _ := by gcongr
  have h5 : ρ ≤ ε/2*(m*δ) := by
    have := (div_le_iff₀ hε).1 hL
    linarith
  have h6 : K*(m*δ) ≤ (priceU s+ε/2)*(m*δ) := by gcongr
  linarith

/-- **Every grid is above the constant.** -/
theorem runRisk_ge (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) {δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : 0 < m) : (b*a)^(2/3:ℝ) * priceU (t/b) * (m*δ) ≤ runRisk t a b δ m := by
  rcases eq_or_ne (a*b) 0 with h | h
  · rw [mul_comm b a, h, Real.zero_rpow (by norm_num), zero_mul, zero_mul]
    exact runRisk_nonneg ht a hb hδ.le m
  · have hb' := hb.lt_of_ne' (right_ne_zero_of_mul h)
    obtain ⟨u, hu, h1, h2⟩ := exists_scale (ha.lt_of_ne' (left_ne_zero_of_mul h)) hb'
    rw [runRisk_scale hb' h1, mul_comm b a, ← h2]
    have := mul_le_mul_of_nonneg_left
      (priceU_mul_le (div_nonneg ht hb) (mul_pos hu hδ) hm) hb
    linarith


end OracleCount.PseudoRegular
