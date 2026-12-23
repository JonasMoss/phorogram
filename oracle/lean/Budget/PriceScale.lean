module

public import Budget.PriceConst
import Mathlib.Tactic

/-! # Fine and long grids, all slopes and densities

`priceRisk_near`: every fine and long grid comes close to the infimum. `priceRisk_ge` and
`priceRisk_tendsto` are the bound and the limit for the slope a, the density b and the price t. The
constant is (ab)^(2/3) P(t/b). For b = 0 < a the limit would be another one, so it is excluded. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

variable {s t a b : ℝ}

theorem priceRisk_near (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) : ∃ δ₀ L : ℝ, 0 < δ₀ ∧ 0 < L ∧
    ∀ (δ : ℝ) (m : ℕ), 0 < δ → δ ≤ δ₀ → L ≤ m*δ →
      priceRisk s 1 1 δ m ≤ (priceP s + ε) * (m*δ) := by
  obtain ⟨e, he, he1, hK⟩ := exists_tolerance hε (priceP s)
  obtain ⟨M, D, hM, hD, hA⟩ := priceP_exists s he
  have hC := priceP_nonneg hs
  set K := (1+e)^3 * (priceP s+e) with hKdef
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
  have hB : priceRisk s 1 1 δ (q*M) ≤ K * (M*D) := by
    calc _ ≤ priceRisk s 1 1 (q*δ) M := priceRisk_refine s 1 1 δ hq0 M
      _ ≤ (1+e)^3 * priceRisk s 1 1 D M := priceRisk_widen hs (by positivity) (by linarith) hq2 M
      _ ≤ (1+e)^3 * ((priceP s+e) * (M*D)) := by gcongr
      _ = _ := by rw [hKdef]; ring
  set u := m / (q*M)
  set r := m % (q*M)
  have hqM : 0 < q*M := Nat.mul_pos hq0 hM
  have hm : u*(q*M) + r = m := Nat.div_add_mod' m (q*M)
  have hr : priceRisk s 1 1 δ r ≤ ρ := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, priceRisk_nil]; exact hρ0.le
    · have h1 := priceRisk_one s 1 1 δ h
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
  have hmain : priceRisk s 1 1 δ m ≤ K*(m*δ) + ρ := by
    calc priceRisk s 1 1 δ m = priceRisk s 1 1 δ (u*(q*M) + r) := by rw [hm]
      _ ≤ priceRisk s 1 1 δ (u*(q*M)) + priceRisk s 1 1 δ r := priceRisk_add s 1 1 δ _ _
      _ ≤ u * priceRisk s 1 1 δ (q*M) + ρ := add_le_add (priceRisk_mul s 1 1 δ _ _) hr
      _ ≤ u * (K*(M*D)) + ρ := by gcongr
      _ = K*(u*(M*D)) + ρ := by ring
      _ ≤ _ := by gcongr
  have h5 : ρ ≤ ε/2*(m*δ) := by
    have := (div_le_iff₀ hε).1 hL
    linarith
  have h6 : K*(m*δ) ≤ (priceP s+ε/2)*(m*δ) := by gcongr
  linarith

/-- **Every grid is above the constant.** -/
theorem priceRisk_ge (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) {δ : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : 0 < m) : (b*a)^(2/3:ℝ) * priceP (t/b) * (m*δ) ≤ priceRisk t a b δ m := by
  rcases eq_or_ne (a*b) 0 with h | h
  · rw [mul_comm b a, h, Real.zero_rpow (by norm_num), zero_mul, zero_mul]
    exact priceRisk_nonneg ht a hb hδ.le m
  · have hb' := hb.lt_of_ne' (right_ne_zero_of_mul h)
    obtain ⟨u, hu, h1, h2⟩ := exists_scale (ha.lt_of_ne' (left_ne_zero_of_mul h)) hb'
    rw [priceRisk_scale hb' h1, mul_comm b a, ← h2]
    have := mul_le_mul_of_nonneg_left
      (priceP_mul_le (div_nonneg ht hb) (mul_pos hu hδ) hm) hb
    linarith

/-- **The limit for fine and long grids.** -/
theorem priceRisk_tendsto (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : b = 0 → a = 0) :
    Tendsto (fun q : ℕ => priceRisk t a b (1/q) (q*q) / q) atTop
      (𝓝 ((b*a)^(2/3:ℝ) * priceP (t/b))) := by
  have hlow : ∀ᶠ q : ℕ in atTop,
      (b*a)^(2/3:ℝ) * priceP (t/b) ≤ priceRisk t a b (1/q) (q*q) / q := by
    filter_upwards [eventually_gt_atTop 0] with q hq
    have hq0 : (0:ℝ) < q := by positivity
    rw [le_div_iff₀ hq0]
    have h := priceRisk_ge ht ha hb (one_div_pos.2 hq0) (Nat.mul_pos hq hq)
    rwa [Nat.cast_mul, mul_assoc (q:ℝ), mul_one_div_cancel hq0.ne', mul_one] at h
  rcases eq_or_ne a 0 with rfl | ha'
  · rw [mul_zero, Real.zero_rpow (by norm_num), zero_mul] at hlow ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto
        (fun q : ℕ => (b + t) / (q:ℝ)) atTop (𝓝 0)) hlow ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    have := priceRisk_one t 0 b (1/q) (Nat.mul_pos hq hq)
    gcongr
    simpa using this
  · have hb' : 0 < b := hb.lt_of_ne' fun h => ha' (h0 h)
    obtain ⟨u, hu, h1, h2⟩ := exists_scale (ha.lt_of_ne' ha') hb'
    refine tendsto_order.2 ⟨fun y hy => hlow.mono fun q hq => hy.trans_le hq, fun y hy => ?_⟩
    rw [mul_comm b a, ← h2] at hy
    have hs : 0 < b*u := by positivity
    set P := priceP (t/b)
    set ε := (y - b*u*P) / (2*(b*u)) with hεdef
    have hε : 0 < ε := div_pos (sub_pos.2 hy) (by positivity)
    obtain ⟨δ₀, L, hδ₀, hL, hN⟩ := priceRisk_near (div_nonneg ht hb) hε
    have e1 : ∀ᶠ q : ℕ in atTop, u*(1/(q:ℝ)) ≤ δ₀ := by
      have : Tendsto (fun q : ℕ => u*(1/(q:ℝ))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul u
      exact this.eventually_le_const hδ₀
    have e2 : ∀ᶠ q : ℕ in atTop, L ≤ (q:ℝ)*u :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const hu).eventually_ge_atTop L
    filter_upwards [e1, e2, eventually_gt_atTop 0] with q h3 h4 hq
    have hq0 : (0:ℝ) < q := by positivity
    have h5 : ((q*q : ℕ):ℝ) * (u*(1/q)) = q*u := by push_cast; field_simp
    have h6 := hN (u*(1/q)) (q*q) (by positivity) h3 (by rwa [h5])
    rw [h5] at h6
    rw [div_lt_iff₀ hq0, priceRisk_scale hb' h1]
    have h7 : ε*(b*u) = (y - b*u*P)/2 := by rw [hεdef]; field_simp
    have h8 : (P + ε)*(b*u) < y := by rw [add_mul, h7]; linarith
    calc _ ≤ b*((P+ε)*(q*u)) := mul_le_mul_of_nonneg_left h6 hb
      _ = (P+ε)*(b*u)*q := by ring
      _ < _ := mul_lt_mul_of_pos_right h8 hq0

end OracleCount.Budget
