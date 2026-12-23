module

public import GridCounts.Order

/-! # The block length for the lower bound

Q = ⌈M q⌉ with q = (G³/n)^{1/5} the critical bin size, M a large constant, and all numerical
conditions that the lower bound uses. -/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

/-- α is a quarter of the slope, lam a large constant. -/
structure Scale (n G Q : ℕ) (T lam M α : ℝ) : Prop where
  two : 2 ≤ Q
  size : (Q:ℝ) ≤ 2*M*((n:ℝ)/G)
  low : 2 ≤ α*((n:ℝ)/G^2*(Q:ℝ)^2)
  high : α*((n:ℝ)/G^2*(Q:ℝ)^2) ≤ 4*α*M^2*(√((n:ℝ)/G)*√(Q:ℝ))
  long : √((n:ℝ)/G) ≤ α*((n:ℝ)/G^2*(Q:ℝ)^2)*√(Q:ℝ)
  height : lam ≤ √((n:ℝ)/G)*√(Q:ℝ)
  height' : √((n:ℝ)/G)*√(Q:ℝ) ≤ 4*T
  balance : √((n:ℝ)/G)*√(Q:ℝ)*T^2 = (n:ℝ)/G*(Q*√(T*G/Q))
  order : gridOrder n G ≤ 2*M*√(T*G/Q)
  time : lam*T ≤ √(T*G/Q)
  cells : lam*((G:ℝ)/Q^2) ≤ √(T*G/Q)

set_option maxHeartbeats 1000000 in
theorem scale_exists {n G : ℕ} {T lam M α : ℝ} (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) (hG : T ≤ (G:ℝ))
    (hGn : (G:ℝ)^4 ≤ (n:ℝ)^3) (hl : 1 ≤ lam) (hM : 1 ≤ M) (hα : 0 < α) (hαM : 2 ≤ α*M)
    (hlq : (2*M*lam^2)^2 ≤ criticalSize n G) : ∃ Q, Scale n G Q T lam M α := by
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hn1 : 0 < n := by exact_mod_cast hn0
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hq := criticalSize_pos hn1 hG0
  have hq5 := criticalSize_pow (n := n) (G := G)
  have hJsq := gridOrder_sq hn1 hG0 hT' hn
  have hdrift := critical_drift hn1 hG0
  have htie := critical_tie hn1 hG0 hGn
  set q := criticalSize n G with hqd
  let L := 2*M*lam^2
  have hl2 : 1 ≤ lam^2 := one_le_pow₀ hl
  have hlam : lam ≤ lam^2 := by nlinarith
  have hML : 2*M ≤ L := by unfold L; nlinarith
  have hL : 2 ≤ L := by linarith
  have hlL : lam^2 ≤ L := by unfold L; nlinarith
  have hLq : L^2 ≤ q := hlq
  have hLq1 : L ≤ q := by nlinarith
  have hq1 : 2 ≤ q := by linarith
  have hG3 : (G:ℝ)^3 = q^5*T^3 := by rw [hq5, ← hn]; field_simp
  have hL3 : L^3 ≤ q^2 := by
    calc L^3 ≤ L^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = (L^2)^2 := by ring
      _ ≤ q^2 := by gcongr
  have hTqL : L*(T*q) ≤ G := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hG'.le ?_
    rw [hG3]
    calc (L*(T*q))^3 = L^3*(q^3*T^3) := by ring
      _ ≤ q^2*(q^3*T^3) := by gcongr
      _ = _ := by ring
  have hLG : L*G ≤ T*q^3 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    calc (L*G)^3 = L^3*(q^5*T^3) := by rw [mul_pow, hG3]
      _ ≤ q^4*(q^5*T^3) := by
        gcongr
        exact hL3.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = _ := by ring
  have hMq : q ≤ M*q := by nlinarith
  let Q := ⌈M*q⌉₊
  have hQ1 : M*q ≤ Q := Nat.le_ceil _
  have hQ2 : (Q:ℝ) ≤ 2*M*q := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ M*q by positivity)).le
    change (Q:ℝ) ≤ _ at this; linarith
  have hQ' : (0:ℝ) < Q := by linarith
  set s := √((n:ℝ)/G) with hs
  have hs0 : 0 < s := by positivity
  have hss : s^2 = (n:ℝ)/G := sq_sqrt (by positivity)
  have hr0 : 0 < √q := by positivity
  have hrr : √q^2 = q := sq_sqrt hq.le
  have hrs : √q ≤ s := sqrt_le_sqrt htie
  have hRR : √(Q:ℝ)^2 = Q := sq_sqrt hQ'.le
  have hR1 : √q ≤ √(Q:ℝ) := sqrt_le_sqrt (by linarith)
  have hr1 : 1 ≤ √q := one_le_sqrt.mpr (by linarith)
  -- the drift over q² cells
  have hrho : (n:ℝ)/G^2*q^2*√q = s := by
    have e : (n:ℝ)/G^2 = s^2/G := by rw [hss]; field_simp
    rw [e]
    calc s^2/G*q^2*√q = s*(s/G*(√q*q*q)) := by ring
      _ = s := by rw [hdrift, mul_one]
  have hrho0 : 0 < (n:ℝ)/G^2 := by positivity
  have hαM2 : 2 ≤ α*M^2 := by nlinarith
  have hlow : α*M^2*s ≤ α*((n:ℝ)/G^2*(Q:ℝ)^2)*√q := by
    calc α*M^2*s = α*((n:ℝ)/G^2*(M*q)^2)*√q := by rw [← hrho]; ring
      _ ≤ _ := by gcongr
  have hqs : q ≤ s*√(Q:ℝ) := by
    calc q = √q*√q := by rw [← sq, hrr]
      _ ≤ _ := by gcongr
  have hTGQ : T*G/(2*M*q) ≤ T*G/Q := by gcongr
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (2:ℝ) ≤ Q := by linarith
    exact_mod_cast this
  · exact hQ2.trans (by gcongr)
  · refine le_of_mul_le_mul_right (le_trans ?_ hlow) hr0
    calc 2*√q ≤ α*M^2*√q := by gcongr
      _ ≤ _ := by gcongr
  · refine le_of_mul_le_mul_right ?_ hr0
    calc α*((n:ℝ)/G^2*(Q:ℝ)^2)*√q ≤ α*((n:ℝ)/G^2*(2*M*q)^2)*√q := by gcongr
      _ = 4*α*M^2*s*1 := by rw [← hrho]; ring
      _ ≤ 4*α*M^2*s*(√(Q:ℝ)*√q) := by
        gcongr; nlinarith
      _ = _ := by ring
  · calc s ≤ α*M^2*s := le_mul_of_one_le_left hs0.le (by linarith)
      _ ≤ _ := hlow
      _ ≤ _ := by gcongr
  · linarith
  · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [mul_pow, hss, hRR, hn, div_mul_eq_mul_div, div_le_iff₀ hG']
    have h1 : 2*M*(T*q) ≤ G := (mul_le_mul_of_nonneg_right hML (by positivity)).trans hTqL
    calc T^3*Q ≤ T^3*(2*M*q) := by gcongr
      _ = T^2*(2*M*(T*q)) := by ring
      _ ≤ T^2*G := by gcongr
      _ ≤ _ := by have : 0 < T^2*G := by positivity
                  nlinarith
  · refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity : 0 ≤ T*G/Q), hss, hRR, hn]
    field_simp
  · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [mul_pow, sq_sqrt (by positivity)]
    have h1 : gridOrder n G^2 = T*G/q := by rw [← hJsq]; field_simp
    rw [h1]
    calc T*G/q = 2*M*(T*G/(2*M*q)) := by field_simp
      _ ≤ 2*M*(T*G/Q) := by gcongr
      _ ≤ _ := by
        have : 2*M ≤ (2*M)^2 := by nlinarith
        gcongr
  · apply le_sqrt_of_sq_le
    refine le_trans ?_ hTGQ
    rw [le_div_iff₀ (by positivity)]
    calc (lam*T)^2*(2*M*q) = T*(L*(T*q)) := by unfold L; ring
      _ ≤ T*G := by gcongr
  · apply le_sqrt_of_sq_le
    refine le_trans ?_ hTGQ
    have h1 : (G:ℝ)/Q^2 ≤ G/q^2 := by gcongr; linarith
    calc (lam*((G:ℝ)/Q^2))^2 ≤ (lam*((G:ℝ)/q^2))^2 := by gcongr
      _ = (L*G)*G/(2*M*q^4) := by unfold L; field_simp
      _ ≤ (T*q^3)*G/(2*M*q^4) := by gcongr
      _ = _ := by field_simp

end OracleCount.GridH1
