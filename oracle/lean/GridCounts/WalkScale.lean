module

public import GridCounts.Order
public import GridCounts.Walk

/-! The choice Q = ⌈2q⌉ for the block length, q the critical bin size, and all
numerical conditions used by the lower bound. -/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount

structure WalkScale (n G Q : ℕ) (T lam : ℝ) : Prop where
  pos : 0 < Q
  coarse : 4*T ≤ G
  fine : 4*G ≤ n
  size : (Q:ℝ) ≤ 4*((n:ℝ)/G)
  low : 2 ≤ (n:ℝ)/G^2*(Q:ℝ)^2
  high : (n:ℝ)/G^2*(Q:ℝ)^2 ≤ 2*(√((n:ℝ)/G)*√(Q:ℝ))
  long : √((n:ℝ)/G) ≤ (n:ℝ)/G^2*(Q:ℝ)^2*√(Q:ℝ)
  big : 40 ≤ √((n:ℝ)/G)*√(Q:ℝ)
  sum : 2*(√((n:ℝ)/G)/G)*(√(Q:ℝ)*Q*Q) + 3*√(Q:ℝ)/√((n:ℝ)/G) ≤ 40
  height : 4*lam ≤ √((n:ℝ)/G)*√(Q:ℝ)
  height' : √((n:ℝ)/G)*√(Q:ℝ) ≤ 4*T
  balance : √((n:ℝ)/G)*√(Q:ℝ)*T^2 = (n:ℝ)/G*(Q*√(T*G/Q))
  order : gridOrder n G ≤ 2*√(T*G/Q)
  time : lam*T ≤ √(T*G/Q)
  cells : lam*((G:ℝ)/Q^2) ≤ √(T*G/Q)

set_option maxHeartbeats 1000000 in
theorem walk_scale {n G : ℕ} {T lam : ℝ} (hT : 16 ≤ T) (hn : (n:ℝ) = T^3) (hG : T ≤ (G:ℝ))
    (hGn : (G:ℝ)^4 ≤ (n:ℝ)^3) (hl : 3 ≤ lam) (hlq : (3*lam^2)^2 ≤ criticalSize n G) :
    ∃ Q, WalkScale n G Q T lam := by
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hn1 : 0 < n := by exact_mod_cast hn0
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hq := criticalSize_pos hn1 hG0
  have hq5 := criticalSize_pow (n := n) (G := G)
  have hJsq := gridOrder_sq hn1 hG0 hT' hn
  have hJ0 := gridOrder_nonneg (n := n) (G := G)
  have hdrift := critical_drift hn1 hG0
  have htie := critical_tie hn1 hG0 hGn
  set q := criticalSize n G with hqd
  let L := 3*lam^2
  have hL : 27 ≤ L := by unfold L; nlinarith
  have hLq : L^2 ≤ q := hlq
  have hq40 : 729 ≤ q := by nlinarith
  have hlamq : 4*lam ≤ q := by nlinarith
  have hG3 : (G:ℝ)^3 = q^5*T^3 := by rw [hq5,← hn]; field_simp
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
    calc (L*G)^3 = L^3*(q^5*T^3) := by rw [mul_pow,hG3]
      _ ≤ q^4*(q^5*T^3) := by
        gcongr
        exact hL3.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = _ := by ring
  let Q := ⌈2*q⌉₊
  have hQ1 : 2*q ≤ Q := Nat.le_ceil _
  have hQ2 : (Q:ℝ) ≤ 3*q := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 2*q by positivity)).le
    change (Q:ℝ) ≤ _ at this; linarith
  have hQ' : (0:ℝ) < Q := by linarith
  have hQ0 : 0 < Q := by exact_mod_cast hQ'
  set s := √((n:ℝ)/G) with hs
  have hs0 : 0 < s := by positivity
  have hss : s^2 = (n:ℝ)/G := sq_sqrt (by positivity)
  have hr0 : 0 < √q := by positivity
  have hrr : √q^2 = q := sq_sqrt hq.le
  have hrs : √q ≤ s := sqrt_le_sqrt htie
  have hR0 : 0 < √(Q:ℝ) := by positivity
  have hRR : √(Q:ℝ)^2 = Q := sq_sqrt hQ'.le
  have hR1 : √q ≤ √(Q:ℝ) := sqrt_le_sqrt (by linarith)
  have hR2 : √(Q:ℝ) ≤ 1.74*√q := by
    rw [sqrt_le_left (by positivity),mul_pow,hrr]; norm_num; linarith
  have hr27 : 27 ≤ √q := by apply le_sqrt_of_sq_le; norm_num; exact hq40
  -- the drift over q² cells
  have hrho : (n:ℝ)/G^2*q^2*√q = s := by
    have e : (n:ℝ)/G^2 = s^2/G := by rw [hss]; field_simp
    rw [e]
    calc s^2/G*q^2*√q = s*(s/G*(√q*q*q)) := by ring
      _ = s := by rw [hdrift,mul_one]
  have hrho0 : 0 < (n:ℝ)/G^2 := by positivity
  have hlow : 4*s ≤ (n:ℝ)/G^2*(Q:ℝ)^2*√q := by
    have : (2*q)^2 ≤ (Q:ℝ)^2 := by gcongr
    calc 4*s = (n:ℝ)/G^2*(2*q)^2*√q := by rw [← hrho]; ring
      _ ≤ _ := by gcongr
  have hhigh : (n:ℝ)/G^2*(Q:ℝ)^2*√q ≤ 9*s := by
    calc _ ≤ (n:ℝ)/G^2*(3*q)^2*√q := by gcongr
      _ = _ := by rw [← hrho]; ring
  have hsq : 729 ≤ s*√(Q:ℝ) := by
    calc (729:ℝ) ≤ q := hq40
      _ = √q*√q := by rw [← sq,hrr]
      _ ≤ _ := by gcongr
  have hqs : q ≤ s*√(Q:ℝ) := by
    calc q = √q*√q := by rw [← sq,hrr]
      _ ≤ _ := by gcongr
  have hTGQ : T*G/(3*q) ≤ T*G/Q := by gcongr
  refine ⟨Q,hQ0,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · nlinarith [mul_pos hT' hq]
  · by_contra! h
    have h' : (n:ℝ) < 4*G := by exact_mod_cast h
    have h2 : (n:ℝ)^4 < (4*G)^4 := by gcongr
    have h3 : (4096:ℝ) ≤ n := by
      rw [hn]
      calc (4096:ℝ) = 16^3 := by norm_num
        _ ≤ T^3 := by gcongr
    have h4 : (4096:ℝ)*n^3 ≤ n^4 := by
      calc _ ≤ (n:ℝ)*n^3 := by gcongr
        _ = _ := by ring
    have h5 : (0:ℝ) < n^3 := by positivity
    linarith
  · linarith
  · refine le_of_mul_le_mul_right ?_ hr0
    linarith
  · refine le_of_mul_le_mul_right (hhigh.trans ?_) hr0
    have : 27*27 ≤ √(Q:ℝ)*√q := by gcongr; linarith
    nlinarith
  · calc s ≤ 4*s := by linarith
      _ ≤ (n:ℝ)/G^2*(Q:ℝ)^2*√q := hlow
      _ ≤ _ := by gcongr
  · linarith
  · have h1 : 2*(s/G)*(√(Q:ℝ)*Q*Q) ≤ 31.4 := by
      calc _ ≤ 2*(s/G)*((1.74*√q)*(3*q)*(3*q)) := by gcongr
        _ = 31.32*(s/G*(√q*q*q)) := by ring
        _ ≤ _ := by rw [hdrift]; norm_num
    have h2 : 3*√(Q:ℝ)/s ≤ 5.22 := by
      rw [div_le_iff₀ hs0]
      calc _ ≤ 3*(1.74*√q) := by gcongr
        _ ≤ 3*(1.74*s) := by gcongr
        _ = _ := by ring
    calc _ ≤ (31.4:ℝ)+5.22 := add_le_add h1 h2
      _ ≤ 40 := by norm_num
  · linarith
  · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [mul_pow,hss,hRR,hn,div_mul_eq_mul_div,div_le_iff₀ hG']
    have h1 : T*q ≤ G := by nlinarith [mul_pos hT' hq]
    calc T^3*Q ≤ T^3*(3*q) := by gcongr
      _ = 3*T^2*(T*q) := by ring
      _ ≤ 3*T^2*G := by gcongr
      _ ≤ _ := by have : 0 < T^2*G := by positivity
                  nlinarith
  · refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow,mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity : 0 ≤ T*G/Q),hss,hRR,hn]
    field_simp
  · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [mul_pow,sq_sqrt (by positivity)]
    have h1 : gridOrder n G^2 = T*G/q := by rw [← hJsq]; field_simp
    rw [h1]
    calc T*G/q = 3*(T*G/(3*q)) := by field_simp
      _ ≤ 3*(T*G/Q) := by gcongr
      _ ≤ _ := by have : 0 ≤ T*G/Q := by positivity
                  linarith
  · apply le_sqrt_of_sq_le
    refine le_trans ?_ hTGQ
    rw [le_div_iff₀ (by positivity)]
    calc (lam*T)^2*(3*q) = T*(L*(T*q)) := by unfold L; ring
      _ ≤ T*G := by gcongr
  · apply le_sqrt_of_sq_le
    refine le_trans ?_ hTGQ
    have h1 : (G:ℝ)/Q^2 ≤ G/q^2 := by gcongr; linarith
    calc (lam*((G:ℝ)/Q^2))^2 ≤ (lam*((G:ℝ)/q^2))^2 := by gcongr
      _ = (L*G)*G/(3*q^4) := by unfold L; field_simp
      _ ≤ (T*q^3)*G/(3*q^4) := by gcongr
      _ = _ := by field_simp

end OracleCount
