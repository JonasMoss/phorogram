module

public import GridCounts.Order

/-! The window for n^{3/4} ≤ G ≤ n^{8/9}. It has Q = ⌈l² q⌉ cells, where q is
the critical bin size and l is a large constant, and the size of the jumps is
h = min((n/G²)Q², 1/4). The upper limit n^{8/9} is used in the bounds `cells`
and `bad`, where only l is at our disposal. -/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

structure FineScale (n G Q : ℕ) (T h l lam M θ : ℝ) : Prop where
  pos : 0 < Q
  coarse : lam*T ≤ G
  fine : 4*G ≤ n
  size : (n:ℝ)/G ≤ Q
  h0 : 0 < h
  hh : h ≤ 1/4
  hle : h ≤ (n:ℝ)/G^2*(Q:ℝ)^2
  width : 64 ≤ h*Q
  one : 1 ≤ h*√((Q:ℝ)/((n:ℝ)/G))
  high : (n:ℝ)/G^2*(Q:ℝ)^2 ≤ 2*(√((n:ℝ)/G)*√(Q:ℝ))
  sum : 28*(√((n:ℝ)/G)/G)*(√(Q:ℝ)*Q*Q) ≤ 224*l^6
  height : 64*lam ≤ √((n:ℝ)/G)*√(Q:ℝ)
  height' : √((n:ℝ)/G)*√(Q:ℝ) ≤ 4*T
  balance : √((n:ℝ)/G)*√(Q:ℝ)*T^2 = (n:ℝ)/G*(Q*√(T*G/Q))
  order : gridOrder n G ≤ 2*l*√(T*G/Q)
  time : lam*T ≤ √(T*G/Q)
  cells : l*((G:ℝ)^2/(n*Q)) ≤ √(T*G/Q)
  near : M/T ≤ 1/2
  bad : 1024*(G:ℝ)/(h^2*Q) + 128*((n:ℝ)/G)*(M/T)*G/h^2 + 128*((n:ℝ)/G)/h^2 ≤ θ*G

/-- The count of bad cells, in terms of a bound for 1/h². -/
theorem bad_bound {ν T G Q h q C Y θ M : ℝ} (hν0 : 0 < ν) (hT' : 0 < T) (hQ' : 0 < Q) (hh0 : 0 < h)
    (hq : 0 < q) (hY : 0 < Y) (hM : 0 ≤ M) (hG0 : 0 ≤ G) (hC : 0 < C^4)
    (hinv : 1/h^2 ≤ 16 + q/(C^4*ν)) (hinv' : 16 + q/(C^4*ν) ≤ 17*(q/ν)) (hqQ : q ≤ Q)
    (hqT : q ≤ T) (hνY : Y ≤ ν) (hνT : Y*ν ≤ T) (h5 : T ≤ G)
    (hY5 : 17408+2048*(M+1) ≤ θ/2*Y) (hMθ : 256*(M+1) ≤ θ*C^4) :
    1024*G/(h^2*Q) + 128*ν*(M/T)*G/h^2 + 128*ν/h^2 ≤ θ*G := by
  have h1 : (1/h^2)/Q ≤ 17/ν := by
    rw [div_le_iff₀ hQ']
    refine (hinv.trans hinv').trans ?_
    calc 17*(q/ν) ≤ 17*(Q/ν) := by gcongr
      _ = _ := by ring
  have h2 : ν/T*(1/h^2) ≤ 16*(ν/T) + 1/C^4 := by
    calc _ ≤ ν/T*(16 + q/(C^4*ν)) := by gcongr
      _ = 16*(ν/T) + (q/T)/C^4 := by field_simp
      _ ≤ _ := by
        have : q/T ≤ 1 := (div_le_one hT').mpr hqT
        gcongr
  have h3 : 1/ν ≤ 1/Y := by gcongr
  have h4 : ν/T ≤ 1/Y := by
    rw [div_le_div_iff₀ hT' hY]; linarith
  have h6 : (17408+2048*(M+1))*(1/Y) ≤ θ/2 := by
    rw [mul_one_div,div_le_iff₀ hY]; exact hY5
  have h7 : 128*(M+1)*(1/C^4) ≤ θ/2 := by
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    linarith
  have e1 : 1024*G/(h^2*Q) = 1024*((1/h^2)/Q)*G := by field_simp
  have e2 : 128*ν*(M/T)*G/h^2 = 128*M*(ν/T*(1/h^2))*G := by field_simp
  have e3 : 128*ν/h^2 ≤ 128*(ν/T*(1/h^2))*G := by
    calc 128*ν/h^2 = 128*(ν/T*(1/h^2))*T := by field_simp
      _ ≤ _ := by gcongr
  have h8 : 1024*((1/h^2)/Q) + 128*(M+1)*(ν/T*(1/h^2)) ≤ θ := by
    calc _ ≤ 1024*(17/ν) + 128*(M+1)*(16*(ν/T)+1/C^4) := by gcongr
      _ = 17408*(1/ν) + 2048*(M+1)*(ν/T) + 128*(M+1)*(1/C^4) := by ring
      _ ≤ 17408*(1/Y) + 2048*(M+1)*(1/Y) + 128*(M+1)*(1/C^4) := by gcongr
      _ = (17408+2048*(M+1))*(1/Y) + 128*(M+1)*(1/C^4) := by ring
      _ ≤ _ := by linarith
  calc _ ≤ 1024*((1/h^2)/Q)*G + 128*M*(ν/T*(1/h^2))*G + 128*(ν/T*(1/h^2))*G := by
        rw [e1,e2]; gcongr
    _ = (1024*((1/h^2)/Q) + 128*(M+1)*(ν/T*(1/h^2)))*G := by ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1000000 in
theorem fine_scale {l lam M θ : ℝ} (hl : 6 ≤ l) (hlam : 1 ≤ lam) (hM : 0 ≤ M) (hθ : 0 < θ)
    (hMθ : 256*(M+1) ≤ θ*l^8) : ∃ N : ℝ, ∀ (n G : ℕ) (T : ℝ), N ≤ T → (n:ℝ) = T^3 →
      T^9 ≤ (G:ℝ)^4 → (G:ℝ)^3 ≤ T^8 → ∃ Q h, FineScale n G Q T h l lam M θ := by
  let Y := 5000 + 4*l^8 + (2*l^2*lam^2)^5 + 4096*lam^2 + 2*M + (17408+2048*(M+1))*2/θ
  have p1 : 0 < l^8 := by positivity
  have p2 : 0 < (2*l^2*lam^2)^5 := by positivity
  have p3 : 0 < 4096*lam^2 := by positivity
  have p4 : 0 < (17408+2048*(M+1))*2/θ := by positivity
  have hY0 : 5000 ≤ Y := by unfold Y; linarith
  have hY1 : 4*l^8 ≤ Y := by unfold Y; linarith
  have hY2 : (2*l^2*lam^2)^5 ≤ Y := by unfold Y; linarith
  have hY3 : 4096*lam^2 ≤ Y := by unfold Y; linarith
  have hY4 : 2*M ≤ Y := by unfold Y; linarith
  have hY5 : 17408+2048*(M+1) ≤ θ/2*Y := by
    have : (17408+2048*(M+1))*2/θ ≤ Y := by unfold Y; linarith
    rw [div_le_iff₀ hθ] at this; linarith
  clear_value Y
  refine ⟨Y^4,?_⟩
  intro n G T hT hn hG hG'
  have hYY : Y ≤ Y^4 := by
    calc Y = Y^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hTY : Y ≤ T := hYY.trans hT
  have hT' : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have hn1 : 0 < n := by exact_mod_cast hn0
  have hGp : (0:ℝ) < G := by
    rcases (Nat.cast_nonneg (α := ℝ) G).eq_or_lt with h|h
    · rw [← h] at hG
      have : 0 < T^9 := by positivity
      norm_num at hG; linarith
    · exact h
  have hG0 : 0 < G := by exact_mod_cast hGp
  -- the two consequences of the range of G
  have hb : Y*T^2 ≤ G := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hGp.le (le_trans ?_ hG)
    calc (Y*T^2)^4 = Y^4*T^8 := by ring
      _ ≤ T*T^8 := by gcongr
      _ = _ := by ring
  have ha : Y*G ≤ T^3 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    calc (Y*G)^3 = Y^3*(G:ℝ)^3 := by ring
      _ ≤ Y^4*T^8 := by
        gcongr
        · linarith
        · norm_num
      _ ≤ T*T^8 := by gcongr
      _ = _ := by ring
  have hTG : T ≤ G := by
    refine (le_self_pow₀ hT1 two_ne_zero).trans (le_trans ?_ hb)
    exact le_mul_of_one_le_left (by positivity) (by linarith only [hY0])
  have hq := criticalSize_pos hn1 hG0
  have hq5 := criticalSize_pow (n := n) (G := G)
  have hJsq := gridOrder_sq hn1 hG0 hT' hn
  have hdrift := critical_drift hn1 hG0
  set q := criticalSize n G with hqd
  set ν := (n:ℝ)/G with hν
  have hν0 : 0 < ν := by positivity
  have hνY : Y ≤ ν := by rw [hν,le_div_iff₀ hGp,hn]; exact ha
  have hνT : Y*ν ≤ T := by
    rw [hν,hn,mul_div_assoc',div_le_iff₀ hGp]
    calc Y*T^3 = T*(Y*T^2) := by ring
      _ ≤ _ := by gcongr
  have hG3 : (G:ℝ)^3 = q^5*T^3 := by rw [hq5,← hn]; field_simp
  have hqT : q ≤ T := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) hT'.le ?_
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < T^3)
    rw [← hG3]
    exact hG'.trans_eq (by ring)
  have hνq : ν ≤ q := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) hq.le ?_
    rw [hq5,hν,div_pow,div_le_div_iff₀ (by positivity) hn0,hn]
    calc (T^3)^5*T^3 = (T^9)^2 := by ring
      _ ≤ ((G:ℝ)^4)^2 := by gcongr
      _ = _ := by ring
  have hqY : Y ≤ q := hνY.trans hνq
  let C := l^2
  have hC : 36 ≤ C := by 
    calc (36:ℝ) = 6^2 := by norm_num
      _ ≤ _ := by unfold C; gcongr
  have hCq : 1 ≤ C*q := one_le_mul_of_one_le_of_one_le (by linarith only [hC])
      (by linarith only [hY0,hqY])
  let Q := ⌈C*q⌉₊
  have hQ1 : C*q ≤ Q := Nat.le_ceil _
  have hQ2 : (Q:ℝ) ≤ 2*(C*q) := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ C*q by positivity)).le
    change (Q:ℝ) ≤ _ at this; linarith
  have hQ' : (0:ℝ) < Q := by linarith
  have hQ0 : 0 < Q := by exact_mod_cast hQ'
  have hqQ : q ≤ Q := (le_mul_of_one_le_left hq.le (by linarith only [hC])).trans hQ1
  have hs2 : √ν^2 = ν := sq_sqrt hν0.le
  have hs0 : 0 < √ν := by positivity
  have hr0 : 0 < √q := by positivity
  have hrr : √q^2 = q := sq_sqrt hq.le
  have hR0 : 0 < √(Q:ℝ) := by positivity
  have hRR : √(Q:ℝ)^2 = Q := sq_sqrt hQ'.le
  have hl0 : 0 < l := by linarith
  have hsQ : (√ν*√(Q:ℝ))^2 = ν*Q := by rw [mul_pow,hs2,hRR]
  let h₁ := (n:ℝ)/G^2*(Q:ℝ)^2
  have hrho : (n:ℝ)/G^2*q^2*√q = √ν := by
    have e : (n:ℝ)/G^2 = √ν^2/G := by rw [hs2,hν]; field_simp
    rw [e]
    calc √ν^2/G*q^2*√q = √ν*(√ν/G*(√q*q*q)) := by ring
      _ = √ν := by rw [hdrift,mul_one]
  have hrho2 : ((n:ℝ)/G^2*q^2)^2*q = ν := by
    calc _ = ((n:ℝ)/G^2*q^2*√q)^2 := by rw [mul_pow _ (√q),hrr]
      _ = ν := by rw [hrho,hs2]
  have hh1 : C^2*((n:ℝ)/G^2*q^2) ≤ h₁ := by
    calc _ = (n:ℝ)/G^2*(C*q)^2 := by ring
      _ ≤ _ := by unfold h₁; gcongr
  have hh1' : h₁ ≤ 4*C^2*((n:ℝ)/G^2*q^2) := by
    calc h₁ ≤ (n:ℝ)/G^2*(2*(C*q))^2 := by unfold h₁; gcongr
      _ = _ := by ring
  have hh10 : 0 < h₁ := by unfold h₁; positivity
  have hh1s : C^4*ν ≤ h₁^2*q := by
    calc C^4*ν = (C^2*((n:ℝ)/G^2*q^2))^2*q := by rw [← hrho2]; ring
      _ ≤ _ := by gcongr
  let h := min h₁ (1/4)
  have hh0 : 0 < h := by unfold h; positivity
  have hC4 : 1 ≤ C^4 := one_le_pow₀ (by linarith)
  have hC40 : 0 < C^4 := by linarith
  have hinv : 1/h^2 ≤ 16 + q/(C^4*ν) := by
    have t : 0 ≤ q/(C^4*ν) := by positivity
    rcases min_choice h₁ (1/4) with e|e
    · have : 1/h^2 ≤ q/(C^4*ν) := by
        unfold h
        rw [e,div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith
    · unfold h
      rw [e]; norm_num; exact t
  have hinv' : 16 + q/(C^4*ν) ≤ 17*(q/ν) := by
    have h1 : 1 ≤ q/ν := (one_le_div hν0).mpr hνq
    have h2 : q/(C^4*ν) ≤ q/ν := by
      gcongr
      exact le_mul_of_one_le_left hν0.le hC4
    linarith
  have hQν : 1 ≤ h^2*(Q/ν) := by
    have h1 : 1/h^2 ≤ Q/ν := by
      refine (hinv.trans hinv').trans ?_
      calc 17*(q/ν) ≤ C*(q/ν) := by gcongr; linarith
        _ = C*q/ν := by ring
        _ ≤ _ := by gcongr
    rwa [div_le_iff₀ (by positivity),mul_comm] at h1
  have hJ0 := gridOrder_nonneg (n := n) (G := G)
  refine ⟨Q,h,hQ0,?_,?_,hνq.trans hqQ,hh0,min_le_right _ _,min_le_left _ _,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_⟩
  · -- coarse
    have h1 : lam ≤ Y := by nlinarith only [hlam,hY3]
    calc lam*T ≤ Y*T := by gcongr
      _ ≤ Y*T^2 := by gcongr; exact le_self_pow₀ hT1 two_ne_zero
      _ ≤ _ := hb
  · have : (4:ℝ)*G ≤ n := by
      rw [hn]; refine le_trans ?_ ha
      gcongr; linarith
    exact_mod_cast this
  · -- width
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    have h1 : (5000:ℝ) ≤ Q := by linarith
    have h2 : 5000 ≤ ν := by linarith
    calc (64:ℝ)^2 ≤ 1*(ν*Q) := by nlinarith only [h1,h2]
      _ ≤ h^2*(Q/ν)*(ν*Q) := by gcongr
      _ = _ := by field_simp
  · -- one
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [mul_pow,sq_sqrt (by positivity),one_pow]
    exact hQν
  · -- high
    have h1 : 2*C^2 ≤ √q := by
      apply le_sqrt_of_sq_le
      calc (2*C^2)^2 = 4*l^8 := by unfold C; ring
        _ ≤ _ := hY1.trans hqY
    have h2 : (n:ℝ)/G^2*q^2 = √ν/√q := by rw [← hrho]; field_simp
    refine hh1'.trans ?_
    rw [h2]
    have h3 : 4*C^2*(√ν/√q) ≤ 2*√ν := by
      rw [mul_div_assoc',div_le_iff₀ hr0]
      calc 4*C^2*√ν = 2*√ν*(2*C^2) := by ring
        _ ≤ _ := by gcongr
    have h4 : 1 ≤ √(Q:ℝ) := one_le_sqrt.mpr (by linarith)
    nlinarith only [h3,h4,hs0]
  · -- sum
    have h1 : √(Q:ℝ) ≤ 2*C*√q := by
      rw [sqrt_le_left (by positivity),mul_pow,hrr]
      nlinarith only [hQ2,hCq,hC,mul_pos hq (show 0 < C by linarith only [hC])]
    calc 28*(√ν/G)*(√(Q:ℝ)*Q*Q) ≤ 28*(√ν/G)*((2*C*√q)*(2*(C*q))*(2*(C*q))) := by gcongr
      _ = 224*C^3*(√ν/G*(√q*q*q)) := by ring
      _ = 224*C^3 := by rw [hdrift,mul_one]
      _ ≤ _ := by unfold C; exact le_of_eq (by ring)
  · -- height
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [hsQ]
    calc (64*lam)^2 = 1*(4096*lam^2) := by ring
      _ ≤ ν*Q := by gcongr <;> linarith
  · -- height'
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [hsQ]
    have h1 : C ≤ Y := by
      have : C ≤ l^8 := by unfold C; exact pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    calc ν*Q ≤ ν*(2*(C*q)) := by gcongr
      _ = 2*(C*ν)*q := by ring
      _ ≤ 2*(Y*ν)*T := by gcongr
      _ ≤ 2*T*T := by gcongr
      _ ≤ (4*T)^2 := by
        have := mul_pos hT' hT'
        linarith only [this,show (4*T)^2 = 16*(T*T) by ring]
  · -- balance
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow,hsQ,mul_pow,mul_pow,sq_sqrt (by positivity : 0 ≤ T*G/Q),hν,hn]
    field_simp
  · -- order
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [mul_pow,sq_sqrt (by positivity)]
    have h1 : gridOrder n G^2 = T*G/q := by rw [← hJsq]; field_simp
    rw [h1]
    calc T*G/q = 2*C*(T*G/(2*(C*q))) := by field_simp
      _ ≤ 2*C*(T*G/Q) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ C*(T*G/Q) := by positivity
        have e : (2*l)^2*(T*G/Q) = 4*(C*(T*G/Q)) := by unfold C; ring
        rw [e]; linarith
  · -- time
    apply le_sqrt_of_sq_le
    rw [le_div_iff₀ hQ']
    have h1 : 2*C*lam^2*(T*q) ≤ G := by
      refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) hGp.le ?_
      have h2 : Y*T ≤ G := by
        refine le_trans ?_ hb
        gcongr; exact le_self_pow₀ hT1 two_ne_zero
      calc (2*C*lam^2*(T*q))^5 = (2*C*lam^2)^5*T^2*(q^5*T^3) := by ring
        _ ≤ Y*T^2*(q^5*T^3) := by gcongr
        _ ≤ Y^2*T^2*(q^5*T^3) := by gcongr; exact le_self_pow₀ (by linarith only [hY0]) two_ne_zero
        _ = (Y*T)^2*(G:ℝ)^3 := by rw [hG3]; ring
        _ ≤ (G:ℝ)^2*(G:ℝ)^3 := by gcongr
        _ = _ := by ring
    calc (lam*T)^2*Q ≤ (lam*T)^2*(2*(C*q)) := by gcongr
      _ = T*(2*C*lam^2*(T*q)) := by ring
      _ ≤ _ := by gcongr
  · -- cells
    apply le_sqrt_of_sq_le
    have h1 : (G:ℝ)^3 ≤ T^7*q := by
      refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < T^3)
      calc ((G:ℝ)^3)^5*T^3 = ((G:ℝ)^3)^4*((G:ℝ)^3*T^3) := by ring
        _ ≤ (T^8)^4*((G:ℝ)^3*T^3) := by gcongr
        _ = _ := by rw [hG3]; ring
    rw [mul_pow,div_pow,mul_pow,hn,mul_div_assoc',div_le_div_iff₀ (by positivity) hQ']
    calc l^2*((G:ℝ)^2)^2*Q = C*(G:ℝ)^3*(G*Q) := by unfold C; ring
      _ ≤ C*(T^7*q)*(G*Q) := by gcongr
      _ = T^7*(C*q)*(G*Q) := by ring
      _ ≤ T^7*Q*(G*Q) := by gcongr
      _ = _ := by ring
  · -- near
    rw [div_le_iff₀ hT']; linarith
  · exact bad_bound hν0 hT' hQ' hh0 hq (by linarith) hM (by positivity) hC40 hinv hinv' hqQ hqT hνY
      hνT hTG hY5
      (by rw [show C^4 = l^8 by unfold C; ring]; linarith)

end OracleCount.GridFine
