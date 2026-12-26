module

public import GridCounts.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Window estimates without the deterministic bad-cell budget of GridFine.FineScale.
The upper grid restriction is used to make the expected mass νq grow, even when
the mass ν of an individual cell tends to zero. -/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

/-- The current sufficient separation from the quadratic scale. -/
def Room (n G : ℕ) : Prop :=
  G ≤ n^2 ∧ (log n)^21*(G:ℝ) ≤ (n:ℝ)^2

open Filter

theorem room_of_power {α : ℝ} (ha : α < 2) :
    ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (G:ℝ) ≤ (n:ℝ)^α → Room n G := by
  have hp : 0 < (2-α)/21 := by linarith
  have h := (isLittleO_log_rpow_atTop hp).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 1]
    with n hn hn1 G hg
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have h0 : (0:ℝ) < n := by positivity
  simp only [norm_eq_abs,abs_of_nonneg (log_nonneg h1),
    abs_of_nonneg (rpow_nonneg h0.le _),one_mul] at hn
  constructor
  · have hs := hg.trans (rpow_le_rpow_of_exponent_le h1 ha.le)
    norm_num at hs
    exact_mod_cast hs
  · calc (log n)^21*(G:ℝ) ≤ ((n:ℝ)^((2-α)/21:ℝ))^21*(n:ℝ)^α := by
           have := log_nonneg h1
           gcongr
         _ = _ := by
           rw [← rpow_mul_natCast h0.le,← rpow_add h0]
           norm_num

theorem room_old : ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, G^10 ≤ n^19 → Room n G := by
  filter_upwards [room_of_power (by norm_num : (19/10:ℝ)<2)] with n h G hg
  apply h
  apply le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity)
  rw [← rpow_mul_natCast (by positivity)]
  norm_num
  exact_mod_cast hg

def window (n G : ℕ) (l : ℝ) : ℕ := ⌈l^2 * criticalSize n G⌉₊

def strip (n G Q : ℕ) : ℝ := min ((n:ℝ)/G^2*(Q:ℝ)^2) (1/4)

structure Scale (n G Q : ℕ) (T h l lam : ℝ) : Prop where
  pos : 0 < Q
  coarse : lam*T ≤ G
  mass : 4*G ≤ n*Q
  h0 : 0 < h
  hh : h ≤ 1/4
  hle : h ≤ (n:ℝ)/G^2*(Q:ℝ)^2
  width : 64 ≤ h*Q
  one : 1 ≤ h*√((Q:ℝ)/((n:ℝ)/G))
  high : (n:ℝ)/G^2*(Q:ℝ)^2 ≤ 2*(√((n:ℝ)/G)*√(Q:ℝ))
  sum : 28*(√((n:ℝ)/G)/G)*(√(Q:ℝ)*Q*Q) ≤ 224*l^6
  height : 64*lam ≤ √((n:ℝ)/G)*√(Q:ℝ)
  order : gridOrder n G ≤ 2*l*√(T*G/Q)
  time : lam*T ≤ √(T*G/Q)
  sparse : lam*T^2 ≤ G
  growth : (log n)^2 ≤ √((n:ℝ)/G)*√(Q:ℝ)
  mesh : l*((n:ℝ)/G) ≤ √((n:ℝ)/G)*√(Q:ℝ)

set_option maxHeartbeats 1200000 in
theorem middle_scale {l lam : ℝ} (hl : 6 ≤ l) (hlam : 1 ≤ lam) :
    ∃ N : ℝ, ∀ (n G : ℕ) (T : ℝ), N ≤ T → (n:ℝ) = T^3 →
      T^9 ≤ (G:ℝ)^4 → Room n G →
      Scale n G (window n G l) T (strip n G (window n G l)) l lam := by
  let Y := 5000 + 4*l^8 + (2*l^2*lam^2)^5 + 4096*lam^2
  have p1 : 0 < l^8 := by positivity
  have p2 : 0 < (2*l^2*lam^2)^5 := by positivity
  have p3 : 0 < 4096*lam^2 := by positivity
  have hY0 : 5000 ≤ Y := by unfold Y; linarith
  have hY1 : 4*l^8 ≤ Y := by unfold Y; linarith
  have hY2 : (2*l^2*lam^2)^5 ≤ Y := by unfold Y; linarith
  have hY3 : 4096*lam^2 ≤ Y := by unfold Y; linarith
  clear_value Y
  refine ⟨max (Y^4) (exp Y),?_⟩
  intro n G T hN hn hG hG'
  obtain ⟨hT,hexp⟩ := max_le_iff.mp hN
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
  have hq := criticalSize_pos hn1 hG0
  have hq5 := criticalSize_pow (n := n) (G := G)
  have hJsq := gridOrder_sq hn1 hG0 hT' hn
  have hdrift := critical_drift hn1 hG0
  set q := criticalSize n G with hqd
  set ν := (n:ℝ)/G with hν
  have hν0 : 0 < ν := by positivity
  have hG3 : (G:ℝ)^3 = q^5*T^3 := by rw [hq5,← hn]; field_simp
  have hνq : ν ≤ q := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) hq.le ?_
    rw [hq5,hν,div_pow,div_le_div_iff₀ (by positivity) hn0,hn]
    calc (T^3)^5*T^3 = (T^9)^2 := by ring
      _ ≤ ((G:ℝ)^4)^2 := by gcongr
      _ = _ := by ring
  have hlog : Y ≤ log n := by
    rw [le_log_iff_exp_le hn0,hn]
    exact hexp.trans (le_self_pow₀ hT1 (by decide))
  have hlog1 : 1 ≤ log n := by linarith
  have growth : ((log n)^2)^2 ≤ ν*q := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
    have hroom : (log n)^10*(G:ℝ) ≤ (n:ℝ)^2 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hlog1 (by decide : 10 ≤ 21))
        (by positivity)).trans hG'.2
    calc _ = (log n)^20 := by ring
         _ ≤ (n:ℝ)^4/G^2 := by
           rw [le_div_iff₀ (by positivity)]
           convert pow_le_pow_left₀ (by positivity) hroom 2 using 1 <;> ring
         _ = (ν*q)^5 := by rw [mul_pow,hq5,hν]; field_simp
  have hmass : Y^2 ≤ ν*q :=
    (pow_le_pow_left₀ (by linarith) (hlog.trans (le_self_pow₀ hlog1 (by decide : 2 ≠ 0))) 2).trans growth
  have hqY : Y ≤ q := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hq.le ?_
    exact hmass.trans (by rw [sq]; gcongr)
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
  have hMQ : Y ≤ ν*Q := by
    calc Y ≤ Y^2 := le_self_pow₀ (by linarith) two_ne_zero
      _ ≤ ν*q := hmass
      _ ≤ _ := by gcongr
  change Scale n G Q T h l lam
  refine ⟨hQ0,?_,?_,hh0,min_le_right _ _,min_le_left _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · -- coarse
    have h1 : lam ≤ Y := by nlinarith only [hlam,hY3]
    calc lam*T ≤ Y*T := by gcongr
      _ ≤ Y*T^2 := by gcongr; exact le_self_pow₀ hT1 two_ne_zero
      _ ≤ _ := hb
  · have hm : 4 ≤ ν*Q := by linarith
    rw [hν,div_mul_eq_mul_div,le_div_iff₀ hGp] at hm
    exact_mod_cast hm
  · -- width
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    calc (64:ℝ)^2 ≤ 1*(ν*Q) := by linarith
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
      _ ≤ ν*Q := by linarith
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

  · have h1 : lam ≤ Y := by nlinarith only [hlam,hY3]
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg T)).trans hb
  · apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity)
    rw [hsQ]
    exact growth.trans (by gcongr)
  · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [hsQ]
    calc (l*ν)^2 = ν*(C*ν) := by unfold C; ring
         _ ≤ ν*(C*q) := by gcongr
         _ ≤ ν*Q := by gcongr

end OracleCount.GridMiddle
