module

public import GridMiddle.Rounded

open Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

/-- Unit of slack for both the dyadic count and the probability budgets. -/
def gapLog (n G : ℕ) := (2*log n-log G)/5

theorem gap_lower {n G : ℕ} (hn : 1 ≤ log n) (hg : 0 < G) (room : Room n G) :
    21/5*log (log n) ≤ gapLog n G := by
  have h := log_le_log (by positivity) room.2
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at h
  push_cast at h
  unfold gapLog
  linarith

theorem budget_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, 0 < G → Room n G →
      log ((⌈9*log n/a⌉₊:ℝ)+1) ≤ 24/100*gapLog n G := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp ht).eventually_ge_atTop (125*log (9/a+2))]
    with n hn h G hg room
  have hh : 125*log (9/a+2) ≤ log (log n) := h
  have h1 : (⌈9*log n/a⌉₊:ℝ)+1 ≤ (9/a+2)*log n := by
    have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 9*log n/a)
    rw [add_mul,div_mul_eq_mul_div]
    linarith
  refine (log_le_log (by positivity) h1).trans ?_
  rw [log_mul (by positivity) (by positivity)]
  linarith [gap_lower hn hg room]

structure Fees (n G : ℕ) (C q M κ ε : ℝ) : Prop where
  hc : 0 < C
  hm : 0 ≤ M
  hk : 0 < κ
  he : 0 < ε
  c : log C ≤ gapLog n G/10000
  m : log (M+1) ≤ gapLog n G/10000
  cost : -(gapLog n G/10000) ≤ log κ + log ε
  p : log ((logBudget n:ℝ)+1) ≤ 24/100*gapLog n G
  k : log ((trialBudget q n:ℝ)+1) ≤ 24/100*gapLog n G

local macro "logs" : tactic => `(tactic|
  simp (disch := positivity) only [log_mul, log_div, log_pow, log_sqrt, log_exp,
    log_one, Nat.cast_ofNat])

set_option maxHeartbeats 2500000 in
theorem band_cost {n G Q : ℕ} {T H K L C q M κ ε : ℝ} (b : BandData)
    (f : Frame n G Q T H K L) (fees : Fees n G C q M κ ε)
    (hj : 0 < b.J) (r : Rounded n G Q b.J b.D) :
    (charge C q n G Q H b:ℝ) * (M*(√(T*G/b.J)+1)) ≤
      κ*(Q*√(T*G/Q))*(ε/2)/exp (gapLog n G/1000) := by
  obtain ⟨hn,hg,hq,ht,hh,hk,hl,large,low,up,cube,win,win',rad,ks,ls⟩ := f
  obtain ⟨hc,hm,hκ,he,c,m,cost,p,k⟩ := fees
  obtain ⟨jd,jq,top,hd⟩ := r
  have eg : gapLog n G = (2*log n-log G)/5 := rfl
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have h4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have h6 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)
  have hd0 := log_nonneg (show (1:ℝ) ≤ b.D by exact_mod_cast hd)
  let z := 4*(6*(4*H)+1)*C*√(b.D:ℝ)/√((n:ℝ)/G)
  have hz : 0 < z := by unfold z; positivity
  have hhit : (hitBudget C n G (min G b.D) (4*H):ℝ) ≤ z+2 := by
    unfold hitBudget
    push_cast
    have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*(6*(4*H)+1)*C*√((min G b.D:ℕ):ℝ)/√((n:ℝ)/G))
    have hv : 4*(6*(4*H)+1)*C*√((min G b.D:ℕ):ℝ)/√((n:ℝ)/G) ≤ z := by
      unfold z; gcongr; exact min_le_right _ _
    push_cast at hu hv
    linarith
  have hsum := log_sum_bound (by positivity : 0 < 6*(4*H)) (by norm_num : (0:ℝ)<1)
    (t := log H+10) (by logs; linarith) (by rw [log_one]; linarith)
  have hz' : log (z+2) ≤ (log Q + log b.D)/2+gapLog n G/10000+20 :=
    (log_sum_bound hz (by norm_num) (t := (log Q + log b.D)/2+gapLog n G/10000+19)
      (by unfold z; logs; linarith) (by linarith)).trans (by linarith)
  let a := 2*(((logBudget n:ℝ)+1)*(z+2))
  let d := ((trialBudget q n:ℝ)+1)*(2*Q)
  have ha : 0 < a := by unfold a; positivity
  have hd' : 0 < d := by unfold d; positivity
  have hrun := log_sum_bound ha hd' (t := (log Q+log b.J)/2-4*gapLog n G/1000)
    (by unfold a; logs; linarith) (by unfold d; logs; linarith)
  have hvisit := log_sum_bound (by positivity : 0 < √(T*G/b.J)) (by norm_num : (0:ℝ)<1)
    (t := (log T+log G-log b.J)/2) (by logs; linarith) (by rw [log_one]; linarith)
  have hb : (charge C q n G Q H b:ℝ) ≤ 2*(a+d) := by
    unfold charge runBudget a d
    push_cast
    gcongr
    linarith
  refine le_trans (mul_le_mul hb (mul_le_mul_of_nonneg_right
    (show M ≤ M+1 by linarith) (by positivity)) (by positivity) (by positivity)) ?_
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  logs
  linarith

end OracleCount.GridMiddle
