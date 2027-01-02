module

public import GridMiddle.LogScale

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

theorem log_sum_bound {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : log a ≤ t) (h' : log b ≤ t) : log (a+b) ≤ t+1 := by
  have x := (log_le_iff_le_exp ha).mp h
  have y := (log_le_iff_le_exp hb).mp h'
  refine (log_le_log (by positivity : 0 < a+b) (show a+b ≤ 2*exp t by linarith)).trans ?_
  rw [log_mul (by norm_num) (by positivity),log_exp]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

structure Rounded (n G Q J D : ℕ) : Prop where
  jd : log D + 49/100*((2*log n-log G)/5) ≤ log J
  jq : log Q + 49/100*((2*log n-log G)/5) ≤ log J
  top : log J ≤ log G
  dp : 0 < D

local macro "logs" : tactic => `(tactic|
  simp (disch := positivity) only [log_mul, log_div, log_pow, log_sqrt, log_exp,
    log_one, Nat.cast_ofNat])

set_option maxHeartbeats 3000000 in
theorem make_block {n G Q : ℕ} {T H K L R v : ℝ} (f : Frame n G Q T H K L)
    (r : LevelScale n G Q H R v) :
    ∃ J D A, BandScale n G Q J D R A H (L/T) v ∧ 4*G ≤ n*J ∧ Rounded n G Q J D := by
  obtain ⟨hn,hg,hq,ht,hh,hk,hl,large,low,up,cube,win,win',rad,ks,ls⟩ := f
  obtain ⟨hr,hv,yl,yu,ys,vw⟩ := r
  let x := (2*log n-log G)/5
  let y := log G-2*log R
  let A := exp (max (5/2*x+100) (y-x+300))
  have ha : 0 < A := exp_pos _
  have ea : log A = max (5/2*x+100) (y-x+300) := log_exp _
  have am : 5/2*x+100 ≤ log A := (le_max_left _ _).trans ea.ge
  have av : y-x+300 ≤ log A := (le_max_right _ _).trans ea.ge
  have ax : 100000000 ≤ x := by unfold x; linarith
  have bx : x ≤ 223/1000*log n := by unfold x; linarith
  have ay : log A + 99/200*x ≤ y := by
    rw [ea,← le_sub_iff_add_le]
    apply max_le <;> simp only [x,y] <;> linarith
  have ab : 2*log A + log n/50 ≤ log n+log H := by
    rw [ea]
    rcases max_choice (5/2*x+100) (y-x+300) with h|h <;>
      rw [h] <;> simp only [x,y] <;> linarith
  dsimp only [x,y] at am av ax bx ay
  let J := ⌈A*exp (491/1000*((2*log n-log G)/5))*G/n⌉₊
  let D := ⌈2*A*G/n⌉₊
  have hj : 0 < J := Nat.lt_ceil.mpr (by push_cast; positivity)
  have hd : 0 < D := Nat.lt_ceil.mpr (by push_cast; positivity)
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have h20 := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h3 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  have h4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have h16 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)
  have h160 := log_nonneg (by norm_num : (1:ℝ) ≤ 16)
  have h128 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<128)
  have j := log_round (by positivity : 0 < A*exp (491/1000*((2*log n-log G)/5))*G/n) (by logs; linarith)
  have d := log_round (by positivity : 0 < 2*A*G/n) (by logs; linarith)
  change _ ≤ log J ∧ log J ≤ _ at j
  change _ ≤ log D ∧ log D ≤ _ at d
  simp (disch := positivity) only [log_mul,log_div,log_exp] at j d
  obtain ⟨jl,ju⟩ := j
  obtain ⟨dl,du⟩ := d
  have cost := log_sum_bound (by positivity : 0 < v+L/T) (by positivity : 0 < (J:ℝ)/G)
    (t := -log n/4+1) (log_sum_bound hv (by positivity) (by linarith) (by logs; linarith))
    (by logs; linarith)
  have gap := log_sum_bound (by positivity : 0 < 2*((J:ℝ)/G)) hv
    (t := log G-2*log R-log n-10) (by logs; linarith) (by linarith)
  refine ⟨J,D,A,⟨hj,ha,?_,?_,Nat.le_ceil _,?_,?_,hv.le,?_,?_,?_,?_⟩,?_,?_⟩
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    logs; linarith
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    logs; linarith
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    logs; linarith
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    logs; linarith
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    logs; linarith
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    logs; linarith
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    logs
    rcases max_choice (5/2*x+100) (y-x+300) with h|h <;> rw [h] at ea <;>
      simp only [x,y] at ea <;> linarith
  · apply (log_lt_log_iff (by positivity) (by positivity)).mp
    logs; linarith
  · have hm : 4*(G:ℝ) ≤ n*(J:ℝ) := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      logs; linarith
    exact_mod_cast hm
  · exact ⟨by linarith,by linarith,by linarith,hd⟩

end OracleCount.GridMiddle
