module

public import GridMiddle.BandSum

/-! Logarithmic coordinates for the deterministic cover. All logarithms
are natural, so the estimates include the constants and integer rounding. -/
open Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

local macro "logs" : tactic => `(tactic|
  simp (disch := positivity) only [log_mul, log_div, log_pow, log_sqrt, log_exp,
    log_one, Nat.cast_ofNat])

theorem log_round {a : ℝ} (ha : 0 < a) (h : 0 ≤ log a) :
    log a ≤ log ⌈a⌉₊ ∧ log ⌈a⌉₊ ≤ log a + log 2 := by
  have h1 := (log_le_log_iff (by norm_num : (0:ℝ)<1) ha).mp (by rwa [log_one])
  have hc : a ≤ (⌈a⌉₊:ℝ) := Nat.le_ceil _
  refine ⟨log_le_log ha hc,?_⟩
  rw [← log_mul ha.ne' (by norm_num)]
  exact log_le_log (ha.trans_le hc) (by linarith [Nat.ceil_lt_add_one ha.le])

structure Frame (n G Q : ℕ) (T H K L : ℝ) : Prop where
  hn : 0 < n
  hg : 0 < G
  hq : 0 < Q
  ht : 0 < T
  hh : 0 < H
  hk : 0 < K
  hl : 0 < L
  large : 100000000 ≤ log n
  lower : 3*log n ≤ 4*log G
  upper : 500000000 ≤ 2*log n-log G
  cube : 3*log T = log n
  win : (3*log G-log n)/5 ≤ log Q
  win' : log Q ≤ (3*log G-log n)/5 + 20
  rad : 2*log H = log n-log G+log Q
  smallK : log K ≤ log n/100000
  smallL : log L ≤ log n/100000

variable {n G Q : ℕ} {T H K L R : ℝ}

theorem frame_of_grid (hn : 0 < n) (hg : 0 < G) (hk : 0 < K) (hl : 0 < L)
    (h : 100000000 ≤ log n) (lo : n^3 ≤ G^4) (up : 500000000 ≤ 2*log n-log G)
    (ks : log K ≤ log n/100000) (ls : log L ≤ log n/100000) :
    let Q := window n G 32
    Frame n G Q ((n:ℝ)^(1/3:ℝ)) (√((n:ℝ)/G)*√(Q:ℝ)) K L := by
  intro Q
  have low := log_le_log (by positivity : (0:ℝ)<(n:ℝ)^3)
    (show (n:ℝ)^3 ≤ (G:ℝ)^4 by exact_mod_cast lo)
  simp only [log_pow,Nat.cast_ofNat] at low
  have hc : 0 < criticalSize n G := by unfold criticalSize; positivity
  have eq : log ((32:ℝ)^2*criticalSize n G) = 10*log 2+(3*log G-log n)/5 := by
    unfold criticalSize
    rw [show (32:ℝ) = 2^5 by norm_num,log_mul (by positivity) (by positivity),
      log_rpow (by positivity)]
    logs
    ring
  have h2 := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h2' := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hQ : 0 < Q := Nat.lt_ceil.mpr (by push_cast; positivity)
  have hw := log_round (by positivity : 0 < (32:ℝ)^2*criticalSize n G) (by rw [eq]; linarith)
  change _ ≤ log Q ∧ log Q ≤ _ at hw
  rw [eq] at hw
  refine ⟨hn,hg,hQ,by positivity,by positivity,hk,hl,h,low,up,?_,by linarith [hw.1],
    by linarith [hw.2],?_,ks,ls⟩
  · rw [log_rpow (by positivity)]; ring
  · logs; ring

theorem Frame.strip_bound (f : Frame n G Q T H K L) :
    0 ≤ log (strip n G Q) + log Q - log H + 4 := by
  obtain ⟨hn,hg,hq,ht,hh,hk,hl,large,low,up,cube,win,win',rad,ks,ls⟩ := f
  have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  unfold strip
  rcases min_choice ((n:ℝ)/G^2*(Q:ℝ)^2) (1/4) with h|h <;> rw [h] <;>
    simp (disch := positivity) only [log_div, log_mul, log_pow, log_one, Nat.cast_ofNat] <;> linarith

theorem Frame.cuts (f : Frame n G Q T H K L) : L/T ≤ 1/2 ∧ 64 ≤ strip n G Q*Q := by
  have s := f.strip_bound
  obtain ⟨hn,hg,hq,ht,hh,hk,hl,large,low,up,cube,win,win',rad,ks,ls⟩ := f
  have hs : 0 < strip n G Q := by unfold strip; positivity
  constructor
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    logs
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    logs
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<64)]

structure LevelScale (n G Q : ℕ) (H R v : ℝ) : Prop where
  hr : 0 < R
  hv : 0 < v
  lower : 3*((2*log n-log G)/5)-100 ≤ log G-2*log R
  upper : log G-2*log R ≤ 6668*log n/10000
  sparse : log G-2*log R ≤ 2*log n-log G+14
  width : log v ≤ log G-2*log R-log n-log H+100

theorem level_of_cut (f : Frame n G Q T H K L) (hr : 0 < R)
    (sparse : 1 ≤ 8*((n:ℝ)/G)*R) (hr' : R ≤ 4/strip n G Q) (cut : 16*T < K*((n:ℝ)/G)*(2*R)^2) :
    LevelScale n G Q H R (64/(((n:ℝ)/G)*R^2*(strip n G Q*Q))) := by
  have s := f.strip_bound
  obtain ⟨hn,hg,hq,ht,hh,hk,hl,large,low,up,cube,win,win',rad,ks,ls⟩ := f
  have hs : 0 < strip n G Q := by unfold strip; positivity
  have a := log_le_log hr hr'
  have b := log_le_log (by positivity : 0 < 16*T) cut.le
  have c := log_nonneg (by norm_num : (1:ℝ) ≤ 16)
  have d := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have g := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<64)
  have z := log_le_log (by norm_num : (0:ℝ)<1) sparse
  simp (disch := positivity) only [log_mul,log_div,log_one] at z
  have z8 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  simp (disch := positivity) only [log_mul, log_div, log_pow, Nat.cast_ofNat] at a b
  refine ⟨hr,by positivity,by linarith,by linarith,by linarith,?_⟩
  logs
  linarith

end OracleCount.GridMiddle
