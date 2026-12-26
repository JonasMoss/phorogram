module
public import GridH1.FewBandRuns

/-! Integer powers of x = n^(1/240) for the largest band. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

structure LargestScale (n G Q : ℕ) (x K R v H : ℝ) : Prop where
  size : (n:ℝ) = x^240
  grid : x^319 ≤ G
  upper : (G:ℝ) ≤ K*x^320
  qpos : 0 < Q
  trials : (Q:ℝ) ≤ x^145
  radius : x^31 ≤ H
  height : H ≤ K*x^32
  eq : H^2 = (n:ℝ)/G*Q
  den : 0 < R
  band : R ≤ x^113
  thick : 0 ≤ v
  thin : v ≤ 1/x^175

variable {n G Q : ℕ} {x K R v H a C L : ℝ}

theorem grow (b : ℝ) {m : ℕ} (hm : 0 < m) : ∀ᶠ x : ℝ in atTop, b < x^m :=
  (tendsto_pow_atTop hm.ne').eventually (eventually_gt_atTop b)

theorem LargestScale.geometry (ha : a ≠ 0) (hc : 0 ≤ C) (hl : 0 < L) :
    ∀ᶠ x : ℝ in atTop, ∀ n G Q K R v H, LargestScale n G Q x K R v H →
      ∀ N, width N ≤ L*(1/x^150) →
      BandGeometry n G N a C R v (|a|/4096*(1/x^150)) (1/x^150) H := by
  let e := |a|/4096
  have ap := abs_pos.mpr ha
  have ep : 0 < e := by unfold e; positivity
  let B := 2*(|a| *(L+(L+1)/8))+e
  filter_upwards [eventually_gt_atTop 1,grow (1/e) (by decide : 0 < 25),
    grow (4*B) (by decide : 0 < 3),grow (2*e*L) (by decide : 0 < 91),
    grow ((C+2*e)*32/|a|) (by decide : 0 < 19),grow (|a|/32) (by decide : 0 < 91)]
    with x hx small sp ch me de n G Q K R v H s N hN
  have xp : 0 < x := by linarith
  have gp := (show 0 < x^319 by positivity).trans_le s.grid
  have rp := s.den
  have vp := s.thick
  have vs : v ≤ e*(1/x^150) := by
    refine s.thin.trans ?_
    field_simp
    linarith only [(div_lt_iff₀ ep).mp small]
  have nu : (n:ℝ)/G ≤ 1/x^79 := by
    rw [s.size]
    calc
      _ ≤ x^240/x^319 := by gcongr; exact s.grid
      _ = _ := by field_simp
  have vh : v+e*(1/x^150) ≤ 2*e*(1/x^150) := by linarith
  have d : (n:ℝ)*(|a| *(1/x^150)^2/32) = |a|/32/x^60 := by
    rw [s.size]; field_simp
  refine ⟨ha,vp,by positivity,?_,?_,?_,?_,?_⟩
  · have up : 2*(|a| *(width N+(width N+1/x^150)/8))+v ≤ B/x^150 := by
      calc
        _ ≤ 2*(|a| *(L*(1/x^150)+(L*(1/x^150)+1/x^150)/8))+e*(1/x^150) := by gcongr
        _ = _ := by unfold B; ring
    have np : 0 < (n:ℝ) := by rw [s.size]; positivity
    refine up.trans_lt ?_
    rw [lt_div_iff₀ (by norm_num : (0:ℝ)<4),lt_div_iff₀ (by positivity)]
    have bp : 0 < B := by unfold B; positivity
    calc
      _ ≤ B/x^150*4*(1/x^79*(x^113)^2) := by gcongr; exact s.band
      _ < 1 := by field_simp; linarith only [sp]
  · exact vh.trans_eq (by unfold e; ring)
  · refine le_trans ?_ s.radius
    rw [s.size]
    calc
      _ ≤ x^240*(2*e*(1/x^150))*(L*(1/x^150)) := by gcongr; exact (width_pos _).le
      _ ≤ _ := by field_simp; linarith only [ch]
  · rw [d]
    have vl : v+e*(1/x^150) ≤ 2*e := vh.trans (mul_le_of_le_one_right (by positivity)
      (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ hx.le) |>.trans (by norm_num)))
    calc
      _ ≤ (C+2*e)*(1/x^79) := by gcongr
      _ ≤ _ := by field_simp; linarith only [(div_lt_iff₀ ap).mp me]
  · rw [d]
    refine le_trans ?_ s.radius
    rw [div_le_iff₀ (by positivity),← pow_add]
    exact de.le

structure BandReady (n G : ℕ) (x : ℝ) (Q : ℕ) (H : ℝ) (q Z τ lam : ℝ) (d : ℕ := 150) : Prop where
  big : 1 < x
  t : 2 ≤ x^80
  grid : 2*x^80 ≤ G
  up : G ≤ n^2
  span : 2*(Q:ℝ)/G ≤ 1/x^d
  small : 1/x^150 < τ
  log : 1+log n ≤ τ*x^115
  deep : Z ≤ n*(1/x^d)
  high : Z ≤ H
  mesh : n*(lam/G) ≤ H
  cell : lam/G ≤ 1/x^d
  trials : (trialBudget q n:ℝ) ≤ x^2

theorem window_ready {d : ℕ} (hd : d ≤ 160) {q Z τ lam : ℝ} (hq : 0 < q) (ht : 0 < τ)
    (hp : 0 < lam) :
    ∀ᶠ x : ℝ in atTop, ∀ (n G Q : ℕ) (H : ℝ), (n:ℝ) = x^240 → x^319 ≤ G → G ≤ n^2 →
      (Q:ℝ) ≤ G * (1/x^174) → x^26 ≤ H →
      BandReady n G x Q H q Z τ lam d := by
  filter_upwards [eventually_gt_atTop 1,grow 2 (by decide : 0 < 80),grow 2 (by decide : 0 < 239),
    grow 2 (by decide : 0 < 14),grow (1/τ) (by decide : 0 < 150),
    grow (241/τ) (by decide : 0 < 114),grow Z (by decide : 0 < 80),grow Z (by decide : 0 < 26),
    grow lam (by decide : 0 < 105),grow lam (by decide : 0 < 159),
    eventually_gt_atTop (2160/q+1)] with x hx t gr span sm lg dp hi mh cl tr n G Q H sz grid up trials radius
  have xp : 0 < x := by linarith
  have gp := (show 0 < x^319 by positivity).trans_le grid
  have wd := one_div_le_one_div_of_le (by positivity : 0 < x^d) (pow_le_pow_right₀ hx.le hd)
  have logn : log n ≤ 240*x := by
    rw [sz,log_pow]; norm_num; linarith [log_le_self xp.le]
  refine ⟨hx,t.le,?_,?_,?_,?_,?_,?_,hi.le.trans radius,?_,?_,?_⟩
  · refine le_trans ?_ grid
    field_simp; exact gr.le
  · exact up
  · calc
      _ ≤ 2*(G*(1/x^174))/G := by gcongr
      _ ≤ 1/x^160 := by field_simp; exact span.le
      _ ≤ _ := wd
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ ht).mp sm]
  · refine le_trans (b := 241*x) (by linarith) ?_
    field_simp; linarith only [(div_lt_iff₀ ht).mp lg]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left wd (Nat.cast_nonneg n))
    rw [sz,show x^240*(1/x^160) = x^80 by field_simp]
    exact dp.le
  · rw [sz]
    refine le_trans ?_ radius
    calc
      _ ≤ x^240*(lam/x^319) := by gcongr
      _ ≤ _ := by field_simp; exact mh.le
  · calc
      _ ≤ lam/x^319 := by gcongr
      _ ≤ 1/x^160 := by field_simp; exact cl.le
      _ ≤ _ := wd
  · unfold trialBudget
    refine (Nat.ceil_lt_add_one (by have := log_natCast_nonneg n; positivity)).le.trans ?_
    have a1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left logn
      (by norm_num : (0:ℝ) ≤ 9)) hq.le
    have a2 := mul_le_mul_of_nonneg_right tr.le xp.le
    rw [show 9*(240*x)/q = 2160/q*x by ring] at a1
    linarith

theorem LargestScale.ready_uniform {q Z τ lam : ℝ} (hq : 0 < q) (ht : 0 < τ)
    (hp : 0 < lam) :
    ∀ᶠ x : ℝ in atTop, ∀ n G Q R v H K, K ≤ x^160 → LargestScale n G Q x K R v H →
      BandReady n G x Q H q Z τ lam := by
  filter_upwards [window_ready (by decide : 150 ≤ 160) (Z := Z) hq ht hp,eventually_gt_atTop 1]
    with x r hx n G Q R v H K up s
  have xp : 0 < x := by linarith
  have qt : (Q:ℝ) ≤ G*(1/x^174) := by
    refine s.trials.trans ?_
    calc
      _ = x^319*(1/x^174) := by field_simp
      _ ≤ _ := by gcongr; exact s.grid
  apply r n G Q H s.size s.grid _ qt ((pow_le_pow_right₀ hx.le (by decide : 26 ≤ 31)).trans s.radius)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow,s.size]
  refine s.upper.trans ?_
  field_simp; exact up

theorem LargestScale.ready {q Z τ lam : ℝ} (hq : 0 < q) (ht : 0 < τ)
    (hp : 0 < lam) :
    ∀ᶠ x : ℝ in atTop, ∀ n G Q R v H, LargestScale n G Q x K R v H →
      BandReady n G x Q H q Z τ lam := by
  filter_upwards [LargestScale.ready_uniform (Z := Z) hq ht hp,
    grow K (by decide : 0 < 160)] with x h big n G Q R v H
  exact h n G Q R v H K big.le

end OracleCount.GridH1
