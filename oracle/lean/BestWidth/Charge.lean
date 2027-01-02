module
public import BestWidth.Floor
import Mathlib.Tactic

/-! A bound for the cross term of every tiling, with bins of any positive width. Long bins are
charged by the squared oscillations as before. Short bins use a piecewise linear charge. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {d p L a b : ℝ} {l : List Bin}

/-- The oscillations in the unit cells j-1, j and j+1. -/
def around (W : Path) (j : ℕ) := stepOsc W (j-1)+stepOsc W j+stepOsc W (j+1)

private theorem around_nonneg (W : Path) (j : ℕ) : 0 ≤ around W j :=
  add_nonneg (add_nonneg (step_nonneg W _) (step_nonneg W _)) (step_nonneg W _)

/-- The sum of `around` over the unit cells up to x, linear inside each cell. -/
def line (W : Path) (x : ℝ) :=
  (∑ j ∈ Finset.range ⌊x⌋₊, around W j)+(x-⌊x⌋₊)*around W ⌊x⌋₊

private theorem line_le (W : Path) (hx : 0 ≤ b) : line W b ≤ ∑ j ∈ Finset.range (⌊b⌋₊+1), around W j := by
  rw [Finset.sum_range_succ,line]
  have := Nat.lt_floor_add_one b
  nlinarith [around_nonneg W ⌊b⌋₊]

private theorem line_nonneg (W : Path) (hx : 0 ≤ b) : 0 ≤ line W b :=
  add_nonneg (Finset.sum_nonneg fun _ _ => around_nonneg W _)
    (mul_nonneg (by linarith [Nat.floor_le hx]) (around_nonneg W _))

private theorem line_mono (W : Path) (ha : 0 ≤ a) (hab : a ≤ b) : line W a ≤ line W b := by
  rcases (Nat.floor_mono hab).eq_or_lt with h|h
  · unfold line; rw [h]
    nlinarith [around_nonneg W ⌊b⌋₊]
  · refine (line_le W ha).trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      fun _ _ _ => around_nonneg W _).trans ?_)
    unfold line
    linarith [mul_nonneg (by linarith [Nat.floor_le (ha.trans hab)] : 0 ≤ b-⌊b⌋₊) (around_nonneg W ⌊b⌋₊)]

private theorem line_short (W : Path) (ha : 0 ≤ a) (hab : a ≤ b) (h1 : b < a+1) :
    (b-a)*amount W a b ≤ line W b-line W a := by
  have hf : ⌊b⌋₊ ≤ ⌊a⌋₊+1 := by
    rw [← Nat.floor_add_one ha]; exact Nat.floor_mono h1.le
  have s0 := step_nonneg W
  rcases (Nat.floor_mono hab).eq_or_lt with h|h
  · have : amount W a b = stepOsc W ⌊b⌋₊ := by unfold amount cells; rw [h]; simp
    rw [this]; unfold line; rw [h]
    have : (b-a)*stepOsc W ⌊b⌋₊ ≤ (b-a)*around W ⌊b⌋₊ :=
      mul_le_mul_of_nonneg_left (by unfold around; linarith [s0 (⌊b⌋₊-1),s0 (⌊b⌋₊+1)]) (by linarith)
    linarith
  · have hb : ⌊b⌋₊ = ⌊a⌋₊+1 := by omega
    set i := ⌊a⌋₊
    have : amount W a b = stepOsc W i+stepOsc W (i+1) := by
      unfold amount cells; rw [hb,Finset.sum_Ico_eq_sum_range]
      change ∑ k ∈ Finset.range (i+1+1-i),_ = _
      rw [show i+1+1-i = 2 by omega]; simp [Finset.sum_range_succ,i]
    rw [this]; unfold line; rw [hb,Finset.sum_range_succ]
    change _ ≤ _-(_+(a-i)*around W i)
    have g1 : (i:ℝ)+1 ≤ b := by have := Nat.floor_le (ha.trans hab); rw [hb] at this; push_cast at this; exact this
    have g2 := Nat.lt_floor_add_one a
    change a < i+1 at g2
    have g3 : stepOsc W i+stepOsc W (i+1) ≤ around W i := by unfold around; linarith [s0 (i-1)]
    have g4 : stepOsc W i+stepOsc W (i+1) ≤ around W (i+1) := by
      unfold around; rw [Nat.add_sub_cancel]; linarith [s0 (i+1+1)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left g3 (by linarith : 0 ≤ (i:ℝ)+1-a),
      mul_le_mul_of_nonneg_left g4 (by linarith : 0 ≤ b-(i+1))]

private theorem account_mono (W : Path) (hab : a ≤ b) : account W a ≤ account W b := by
  have h := Nat.floor_mono hab
  exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => sq_nonneg _)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => sq_nonneg _)

/-- The charge up to the point x. -/
def toll (W : Path) (x : ℝ) := 576*account W x+6*line W x

theorem toll_nonneg (W : Path) (hx : 0 ≤ b) : 0 ≤ toll W b := by
  have h1 : 0 ≤ account W b := add_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have := line_nonneg W hx
  unfold toll; linarith

theorem cross_toll (W : Path) (ha : 0 ≤ a) (hab : a < b) :
    2*|cross W 1 (a,b)| ≤ bias 1 (a,b)/4+(toll W b-toll W a) := by
  have g1 := account_mono W hab.le
  have g2 := line_mono W ha hab.le
  have g3 : 0 ≤ bias 1 (a,b) := by unfold bias; have := sub_pos.mpr hab; positivity
  unfold toll
  rcases le_or_gt (a+1) b with h|h
  · have h1 := (local_bounds W 1 ha h).2
    rw [abs_mul,abs_two] at h1
    linarith [charge_le W ha h]
  · have h1 := WidthLog.cross_le (W := W) (θ := 1) zero_le_one hab.le (O := 2*amount W a b) fun t ht => by
      have k1 := level_le W ha ht.1 ht.2
      have k2 := level_le W ha le_rfl hab.le
      have := abs_sub_le (W t) (W ⌊a⌋₊) (W a)
      rw [abs_sub_comm (W ⌊a⌋₊)] at this
      linarith
    linarith [line_short W ha hab.le h]

/-- A lower bound for the cost of all tilings, with m bins and any widths. -/
theorem Wide.cost_low (W : Path) (hd : 0 < d) (h : Wide d a b l) (ha : 0 ≤ a) (p : ℝ) :
    p*l.length-5/4*total (risk W 1) l-(toll W b-toll W a) ≤ total (cost W 1 p 0) l := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab _ ih =>
    have h1 := ih (by linarith)
    have hab' : a < b := by linarith
    have h2 := cross_toll W ha hab'
    have h3 := neg_abs_le (cross W 1 (a,b))
    have h4 : 0 ≤ noise W (a,b) := by unfold noise; have := sub_pos.mpr hab'; positivity
    have h5 : 0 ≤ bias 1 (a,b) := by unfold bias; have := sub_pos.mpr hab'; positivity
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at h1 ⊢
    have h6 : cost W 1 p 0 (a,b) = bias 1 (a,b)-noise W (a,b)+2*cross W 1 (a,b)+p := by unfold cost; ring
    have h7 : risk W 1 (a,b) = bias 1 (a,b)+noise W (a,b) := rfl
    rw [h6,h7]
    linarith

theorem Wide.risk_nonneg (W : Path) (hd : 0 < d) (h : Wide d a b l) : 0 ≤ total (risk W 1) l := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab _ ih =>
    have : 0 < b-a := by linarith
    refine add_nonneg ?_ ih
    unfold risk bias noise; positivity

/-- Wide bins have a large loss. -/
theorem Wide.floor_low (W : Path) (hd : 0 < d) (h : Wide d a b l) :
    d^2*(b-a) ≤ 12*total (risk W 1) l := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab _ ih =>
    have h0 : 0 < b-a := by linarith
    have h1 : d^2*(b-a) ≤ (b-a)^3 := by
      have : d^2 ≤ (b-a)^2 := pow_le_pow_left₀ hd.le (by linarith) 2
      nlinarith
    have h2 : 0 ≤ (W b-W a)^2/(b-a) := by positivity
    have e : risk W 1 (a,b) = (b-a)^3/12+(W b-W a)^2/(b-a) := by unfold risk bias noise; ring
    change _ ≤ 12*(risk W 1 (a,b)+total (risk W 1) l)
    rw [e]
    linarith

/-- Few bins have a large loss. -/
theorem Wide.count_low (W : Path) (hd : 0 < d) (h : Wide d a b l) {r : ℝ} (hr : 0 < r) :
    3*(b-a)/r ≤ 2*l.length+12*total (risk W 1) l/r^3 := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab _ ih =>
    have h0 : 0 < b-a := by linarith
    set u := (b-a)/r
    have hu : 0 < u := by positivity
    have h1 : 3*u ≤ 2+u^3 := by nlinarith [mul_nonneg (sq_nonneg (u-1)) (by linarith : 0 ≤ u+2)]
    have h2 : 0 ≤ (W b-W a)^2/(b-a) := by positivity
    have e1 : u^3 ≤ 12*risk W 1 (a,b)/r^3 := by
      unfold u risk bias noise; rw [div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      simp only; linarith
    have e2 : 3*(c-a)/r = 3*u+3*(c-b)/r := by unfold u; ring
    have e3 : 12*total (risk W 1) ((a,b)::l)/r^3 = 12*risk W 1 (a,b)/r^3+12*total (risk W 1) l/r^3 := by
      change 12*(risk W 1 (a,b)+total (risk W 1) l)/r^3 = _; ring
    rw [e2,e3,List.length_cons]; push_cast; linarith

theorem Wide.length_le (h : Wide d a b l) : d*l.length ≤ b-a := by
  induction h with
  | nil => simp
  | cons hab _ ih => rw [List.length_cons]; push_cast; linarith

theorem price_split (W : Path) (p q : ℝ) (l : List Bin) :
    total (cost W 1 p q) l = total (cost W 1 0 q) l+p*l.length := by
  induction l with
  | nil => simp [total]
  | cons e l ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
    rw [ih]; unfold cost; ring

/-- The mean toll is at most linear. -/
theorem toll_dom : ∃ C : ℝ, 0 ≤ C ∧ Dom (fun L W => toll W L/L) C := by
  have io : Integrable osc wiener := by simpa using osc_pow_int 1
  have is (i : ℕ) : Integrable (fun W => stepOsc W i) wiener := (stationary_shift i).integrable_comp_of_integrable io
  set m := ∫ W, osc W ∂wiener
  have hm : 0 ≤ m := integral_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _
  have es (i : ℕ) : (∫ W, stepOsc W i ∂wiener) = m := integral_shift i io
  have ia (j : ℕ) : Integrable (fun W => around W j) wiener := ((is _).add (is _)).add (is _)
  have ea (j : ℕ) : (∫ W, around W j ∂wiener) = 3*m := by
    unfold around
    rw [integral_add (by exact (is _).add (is _)) (is _),integral_add (is _) (is _),es,es,es]; ring
  have hV := V_nonneg
  refine ⟨576*(3*V)+6*(2*(3*m))+0,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL0 : 0 < L := by linarith
  set n := ⌊L⌋₊
  have hn : (n:ℝ) ≤ L := Nat.floor_le hL0.le
  refine ⟨fun W => (576*account W n+6*∑ j ∈ Finset.range (n+1), around W j)/L,?_,fun W => ?_,?_⟩
  · exact (((account_int n).const_mul 576).add ((integrable_finsetSum _ fun j _ => ia j).const_mul 6)).div_const L
  · refine div_le_div_of_nonneg_right ?_ hL0.le
    have e : account W L = account W n := by unfold account; rw [Nat.floor_natCast]
    unfold toll; rw [e]
    linarith [line_le W hL0.le]
  · rw [integral_div,integral_add (by exact (account_int n).const_mul 576)
      (by exact (integrable_finsetSum _ fun j _ => ia j).const_mul 6),integral_const_mul,integral_const_mul,
      account_mean,integral_finsetSum _ fun j _ => ia j]
    simp only [ea,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rw [div_le_iff₀ hL0]; push_cast
    have h1 : (2*(n:ℝ)+1)*V ≤ 3*V*L := by nlinarith
    have h2 : ((n:ℝ)+1)*(3*m) ≤ 2*(3*m)*L := by nlinarith
    linarith

end OracleCount.BestWidth
