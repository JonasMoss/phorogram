module
public import HistogramAIC.LikelihoodPairs
public import HistogramAIC.LikelihoodBias
import Mathlib.Tactic

/-! A common grid and price interval for all the target counts.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate.Pair

variable {n j : ℕ} {d W : ℝ}

def cell (n : ℕ) (W : ℝ) := W / scale n
def joins (n : ℕ) := ⌊scale n / (n:ℝ)^(2/25:ℝ)⌋₊
def width (j : ℕ) := 1 / ((j:ℝ)+1)
def trialCap (n : ℕ) (d : ℝ) := ⌈4*n*d⌉₊
def blockCap (n j : ℕ) := ⌈4*n*width j⌉₊
def divisions (d : ℝ) := ⌊1/(128*d)⌋₊
def window (d : ℝ) := 1/(divisions d:ℝ)

theorem scale_top : Tendsto scale atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have hmax : 0 < max b 1 := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [small_logs.eventually (gt_mem_nhds (show 0 < 1/max b 1 by positivity)),
    scales.2.1.eventually_ge_atTop 1, eventually_gt_atTop 0] with n h hf hn
  have hr : 0 < root n := by unfold root; positivity
  have hh := scale_ge hn
  have he := Grid.factor_cube n
  have ha : factor n ≤ H n^2 := by
    have h1 := le_self_pow₀ hf (by norm_num : (3:ℕ) ≠ 0)
    unfold H at *
    nlinarith
  change H n^2/root n < _ at h
  rw [div_lt_div_iff₀ hr hmax] at h
  apply (le_max_left b 1).trans
  unfold scale
  rw [le_div_iff₀ (by linarith : 0 < factor n)]
  nlinarith [mul_le_mul_of_nonneg_right ha hmax.le]

theorem cell_cube (hn : 1 < n) (W : ℝ) :
    (n:ℝ)*(cell n W)^3 = W^3 * center n := by
  have hr : 0 < root n := by unfold root; positivity
  have hf : 0 < factor n := by
    have hl := log_pos (by exact_mod_cast hn : (1:ℝ) < n)
    unfold factor
    positivity
  unfold cell scale center
  rw [div_div_eq_mul_div,div_pow,mul_pow,Grid.root_cube,Grid.factor_cube]
  field_simp

structure Geometry (n j : ℕ) (d : ℝ) : Prop where
  sample : 1 < n
  pos : 0 < d
  small : d ≤ 1/1024
  dense : scanLevel n < n*d/16
  many : 4 ≤ n*d
  cube : log n ≤ 8*n*d^3
  wide : 128*d ≤ width j

theorem geometry (hW : 1 ≤ W) :
    ∀ᶠ n : ℕ in atTop, Geometry n (joins n) (cell n W) := by
  have hw : 0 < W := by linarith
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun n : ℕ => (n:ℝ)^(2/25:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/25)).comp tendsto_natCast_atTop_atTop
  filter_upwards [scale_top.eventually_ge_atTop (1024*W),hg.eventually_ge_atTop (1024*W),
    hlog.eventually_ge_atTop 1,eventually_gt_atTop 1] with n hs hg hl hn
  change 1024*W ≤ (n:ℝ)^(2/25:ℝ) at hg
  change 1 ≤ log n at hl
  have hsc : 0 < scale n := by linarith
  have hd : 0 < cell n W := div_pos hw hsc
  have hu : cell n W ≤ 1/1024 := (div_le_iff₀ hsc).mpr (by linarith)
  have hcube : log n ≤ 8*n*(cell n W)^3 := by
    rw [mul_assoc,cell_cube hn]
    unfold center
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hW (n:=3)) (by linarith : 0 ≤ log n)]
  have hlarge : 32768 * log n ≤ n*cell n W := by
    have he : (cell n W)^2 ≤ (1/1024:ℝ)^2 := by gcongr
    linarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)*cell n W)]
  have hj : scanLevel n < n*cell n W/16 := by
    unfold scanLevel
    rw [log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 507)]
  refine ⟨hn,hd,hu,hj,by linarith,hcube,?_⟩
  have hp : 0 < (n:ℝ)^(2/25:ℝ) := by positivity
  have he : (joins n:ℝ) ≤ scale n / (n:ℝ)^(2/25:ℝ) := Nat.floor_le (by positivity)
  have h1 : 1024*W*(joins n:ℝ) ≤ scale n := by
    nlinarith [(le_div_iff₀ hp).mp he, mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (joins n))]
  unfold width cell
  rw [← mul_div_assoc,div_le_div_iff₀ hsc (by positivity)]
  linarith

theorem Geometry.cap_bounds (g : Geometry n j d) :
    4*n*d ≤ trialCap n d ∧ (trialCap n d:ℝ) ≤ 5*n*d := by
  have hd := g.pos
  refine ⟨Nat.le_ceil _,?_⟩
  unfold trialCap
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*n*d),g.many]

theorem Geometry.window_bounds (g : Geometry n j d) :
    128*d ≤ window d ∧ window d ≤ 256*d ∧ (divisions d:ℝ)*window d = 1 := by
  have hd := g.pos
  have hf : (divisions d:ℝ)*(128*d) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have he : 1 < ((divisions d:ℝ)+1)*(128*d) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hp : 0 < (divisions d:ℝ) := by
    by_contra! hn
    nlinarith [g.small]
  unfold window
  exact ⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith [g.small]),
    mul_one_div_cancel hp.ne'⟩

def coarseCount (j : ℕ) (d : ℝ) := width j/d + 1
def bottom (n : ℕ) (ρ γ : ℝ) := price n + γ*(slope n ρ*ρ)
def topPrice (n K : ℕ) (p : ℝ) := 3*cost n (2*K) + 2*p

def winnerCap (n K N j : ℕ) (d p : ℝ) :=
  (localCost n (2*K) N (width j) + cost n (2*K) + |price n| +
    (cost n (2*K)+p)*coarseCount j d)/(p-price n)

theorem block_width (i : Fin (j+1)) : stop i - Segment.start i = width j := by
  unfold stop Segment.start width
  rw [← sub_div]
  ring

theorem Geometry.high (g : Geometry n j d) {T C p : ℝ} (hc : 0 ≤ C)
    (hp : 0 ≤ p) (ht : 4/d ≤ T) :
    ↑(j+1:ℕ)*((C+(3*C+2*p))*coarseCount j d) ≤ ((3*C+2*p)-C)*T := by
  have hw : 0 < width j := by unfold width; positivity
  have hd := g.pos
  have he : (↑(j+1:ℕ):ℝ)*width j = 1 := by
    unfold width
    push_cast
    field_simp
  have hs : (↑(j+1:ℕ):ℝ)*coarseCount j d ≤ 2/d := by
    unfold coarseCount
    rw [mul_add,← mul_div_assoc,he,mul_one]
    have h1 := mul_le_mul_of_nonneg_left g.wide (Nat.cast_nonneg (α:=ℝ) (j+1))
    rw [add_comm,← le_sub_iff_add_le,← sub_div,le_div_iff₀ hd]
    nlinarith
  calc
    _ = (4*C+2*p)*(↑(j+1:ℕ)*coarseCount j d) := by ring
    _ ≤ (4*C+2*p)*(2/d) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ (2*C+2*p)*(4/d) := by
      rw [← mul_div_assoc,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hd.le
    _ ≤ _ := mul_le_mul (by linarith) ht (by positivity) (by linarith)

theorem Geometry.tests (g : Geometry n j d) {X : Sample n}
    (ctl : Control X (2*trialCap n d) (blockCap n j) (window d))
    {T ρ γ : ℝ} (ht : 4/d ≤ T) (hr : 0 < ρ) (hγ : 0 < γ) (hγ' : γ ≤ 1) :
    let K := trialCap n d
    let N := blockCap n j
    let p := bottom n ρ γ
    Tests X (Segment.start (m:=j)) stop K (cost n (2*K)) d (coarseCount j d) p
      (topPrice n K p) (winnerCap n K N j d p) T (intercept n ρ) (slope n ρ)
      (perBlock n (2*K) N j (window d) ρ) (price n) := by
  intro K N p
  have hn : 0 < n := by linarith [g.sample]
  have hn' : 0 < (n:ℝ) := by positivity
  have hd := g.pos
  have hc : 0 ≤ cost n (2*K) := by
    have := scanLevel_pos hn
    unfold cost rewardBound spanBound err
    positivity
  have hs : 0 < slope n ρ*ρ := by unfold slope; positivity
  have hpp : price n < p := lt_add_of_pos_right _ (mul_pos hγ hs)
  have hp : 0 < p := lt_of_le_of_lt (by unfold price; positivity) hpp
  have hm := mul_le_mul_of_nonneg_left g.wide hn'.le
  have hj := g.dense
  obtain ⟨h1,h2⟩ := g.cap_bounds
  change 4*n*d ≤ (K:ℝ) at h1
  change (K:ℝ) ≤ 5*n*d at h2
  refine ctl.tests hn (equal_blocks j).1 hd (by linarith [g.small])
    ((div_le_iff₀ hn').mpr (by linarith [g.many])) hj ?_ ?_ ?_ ?_ ?_ hr.le hpp
    (add_le_add_right (mul_le_of_le_one_left hs.le hγ') _) ?_ ?_ (g.high hc hp.le ht)
  · change _ ≤ 2*(K:ℝ)
    linarith
  · intro i
    rw [block_width]
    linarith [g.wide]
  · intro i
    rw [block_width]
    change 6*(K:ℝ) < _
    linarith [g.many]
  · intro i
    rw [block_width]
    exact le_trans (by linarith [g.many]) (Nat.le_ceil (4*n*width j))
  · intro i
    rw [block_width]
    exact le_rfl
  · unfold topPrice
    linarith
  intro i
  rw [block_width]
  unfold winnerCap
  rw [mul_div_cancel₀ _ (sub_pos.mpr hpp).ne']

/-- The grid and the two count caps use only n and the width multiplier. -/
def Ready (X : Sample n) (W : ℝ) :=
  let d := cell n W
  Geometry n (joins n) d ∧ Control X (2*trialCap n d) (blockCap n (joins n)) (window d)

theorem scheduled_event (hW : 1 ≤ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ C/(log n)^4 ∧
        ∀ X ∉ F, Ready X W := by
  obtain ⟨C,hC,he⟩ := control_event
  refine ⟨C,hC,?_⟩
  filter_upwards [geometry hW,he] with n g hn
  let d := cell n W
  have hd : 0 < d := g.pos
  obtain ⟨hw,hu,hk⟩ := g.window_bounds
  have hp : 0 < window d := lt_of_lt_of_le (by positivity) hw
  have hnm := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg n)
  have hs : 2*window d ≤ 1/2 := by unfold d at *; linarith [g.small]
  have hm : 1 ≤ (n:ℝ)*(2*window d) := by unfold d at *; linarith [g.many]
  have hcap : (↑(2*trialCap n d:ℕ):ℝ) ≤ n*window d/12 := by
    push_cast
    unfold d at *
    linarith [g.cap_bounds.2,mul_nonneg (Nat.cast_nonneg n) g.pos.le]
  have hl : log n ≤ n*window d^3 := by
    have h2 : 2*d ≤ window d := by unfold d at *; linarith
    calc
      _ ≤ n*(2*d)^3 := by unfold d; linarith [g.cube]
      _ ≤ _ := by gcongr
  obtain ⟨F,hf,prob,ctl⟩ := hn (divisions d) _ (blockCap n (joins n)) (window d)
    hp hk hs hm hcap hl
  exact ⟨F,hf,prob,fun X hx => ⟨g,ctl X hx⟩⟩

def spacing (n : ℕ) := 1/(n:ℝ)^2
def priceGrid (n : ℕ) (p P : ℝ) :=
  prices p P (spacing n) ⌈P/spacing n⌉₊

/-- One global trial at the low price suffices for every target in the window. -/
theorem Ready.common_bracket {X : Sample n} (ready : Ready X W)
    {c M γ : ℝ} (hc : 0 < c) (hcM : c ≤ M) (hW : 4 ≤ W*c)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) :
    let j := joins n
    let d := cell n W
    let K := trialCap n d
    let N := blockCap n j
    let ρ := 1/(2*M*scale n)
    let p := bottom n ρ γ
    let P := topPrice n K p
    let B := winnerCap n K N j d p
    let E := perBlock n (2*K) N j (window d) ρ
    ∀ {k : ℕ} {v : ℝ}, Seg X (cap X K) (gain X) 0 1 k v →
      5*j*cost n (2*K) + ↑(j+1:ℕ)*(2*E) - slope n ρ/2 < v-p*k →
      ∀ T : ℝ, c*scale n ≤ T → T ≤ M*scale n →
        (menu X (2*K) (Segment.start (m:=j)) stop).Bracket (priceGrid n p P) T B (spacing n) := by
  intro j d K N ρ p P B E k v trial beats T ht hT
  obtain ⟨g,ctl⟩ := ready
  have hn := g.sample
  have hn0 : 0 < n := by omega
  have hM := hc.trans_le hcM
  have hl := log_pos (by exact_mod_cast hn : (1:ℝ) < n)
  have hsc : 0 < scale n := by unfold scale root factor; positivity
  have hr : 0 < ρ := by unfold ρ; positivity
  have hs : 0 ≤ slope n ρ := by unfold slope; positivity
  have hpp : 0 ≤ p := by unfold p bottom price; positivity
  have hd : 0 < d := g.pos
  have htarget : 4/d ≤ T := by
    apply le_trans _ ht
    rw [div_le_iff₀ hd]
    unfold d cell
    rw [← mul_div_assoc]
    field_simp
    nlinarith
  have test := g.tests ctl htarget hr hγ hγ'
  have hcost : 0 ≤ cost n (2*K) := by
    have := scanLevel_pos hn0
    unfold cost rewardBound spanBound err
    positivity
  have hP : p ≤ P := by unfold P topPrice; linarith
  have hstep : 0 < spacing n := by unfold spacing; positivity
  have reach : P ≤ p+ (⌈P/spacing n⌉₊:ℝ)*spacing n := by
    linarith [(div_le_iff₀ hstep).mp (Nat.le_ceil (P/spacing n))]
  refine test.mesh hP hstep reach trial ?_
  have ht0 : 0 ≤ T := le_trans (by positivity) ht
  have he : ρ*(M*scale n) = 1/2 := by unfold ρ; field_simp
  have h1 : ρ*T ≤ 1/2 := (mul_le_mul_of_nonneg_left hT hr.le).trans_eq he
  have h2 : (intercept n ρ - p)*T ≤ slope n ρ/2 := by
    have h3 : intercept n ρ - p ≤ slope n ρ*ρ := by
      unfold intercept p bottom
      linarith [mul_nonneg hγ.le (mul_nonneg hs hr.le)]
    linarith [mul_le_mul_of_nonneg_right h3 ht0,mul_le_mul_of_nonneg_left h1 hs]
  change (intercept n ρ - p)*T - slope n ρ + ↑(j+1:ℕ)*(2*E) < v-p*k-5*j*cost n (2*K)
  linarith

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate.Pair
