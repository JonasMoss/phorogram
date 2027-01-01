module
public import HistogramAIC.LikelihoodUniform
import Mathlib.Tactic

/-! Explicit disjoint-pair budgets for both price tests.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate.Pair

variable {n : ℕ}

def center (n : ℕ) := 2*log n/3
def level (n : ℕ) := ⌈center n + 7*log (H n) + 26⌉₊
def step (n : ℕ) := 1/((level n:ℝ)+1)
def mesh (n : ℕ) := ⌈3*H n*((level n:ℝ)+1)⌉₊
def allowance (n N : ℕ) := ⌈8*H n + N*exp (-center n)/(H n)^2⌉₊
def price (n : ℕ) := ((level n:ℝ)+1)/2

theorem scale_ge (hn : 0 < n) : 2 ≤ H n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold H
  linarith [log_nonneg h]

theorem price_bounds (hn : 0 < n) :
    center n + 7*log (H n) + 27 ≤ 2*price n ∧
    2*price n ≤ center n + 7*log (H n) + 28 := by
  have h := scale_ge hn
  have h0 : 0 ≤ center n := by unfold center H at *; linarith
  have h1 := log_nonneg (by linarith : 1 ≤ H n)
  unfold price level
  have hu := Nat.ceil_lt_add_one (by linarith : 0 ≤ center n + 7*log (H n) + 26)
  have hl := Nat.le_ceil (center n + 7*log (H n) + 26)
  constructor <;> linarith

theorem allowance_le (hn : 0 < n) (N : ℕ) :
    (allowance n N:ℝ) ≤ 8*H n + N*exp (-center n)/(H n)^2 + 1 := by
  have h : 0 < H n := by linarith [scale_ge hn]
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*H n + N*exp (-center n)/(H n)^2)).le

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_le (n : ℕ) : step n ≤ 1 := by
  unfold step
  rw [div_le_iff₀ (by positivity)]
  simp

theorem mesh_size (hn : 0 < n) : log (2*(n:ℝ)*n) ≤ mesh n * step n := by
  have hu : log (2*(n:ℝ)*n) ≤ 3*H n := by
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity)]
    have h := scale_ge hn
    unfold H at *
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply hu.trans
  rw [step,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

private theorem charge_bound (hn : 0 < n) :
    exp 2 * charge (level n) (mesh n) (step n) ≤ exp (-center n)/(H n)^2 := by
  have h := scale_ge hn
  have hp : 0 < H n := by linarith
  have hl : (level n:ℝ)+1 ≤ 24*H n := by
    have h1 := (price_bounds hn).2
    unfold price center at h1
    have h2 : log n ≤ H n := by unfold H; linarith
    linarith [log_le_sub_one_of_pos hp]
  have hm : (mesh n:ℝ)+1 ≤ 73*(H n)^2 := by
    have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*H n*((level n:ℝ)+1))
    unfold mesh
    nlinarith [mul_le_mul_of_nonneg_left hl hp.le]
  have hstep : step n * (level n:ℝ) ≤ 1 := by
    unfold step
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    linarith
  have hx : 2 + (-((1-step n)*level n-2)) ≤ -center n - 7*log (H n) - 20 := by
    have h1 := (price_bounds hn).1
    unfold price at h1
    linarith
  have he : (24:ℝ)*146^2 ≤ exp 20 := by
    have ht : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    have hu := pow_le_pow_left₀ (by norm_num) ht 20
    rw [← exp_natCast_mul] at hu
    norm_num at hu
    linarith
  calc
    _ = ((level n:ℝ)+1)*(2*((mesh n:ℝ)+1))^2 * exp (2 + (-((1-step n)*level n-2))) := by
      rw [exp_add,charge]; ring
    _ ≤ (24*H n)*(2*(73*(H n)^2))^2 * exp (-center n - 7*log (H n) - 20) := by gcongr
    _ = (24*146^2)*(H n)^5 * exp (-center n - 7*log (H n) - 20) := by ring
    _ ≤ exp 20*(H n)^5 * exp (-center n - 7*log (H n) - 20) := by gcongr
    _ = _ := by
      have h7 : exp (7*log (H n)) = (H n)^7 := by
        simpa only [Nat.cast_ofNat,exp_log hp] using exp_natCast_mul 7 (log (H n))
      rw [exp_sub,exp_sub,h7]
      field_simp

/-- Compare a single exponential-series term with its sum. -/
private theorem factorial_tail {z : ℝ} {r : ℕ} (hz : 0 ≤ z) (hr : exp 2*z ≤ r) :
    z^r / r.factorial ≤ exp (-(r:ℝ)) := by
  have ha := pow_div_factorial_le_exp _ (mul_nonneg (exp_pos 2).le hz) r
  rw [mul_pow,← exp_natCast_mul,mul_div_assoc] at ha
  apply le_of_mul_le_mul_left _ (exp_pos ((r:ℝ)*2))
  rw [← exp_add]
  exact ha.trans (exp_le_exp.mpr (by linarith))

theorem pair_tail (hn : 0 < n) (N : ℕ) :
    ((n:ℝ)+1)*(exp 1 * √(n:ℝ) *
      (((N:ℝ)*charge (level n) (mesh n) (step n))^(allowance n N+1) /
        (allowance n N+1).factorial)) ≤ 1/(n:ℝ)^4 := by
  have hp : 0 < (n:ℝ) := by positivity
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := scale_ge hn
  have hm : 8*H n + N*exp (-center n)/(H n)^2 ≤ (allowance n N:ℝ) := Nat.le_ceil _
  have hz : 0 ≤ (N:ℝ)*charge (level n) (mesh n) (step n) := by unfold charge; positivity
  have hr : exp 2 * ((N:ℝ)*charge (level n) (mesh n) (step n)) ≤ (↑(allowance n N+1:ℕ):ℝ) := by
    push_cast
    have hu := mul_le_mul_of_nonneg_left (charge_bound hn) (Nat.cast_nonneg N)
    rw [← mul_div_assoc] at hu
    linarith
  have hx : (n:ℝ)+1 ≤ exp (1+log n) := by
    rw [exp_add,exp_log hp]
    nlinarith [add_one_le_exp 1]
  have hy : √(n:ℝ) ≤ exp (log n) := by
    rw [exp_log hp]
    nlinarith [sq_sqrt hp.le]
  calc
    _ ≤ exp (1+log n)*(exp 1*exp (log n)*exp (-(↑(allowance n N+1:ℕ):ℝ))) := by
      exact mul_le_mul hx (mul_le_mul (mul_le_mul_of_nonneg_left hy (exp_pos _).le)
        (factorial_tail hz hr) (by positivity) (by positivity)) (by positivity) (by positivity)
    _ ≤ exp (-(4*log n)) := by
      rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
      push_cast
      have hs : 0 ≤ (N:ℝ)*exp (-center n)/(H n)^2 := by positivity
      unfold H at *
      linarith
    _ = _ := by
      rw [exp_neg,← one_div]
      have he := exp_natCast_mul 4 (log n)
      norm_num [exp_log hp] at he
      rw [he]

def budget (n : ℕ) (h : ℝ) := (n:ℝ)*h^2/√(√(log n))
def slope (n : ℕ) (ρ : ℝ) := n*ρ^2/96
def intercept (n : ℕ) (ρ : ℝ) := price n + slope n ρ*ρ
def cost (n K : ℕ) := rewardBound n K (scanLevel n)
def tilted (n K : ℕ) (ρ : ℝ) := cost n K + slope n ρ*spanBound n K (scanLevel n)
def perBlock (n K N j : ℕ) (h ρ : ℝ) :=
  budget n h / ↑(j+1:ℕ) + 2*tilted n K ρ*((allowance n N:ℝ)+2)
def localCost (n K N : ℕ) (w : ℝ) :=
  4*err K (scanLevel n)*w + 2*cost n K*((allowance n N:ℝ)+2)

private theorem span_le {X : Sample n} {K : ℕ} {l r : ℝ} (hn : 0 < n)
    (s : Scan X K (scanLevel n)) (hl : 0 ≤ l) (hr : r ≤ 1) (e : Bin X l r)
    (c : cap X K l r) : r-l ≤ spanBound n K (scanLevel n) := by
  have hp : 0 < (n:ℝ) := by positivity
  have hm : 0 < mass n l r := mul_pos hp (sub_pos.mpr
    (strictMonoOn_cdf ⟨hl,e.lt.le.trans hr⟩ ⟨hl.trans e.lt.le,hr⟩ e.lt))
  have hc : (binCount X l r:ℝ) ≤ K := by exact_mod_cast (show binCount X l r ≤ K from c)
  have hx := (abs_le.mp (dev_error (Nat.cast_nonneg _) hm hc (scanLevel_pos hn).le
    (s hl hr e.width c))).1
  have ht : (r-l)/2 ≤ cdf r-cdf l := by unfold cdf; nlinarith [e.lt]
  unfold spanBound err
  rw [le_div_iff₀ hp]
  unfold mass at hx
  linarith [mul_le_mul_of_nonneg_left ht hp.le]

/-- All prices and cuts on one fixed-sample event. The cap K here is
the full block cap (twice the global trial cap). -/
structure Control (X : Sample n) (K N : ℕ) (h : ℝ) : Prop where
  regular : Regular X
  scan : ∀ k, Scan X k (scanLevel n)
  bound : ∀ {l r}, Bin X l r → cap X K l r → |gain X l r| ≤ cost n K
  pairs : ∀ {l r t}, 0 ≤ l → r ≤ 1 → binCount X l r ≤ N →
    Pack X K (allowed X l r) (price n) 0 l r t → t ≤ localCost n K N (r-l)
  bias : ∀ {j : ℕ} {L R : Fin (j+1) → ℝ}, Grid.Ok L R → (∀ i, binCount X (L i) (R i) ≤ N) →
    ∀ ρ : ℝ, 0 ≤ ρ → BiasScan X L R K (intercept n ρ) (slope n ρ) (perBlock n K N j h ρ)

open Filter

theorem control_event :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (k K N : ℕ) (h : ℝ),
      0 < h → (k:ℝ)*h = 1 → 2*h ≤ 1/2 → 1 ≤ (n:ℝ)*(2*h) →
      (K:ℝ) ≤ n*h/12 → log n ≤ n*h^3 →
      ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ C/(log n)^4 ∧
        ∀ X ∉ F, Control X K N h := by
  obtain ⟨D,hd,bias⟩ := bias_event 16
  refine ⟨75+256*D,by positivity,?_⟩
  filter_upwards [aggregate_tail,eventually_gt_atTop 1] with n ag hn1
  intro k K N h hh hg hs hu hk hl
  have hn : 0 < n := by omega
  have : NeZero n := ⟨hn.ne'⟩
  have hn' : (1:ℝ) < n := by exact_mod_cast hn1
  have hp := log_pos hn'
  have ht : 0 < budget n h := by unfold budget; positivity
  obtain ⟨A,ha,hA,gA⟩ := reward_event n hn
  obtain ⟨B,hb,hB,gB⟩ := local_event (step_pos n) (step_le n) (mesh_size hn)
    (level n) (allowance n N) N
  obtain ⟨G,hg',hG,gG⟩ := bias n k K (mesh n) (level n) (allowance n N) N h (budget n h)
    (step n) hh hg hs hu hk ht (step_pos n) (step_le n) (mesh_size hn)
  refine ⟨A ∪ B ∪ G,(ha.union hb).union hg',?_,?_⟩
  · have htail := pair_tail hn N
    have h1 : 1/(n:ℝ)^4 ≤ 1/(log n)^4 := by
      have hx : log n ≤ (n:ℝ) := by linarith [log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ))]
      gcongr
    have hc := ag h D hh hd hl
    change 72/((n:ℝ)*h^2) + D*√((n:ℝ)*(2*h))^16 / (budget n h)^16 ≤ _ at hc
    refine (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hA (hB.trans htail)))
      (hG.trans (add_le_add hc htail))).trans ?_)
    refine (add_le_add (add_le_add h1 h1) (add_le_add le_rfl h1)).trans ?_
    exact le_of_eq (by ring)
  intro X hx
  obtain ⟨reg,good⟩ := gA X (fun e => hx (.inl (.inl e)))
  obtain ⟨s,bd,pref⟩ := good K
  have hj := scanLevel_pos hn
  have hc : 0 ≤ cost n K := by unfold cost rewardBound spanBound err; positivity
  have herr : 0 ≤ err K (scanLevel n) := by unfold err; positivity
  refine ⟨reg,fun j => (good j).1,bd,?_,?_⟩
  · intro l r t h0 h1 count path
    refine gB X (fun e => hx (.inl (.inr e))) h0 h1 count hc herr le_rfl ?_ ?_ path
    · exact fun _ _ e c => (abs_le.mp (bd e c)).2
    exact fun hu hv e c => pref (h0.trans hu) (hv.trans h1) e c
  intro j L R grid counts ρ hρ
  have hs0 : 0 ≤ slope n ρ := by unfold slope; positivity
  have hv : 0 ≤ spanBound n K (scanLevel n) := by unfold spanBound; positivity
  have hc' : 0 ≤ tilted n K ρ := add_nonneg hc (mul_nonneg hs0 hv)
  have hpp : 0 ≤ price n := by unfold price; positivity
  have ha' : 0 ≤ intercept n ρ := add_nonneg hpp (mul_nonneg hs0 hρ)
  refine gG X (fun e => hx (.inr e)) grid counts hρ le_rfl ?_ ?_ hc' ?_ ?_ ?_
  · change _ ≤ intercept n ρ - price n
    unfold intercept
    linarith
  · change 0 ≤ intercept n ρ - price n
    unfold intercept
    linarith [mul_nonneg hs0 hρ]
  · unfold perBlock
    nlinarith [div_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) (j+1)),
      mul_nonneg hc' (Nat.cast_nonneg (α:=ℝ) (allowance n N))]
  · unfold perBlock
    rw [mul_add (↑(j+1:ℕ):ℝ) (budget n h / ↑(j+1:ℕ)),mul_div_cancel₀ _ (by positivity)]
  intro u v h0 h1 e c
  have hu : gain X u v ≤ cost n K := (abs_le.mp (bd e c)).2
  unfold tilted
  linarith [mul_le_mul_of_nonneg_left (span_le hn s h0 h1 e c) hs0]

variable {X : Sample n} {K N j : ℕ} {h : ℝ}

/-- Uniform count bounds, including empty cells. -/
theorem Control.counts (g : Control X K N h) (hn : 0 < n) {l r : ℝ}
    (hl : 0 ≤ l) (hr : r ≤ 1) (hw : 1/(n:ℝ) ≤ r-l) :
    (n:ℝ)*(r-l)/4 - scanLevel n ≤ binCount X l r ∧
      (binCount X l r:ℝ) ≤ 3*n*(r-l) + 6*scanLevel n := by
  have hp : 0 < (n:ℝ) := by positivity
  have hlt : l < r := by linarith [show 0 < 1/(n:ℝ) by positivity]
  have hm : 0 < mass n l r := mul_pos hp (sub_pos.mpr
    (strictMonoOn_cdf ⟨hl,hlt.le.trans hr⟩ ⟨hl.trans hlt.le,hr⟩ hlt))
  have hj := scanLevel_pos hn
  have he := (g.scan (binCount X l r)) hl hr hw le_rfl
  have hd := dev_error (Nat.cast_nonneg _) hm le_rfl hj.le he
  have hs := sq_sqrt (Nat.cast_nonneg (α:=ℝ) (binCount X l r))
  have hs' := sq_sqrt hj.le
  have h1 : (r-l)/2 ≤ cdf r-cdf l := by unfold cdf; nlinarith
  have h2 : cdf r-cdf l ≤ 3*(r-l)/2 := by unfold cdf; nlinarith
  rw [abs_le] at hd
  unfold mass at hd
  constructor
  · nlinarith [hd.1,mul_le_mul_of_nonneg_left h1 hp.le,
      sq_nonneg (√(scanLevel n)-√(binCount X l r:ℝ))]
  · nlinarith [hd.2,mul_le_mul_of_nonneg_left h2 hp.le,
      sq_nonneg (2*√(scanLevel n)-√(binCount X l r:ℝ))]

/-- The bracket inputs now concern only the deterministic grid and scalar budgets. -/
theorem Control.tests (g : Control X (2*K) N h) (hn : 0 < n)
    {L R : Fin (j+1) → ℝ} (grid : Grid.Ok L R) {d S p P B T ρ : ℝ}
    (hd : 0 < d) (hu : 2*d ≤ 1) (hw : 1/(n:ℝ) ≤ d/4)
    (hdense : scanLevel n < n*d/16) (hsmall : 6*n*d + 6*scanLevel n ≤ 2*K)
    (hwide : ∀ i, d/2 ≤ R i-L i)
    (hmass : ∀ i, 6*(K:ℝ) < n*(R i-L i)/4 - scanLevel n)
    (hnum : ∀ i, 3*n*(R i-L i) + 6*scanLevel n ≤ N)
    (hsize : ∀ i, (R i-L i)/d+1 ≤ S)
    (hρ : 0 ≤ ρ) (cheap : price n < p) (low : p ≤ intercept n ρ) (high : cost n (2*K) < P)
    (left : ∀ i, localCost n (2*K) N (R i-L i) + cost n (2*K) + |price n| +
      (cost n (2*K)+p)*S ≤ (p-price n)*B)
    (right : ↑(j+1:ℕ)*((cost n (2*K)+P)*S) ≤ (P-cost n (2*K))*T) :
    Tests X L R K (cost n (2*K)) d S p P B T (intercept n ρ) (slope n ρ)
      (perBlock n (2*K) N j h ρ) (price n) := by
  have hj := scanLevel_pos hn
  have hc : 0 ≤ cost n (2*K) := by unfold cost rewardBound spanBound err; positivity
  have cnt (i) := g.counts hn (grid.lo i) (grid.hi i) (by linarith [hwide i])
  have bn (i) : binCount X (L i) (R i) ≤ N := by exact_mod_cast (cnt i).2.trans (hnum i)
  have pp : 0 ≤ price n := by unfold price; positivity
  refine ⟨grid,?_,hc,g.bound,hd,hw,?_,?_,hwide,hsize,pp.trans cheap.le,high,cheap,low,?_,?_,
    g.bias grid bn ρ hρ,right⟩
  · intro i
    exact_mod_cast (hmass i).trans_le (cnt i).1
  · intro x hx hy
    have hc' := (g.counts hn hx hy (by linarith)).1
    by_contra! hf
    have he : binCount X x (x+d/4) = 0 := by simp [binCount,hf]
    rw [he,Nat.cast_zero] at hc'
    linarith
  · intro x y hx hy hxy
    let u := max 0 (y-2*d)
    have hu0 : 0 ≤ u := le_max_left _ _
    have hux : u ≤ x := max_le hx (by linarith)
    have huy : y ≤ u+2*d := by linarith [show y-2*d ≤ u from le_max_right _ _]
    have hu1 : u+2*d ≤ 1 := by
      unfold u
      rcases max_choice (0:ℝ) (y-2*d) with he|he <;> rw [he] <;> linarith
    have hle : binCount X x y ≤ binCount X u (u+2*d) := by
      unfold binCount
      apply Finset.sum_le_sum
      intro i _
      simp only [mem_Ioc]
      split_ifs <;> first | decide | grind
    apply hle.trans
    have he := (g.counts hn hu0 hu1 (by linarith)).2
    exact_mod_cast (show (binCount X u (u+2*d):ℝ) ≤ 2*(K:ℝ) by linarith)
  · unfold perBlock tilted budget slope spanBound err
    positivity
  intro i t path
  have ht := g.pairs (grid.lo i) (grid.hi i) (bn i) path
  linarith [left i]

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate.Pair
