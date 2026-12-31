module
public import BestCount.Noise
public import BestWidth.Charge
import Mathlib.Tactic

/-! The three bounds for all partitions at once: noise, cross term, and bias through the number of long bins. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestCount
open Penalised.Local BestWidth DropCuts

variable {W : Path} {γ d L e ε : ℝ} {l : List Bin}

/-- Λ = 2 log(1/d) -/
def logs (d : ℝ) : ℝ := 2*Real.log (1/d)

theorem logs_tendsto : Tendsto logs (𝓝[>] 0) atTop := by
  unfold logs
  simp only [one_div]
  exact (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).const_mul_atTop two_pos

theorem exp_logs (hd : 0 < d) (x : ℝ) : Real.exp (-(x*logs d/2)) = d^x := by
  rw [Real.rpow_def_of_pos hd,logs,one_div,Real.log_inv]; congr 1; ring

/-- The number of bins shorter than 1. -/
def short (l : List Bin) : ℝ := total (fun e => if e.2-e.1 < 1 then 1 else 0) l

/-- The number of bins of length at least 1. -/
def long (l : List Bin) : ℝ := total (fun e => if e.2-e.1 < 1 then 0 else 1) l

theorem short_nonneg (l : List Bin) : 0 ≤ short l :=
  List.sum_nonneg fun x hx => by obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx; split_ifs <;> norm_num

theorem long_nonneg (l : List Bin) : 0 ≤ long l :=
  List.sum_nonneg fun x hx => by obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx; split_ifs <;> norm_num

theorem short_add_long (l : List Bin) : short l+long l = l.length := by
  induction l with
  | nil => simp [short,long,total]
  | cons e l ih =>
    simp only [short,long,total,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    push_cast; rw [← ih]; split_ifs <;> ring

def level2 (e Λ : ℝ) (z : Bin) : ℝ := if z.2-z.1 < 1 then (1+e)*Λ else e*Λ

theorem level2_total (e Λ : ℝ) (l : List Bin) : total (level2 e Λ) l = (1+e)*Λ*short l+e*Λ*long l := by
  induction l with
  | nil => simp [short,long,total]
  | cons z l ih =>
    simp only [short,long,total,level2,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]; split_ifs <;> ring

private theorem half_sum (s : Finset ℕ) : ∑ k ∈ s, (1/2:ℝ)^k ≤ 2 := by
  have h : Summable fun k : ℕ => (1/2:ℝ)^k := summable_geometric_two
  exact (h.sum_le_tsum s fun k _ => by positivity).trans_eq tsum_geometric_two

private theorem long_sum (n : ℕ) : ∀ d : ℝ, 0 < d → ∑ k ∈ Finset.range n, (if 2^(k+1)*d ≤ 1 then 0 else 1/(2^k*d)) ≤ 4 := by
  induction n with
  | zero => intro d _; simp
  | succ n ih =>
    intro d hd
    rcases le_or_gt (2*d) 1 with h|h
    · rw [Finset.sum_range_succ']
      have e : ∀ k ∈ Finset.range n, (if 2^(k+1+1)*d ≤ 1 then 0 else 1/(2^(k+1)*d)) =
          (if 2^(k+1)*(2*d) ≤ 1 then (0:ℝ) else 1/(2^k*(2*d))) := fun k _ => by
        rw [show (2:ℝ)^(k+1+1)*d = 2^(k+1)*(2*d) by ring,show (2:ℝ)^(k+1)*d = 2^k*(2*d) by ring]
      rw [Finset.sum_congr rfl e]
      have := ih (2*d) (by positivity)
      simpa [h] using this
    · have h1 : ∀ k ∈ Finset.range (n+1), (if 2^(k+1)*d ≤ 1 then 0 else 1/(2^k*d)) ≤ 1/d*(1/2)^k := fun k _ => by
        have : 1/(2^k*d) = 1/d*(1/2)^k := by rw [one_div_pow]; field_simp
        split_ifs
        · positivity
        · exact this.le
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum]
      have : 1/d ≤ 2 := by rw [div_le_iff₀ hd]; linarith
      calc 1/d*∑ k ∈ Finset.range (n+1), (1/2:ℝ)^k ≤ 2*2 := by gcongr; exact half_sum _
        _ = 4 := by norm_num

theorem noise_bound (he : 0 < e) (he' : e ≤ 1/2) (hε : 0 < ε) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ L : ℝ, 0 ≤ L →
    ∃ Y : Path → ℝ, Integrable Y wiener ∧ (∀ W, 0 ≤ Y W) ∧ ∫ W, Y W ∂wiener ≤ ε*L ∧
      ∀ W l, BestWidth.Wide d 0 L l → total (noise W) l ≤ (1+e)*logs d*short l+e*logs d*long l+Y W := by
  set γ := 1-e/2
  have h0 : 0 < γ := by simp only [γ]; linarith
  have h1 : γ < 1 := by simp only [γ]; linarith
  have hx : 0 < γ*(1+e)-1 := by simp only [γ]; nlinarith
  set M := 4/γ*mass γ
  have hM : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun V => (Real.exp_pos _).le)
  have t (x : ℝ) (hx : 0 < x) : Tendsto (fun d : ℝ => d^x) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 x (.inr hx.le)).tendsto
    rw [Real.zero_rpow hx.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t1 : Tendsto (fun d : ℝ => M*(2*d^(γ*(1+e)-1)+4*d^(γ*e))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((t _ hx).const_mul 2).add ((t (γ*e) (by positivity)).const_mul 4)).const_mul M
  filter_upwards [t1.eventually_lt_const hε,self_mem_nhdsWithin,logs_tendsto.eventually (eventually_ge_atTop 0)]
    with d h2 hd hΛ L hL
  have hd : 0 < d := hd
  let c (k : ℕ) : ℝ := if 2^(k+1)*d ≤ 1 then (1+e)*logs d else e*logs d
  obtain ⟨iY,mY⟩ := noiseSum_mean (c := c) h0 h1 hd hL
  refine ⟨noiseSum γ d c L,iY,fun W => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ =>
    cellCharge_nonneg h0 k j W,mY.trans ?_,fun W l hl => ?_⟩
  · have term (k : ℕ) : Real.exp (-(γ*c k/2))/(2^k*d) ≤
        d^(γ*(1+e)-1)*(1/2)^k+d^(γ*e)*(if 2^(k+1)*d ≤ 1 then 0 else 1/(2^k*d)) := by
      simp only [c]
      split_ifs with h
      · rw [← mul_assoc,exp_logs hd,mul_zero,add_zero,Real.rpow_sub_one hd.ne',one_div_pow]
        apply le_of_eq; field_simp
      · rw [← mul_assoc,exp_logs hd]
        have : 0 ≤ d^(γ*(1+e)-1)*(1/2)^k := by positivity
        have e2 : d^(γ*e)/(2^k*d) = d^(γ*e)*(1/(2^k*d)) := by ring
        linarith
    have sum : ∑ k ∈ scales d L, Real.exp (-(γ*c k/2))/(2^k*d) ≤ 2*d^(γ*(1+e)-1)+4*d^(γ*e) := by
      refine (Finset.sum_le_sum fun k _ => term k).trans ?_
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      have s1 := half_sum (scales d L)
      have s2 : ∑ k ∈ scales d L, (if 2^(k+1)*d ≤ 1 then 0 else 1/(2^k*d)) ≤ 4 := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => ?_)
          (long_sum (⌊L/d⌋₊+1) d hd)
        split_ifs <;> positivity
      have p1 : 0 ≤ d^(γ*(1+e)-1) := by positivity
      have p2 : 0 ≤ d^(γ*e) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left s1 p1,mul_le_mul_of_nonneg_left s2 p2]
    calc M*L*∑ k ∈ scales d L, Real.exp (-(γ*c k/2))/(2^k*d) ≤ M*L*(2*d^(γ*(1+e)-1)+4*d^(γ*e)) := by gcongr
      _ = M*(2*d^(γ*(1+e)-1)+4*d^(γ*e))*L := by ring
      _ ≤ ε*L := by gcongr
  · have := noise_le_sum (W := W) (c := c) (t := level2 e (logs d)) h0 hd (fun a b k hk1 hk2 => ?_) hl
    · rwa [level2_total] at this
    · simp only [c,level2]
      split_ifs with g1 g2 g2
      · exact le_rfl
      · linarith
      · nlinarith
      · exact le_rfl

/-! ### The cross term -/

def half (r : ℝ) (W : Path) : Path := ⟨fun x => r*W x,by fun_prop⟩

theorem cross_half (r : ℝ) (W : Path) (z : Bin) : cross (half r W) 1 z = r*cross W 1 z := by
  simp only [cross,half,ContinuousMap.coe_mk,intervalIntegral.integral_const_mul]; ring

theorem osc_half {r : ℝ} (hr : 0 ≤ r) (W : Path) : osc (half r W) = r*osc W := by
  unfold osc
  rw [Real.mul_iSup_of_nonneg hr]
  refine iSup_congr fun x => ?_
  change |r*W x-r*W 0| = _
  rw [← mul_sub,abs_mul,abs_of_nonneg hr]

theorem total_abs (F : Bin → ℝ) (l : List Bin) : |total F l| ≤ total (fun z => |F z|) l := by
  induction l with
  | nil => simp [total]
  | cons z l ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    exact (abs_add_le _ _).trans (by linarith)

theorem cross_sum (V : Path) (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a) (h : BestWidth.Wide d a L l) :
    2*total (fun z => |cross V 1 z|) l ≤ total (Penalised.Local.bias 1) l/4+(toll V L-toll V a) := by
  induction h with
  | nil => simp [total]
  | @cons a b L l hab _ ih =>
    have h1 := cross_toll V ha (show a < b by linarith)
    have h2 := ih (by linarith)
    simp only [total,List.map_cons,List.sum_cons] at h2 ⊢
    linarith

theorem step_half {r : ℝ} (hr : 0 ≤ r) (W : Path) (i : ℕ) : stepOsc (half r W) i = r*stepOsc W i := by
  have : shift i (half r W) = half r (shift i W) := by
    ext x; change r*W _-r*W _ = r*(W _-W _); ring
  unfold stepOsc; rw [this,osc_half hr]

theorem toll_half {r x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (W : Path) : toll (half r W) x ≤ r^2*toll W x := by
  have h0 : 0 ≤ r := by linarith
  have ea (j : ℕ) : around (half r W) j = r*around W j := by unfold around; simp only [step_half h0]; ring
  have el : line (half r W) x = r*line W x := by
    unfold line; simp only [ea,← Finset.mul_sum]; ring
  have eq : account (half r W) x = r^2*account W x := by
    unfold account prefixSq; simp only [step_half h0,mul_pow,← Finset.mul_sum]; ring
  have hj (j : ℕ) : 0 ≤ around W j := by
    unfold around; linarith [step_nonneg W (j-1),step_nonneg W j,step_nonneg W (j+1)]
  have hl : 0 ≤ line W x := add_nonneg (Finset.sum_nonneg fun j _ => hj j)
    (mul_nonneg (by linarith [Nat.floor_le hx]) (hj _))
  unfold toll; rw [el,eq]
  nlinarith [mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ r-1)) hl]

/-- The cross terms of all partitions, up to a small part of the bias. -/
theorem cross_bound (he : 0 < e) (he' : e ≤ 1/4) : ∃ C ≥ 0, ∀ᶠ L : ℝ in atTop,
    ∃ Y : Path → ℝ, Integrable Y wiener ∧ (∀ W, 0 ≤ Y W) ∧ ∫ W, Y W ∂wiener ≤ C*L ∧
      ∀ W d l, 0 < d → BestWidth.Wide d 0 L l →
        |2*total (cross W 1) l| ≤ e*total (Penalised.Local.bias 1) l+Y W := by
  obtain ⟨C,hC,hD⟩ := toll_dom
  set r := 1/(4*e)
  have hr : 1 ≤ r := (one_le_div (by positivity)).mpr (by linarith)
  have hr0 : 0 < r := by linarith
  refine ⟨r*C,by positivity,?_⟩
  filter_upwards [hD,eventually_gt_atTop 0] with L ⟨Y,h1,h2,h3⟩ hL
  have h0 (W : Path) : toll W L ≤ L*Y W := by have := h2 W; rw [div_le_iff₀ hL] at this; linarith
  refine ⟨fun W => r*(L*Y W),(h1.const_mul L).const_mul r,fun W =>
    mul_nonneg hr0.le ((toll_nonneg W hL.le).trans (h0 W)),?_,fun W d l hd hl => ?_⟩
  · rw [integral_const_mul,integral_const_mul]
    calc r*(L*∫ W, Y W ∂wiener) ≤ r*(L*C) := by gcongr
      _ = _ := by ring
  · have g1 := cross_sum (half r W) hd le_rfl hl
    have g2 := toll_half hr hL.le W
    have g3 := toll_nonneg (half r W) le_rfl
    have g4 : total (fun z => |cross (half r W) 1 z|) l = r*total (fun z => |cross W 1 z|) l := by
      simp only [cross_half,abs_mul,abs_of_pos hr0,total]
      exact List.sum_map_mul_left (f := fun z => |cross W 1 z|) (r := r) (l := l)
    have g5 := total_abs (cross W 1) l
    rw [g4] at g1
    rw [abs_mul,abs_two]
    have g6 : r*(4*e) = 1 := by simp only [r]; field_simp
    have g7 : r^2*toll W L ≤ r^2*(L*Y W) := by gcongr; exact h0 W
    have g8 : r*(2*total (fun z => |cross W 1 z|) l) ≤ r*(e*total (Penalised.Local.bias 1) l+r*(L*Y W)) := by
      have : r*(e*total (Penalised.Local.bias 1) l) = total (Penalised.Local.bias 1) l/4 := by
        linear_combination (total (Penalised.Local.bias 1) l/4)*g6
      nlinarith
    have := le_of_mul_le_mul_left g8 hr0
    linarith

/-! ### The bias -/

/-- Jensen's inequality in the form of tangents, for the long bins. -/
theorem bias_low (hd : 0 < d) {a : ℝ} (h : BestWidth.Wide d a L l) {x : ℝ} (hx : 0 ≤ x) :
    x^2/4*(L-a-short l)-x^3/6*long l ≤ total (Penalised.Local.bias 1) l := by
  induction h with
  | nil => simp [total,short,long]
  | @cons a b L l hab _ ih =>
    simp only [total,short,long,List.map_cons,List.sum_cons,Penalised.Local.bias,one_pow,one_mul] at ih ⊢
    have h0 : 0 < b-a := by linarith
    split_ifs with h1
    · have : 0 ≤ (b-a)^3/12 := by positivity
      nlinarith [sq_nonneg x]
    · have : 0 ≤ (b-a-x)^2*(b-a+2*x) := by positivity
      nlinarith

theorem cost_parts (W : Path) (l : List Bin) :
    total (cost W 1 0 0) l = total (Penalised.Local.bias 1) l-total (noise W) l+2*total (cross W 1) l := by
  induction l with
  | nil => simp [total]
  | cons z l ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]; unfold cost; ring

theorem risk_parts (W : Path) (l : List Bin) :
    total (risk W 1) l = total (Penalised.Local.bias 1) l+total (noise W) l := by
  induction l with
  | nil => simp [total]
  | cons z l ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]; unfold risk; ring

end OracleCount.BestCount
