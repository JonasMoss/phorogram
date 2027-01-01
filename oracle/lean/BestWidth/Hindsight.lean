module
public import BestWidth.Box
import Mathlib.Tactic

/-! Choosing the width and the price after seeing the true loss does not lower the limit. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {d p q s L ε : ℝ} {W : Path} {l : List Bin}

theorem limitCost_continuous (hq : |q| < 1/2) :
    ContinuousOn (fun z : ℝ × ℝ => limitCost z.1 z.2 q) region :=
  scaled_continuous (L := fun z => H z.1 z.2 q) (H_continuous hq)

theorem limitCost_deriv (d : ℝ) (hp : 0 ≤ p) :
    HasDerivAt (fun q => limitCost d p q) (unitRisk d p) 0 := (brownian_deriv (d^(3/2:ℝ)) hp).2.div_const d

theorem total_q (W : Path) (p q : ℝ) (l : List Bin) :
    total (cost W 1 p q) l = total (cost W 1 p 0) l+q*total (risk W 1) l := by
  induction l with
  | nil => simp [total]
  | cons e l ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]; unfold cost risk; ring

/-- Around each width and price, two tilts bound the loss of every fit from below. -/
theorem corner (hd : 0 < d) (hp : 0 ≤ p) (hε : 0 < ε) : ∃ q r : ℝ, 0 < q ∧ q ≤ 1/2 ∧ 0 < r ∧ r < d ∧
    bestUnitRisk-ε ≤ (limitCost (d-r) (max (p-r) 0) q-limitCost (d+r) (p+r) 0)/q := by
  have h1 := (limitCost_deriv d hp).tendsto_slope_zero_right
  have hK := bestUnitRisk_le hd hp
  obtain ⟨q,hq,hq0⟩ := ((h1.eventually_const_lt (show bestUnitRisk-ε < unitRisk d p by linarith)).and
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num))).exists
  have hq1 : |q| < 1/2 := by rw [abs_of_pos hq0.1]; linarith [hq0.2]
  rw [zero_add,smul_eq_mul,inv_mul_eq_div] at hq
  -- let the corners tend to (d,p)
  have c1 : Tendsto (fun r : ℝ => (d-r,max (p-r) 0)) (𝓝[>] 0) (𝓝[region] (d,p)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have : ContinuousAt (fun r : ℝ => (d-r,max (p-r) 0)) 0 := by fun_prop
      have h := this.tendsto
      simp only [sub_zero,max_eq_left hp] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hd] with r hr
      exact ⟨by change 0 < d-r; linarith [hr.2],le_max_right _ _⟩
  have c2 : Tendsto (fun r : ℝ => (d+r,p+r)) (𝓝[>] 0) (𝓝[region] (d,p)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have : ContinuousAt (fun r : ℝ => (d+r,p+r)) 0 := by fun_prop
      have h := this.tendsto
      simp only [add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : 0 < r := hr
      exact ⟨by change 0 < d+r; linarith,by change 0 ≤ p+r; linarith⟩
  have hz : ((d,p):ℝ × ℝ) ∈ region := ⟨hd,hp⟩
  have l1 := (limitCost_continuous hq1 _ hz).tendsto.comp c1
  have l2 := (limitCost_continuous (q := 0) (by norm_num) _ hz).tendsto.comp c2
  obtain ⟨r,hr,hr0⟩ := (((l1.sub l2).div_const q).eventually_const_lt hq |>.and (Ioo_mem_nhdsGT hd)).exists
  exact ⟨q,r,hq0.1,by linarith [hq0.2],hr0.1,hr0.2,hr.le⟩

/-- The error of the best cost at one width, price and tilt. -/
def err (d p q L : ℝ) (W : Path) : ℝ := |best d p q L W/L-limitCost d p q|

/-- The loss of a fit in the box around (d,p), for one path. -/
theorem corner_low {r d' p' : ℝ} (hr0 : 0 < r) (hr : r < d) (hq : 0 < q)
    (hc : bestUnitRisk-ε ≤ (limitCost (d-r) (max (p-r) 0) q-limitCost (d+r) (p+r) 0)/q)
    (hL : d+r ≤ L) (hd' : |d'-d| ≤ r) (hp' : |p'-p| ≤ r) (h0 : 0 ≤ p') (hf : NearBest s L W d' p' l) :
    bestUnitRisk-ε-(err (d-r) (max (p-r) 0) q L W+err (d+r) (p+r) 0 L W+s/L)/q ≤ total (risk W 1) l/L := by
  have hL0 : 0 < L := by linarith
  obtain ⟨a1,a2⟩ := abs_le.mp hd'
  obtain ⟨b1,b2⟩ := abs_le.mp hp'
  have g1 := hf.upper (d' := d+r) (p' := p+r) (by linarith) (by linarith) hL (by linarith)
  have g2 := best_le (d := d-r) (by linarith) (by linarith) (max (p-r) 0) q W (hf.1.mono (by linarith))
  have g3 : total (cost W 1 (max (p-r) 0) q) l ≤ total (cost W 1 p' q) l := by
    rw [price_split W _ q,price_split W p' q]
    have : max (p-r) 0*(l.length:ℝ) ≤ p'*l.length := by gcongr; exact max_le (by linarith) h0
    linarith
  rw [total_q W p'] at g3
  have e1 := neg_abs_le (best (d-r) (max (p-r) 0) q L W/L-limitCost (d-r) (max (p-r) 0) q)
  have e2 := le_abs_self (best (d+r) (p+r) 0 L W/L-limitCost (d+r) (p+r) 0)
  change -err _ _ _ _ _ ≤ _ at e1
  change _ ≤ err _ _ _ _ _ at e2
  have g4 : (best (d-r) (max (p-r) 0) q L W-best (d+r) (p+r) 0 L W-s)/L ≤ q*(total (risk W 1) l/L) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hL0.le
  rw [sub_div,sub_div] at g4
  have g5 : (limitCost (d-r) (max (p-r) 0) q-limitCost (d+r) (p+r) 0-
      (err (d-r) (max (p-r) 0) q L W+err (d+r) (p+r) 0 L W+s/L))/q ≤ total (risk W 1) l/L := by
    rw [div_le_iff₀ hq]; linarith
  rw [sub_div] at g5
  linarith

/-- The bins l are within s of the best score at some width in (0,L] and some price. -/
def Fitted (s L : ℝ) (W : Path) (l : List Bin) : Prop :=
  ∃ d p : ℝ, 0 < d ∧ d ≤ L ∧ 0 ≤ p ∧ NearBest s L W d p l

/-- The least loss per unit of length over all widths and prices and all fits within s of the best score.
Here `total (risk W 1) l` is the squared error of the histogram with bins l for Brownian motion with
slope one, noise plus bias. -/
def hindsight (s L : ℝ) (W : Path) : ℝ := sInf {z | ∃ l, Fitted s L W l ∧ total (risk W 1) l/L = z}

theorem Fitted.nonneg (hL : 0 < L) (h : Fitted s L W l) : 0 ≤ total (risk W 1) l/L := by
  obtain ⟨d,p,h1,_,_,h2⟩ := h
  exact div_nonneg (h2.1.risk_nonneg W h1) hL.le

theorem exact_fit (hd : 0 < d) (hL : d ≤ L) (hp : 0 ≤ p) (hs : 0 ≤ s) (W : Path) : ∃ l, Fitted s L W l ∧
    Wide d 0 L l ∧ total (cost W 1 p 0) l = best d p 0 L W := by
  obtain ⟨l,hl,he⟩ := best_attained' hd hL p 0 W
  exact ⟨l,⟨d,p,hd,hL,hp,hl,fun k hk => by rw [he]; linarith [best_le hd hL p 0 W hk]⟩,hl,he⟩

theorem hindsight_le (hL : 0 < L) (h : Fitted s L W l) : hindsight s L W ≤ total (risk W 1) l/L :=
  csInf_le ⟨0,by rintro _ ⟨k,hk,rfl⟩; exact hk.nonneg hL⟩ ⟨l,h,rfl⟩

theorem le_hindsight (hL : 0 < L) (hs : 0 ≤ s) {m : ℝ} (h : ∀ l, Fitted s L W l → m ≤ total (risk W 1) l/L) :
    m ≤ hindsight s L W := by
  obtain ⟨l,hl,_⟩ := exact_fit hL le_rfl le_rfl hs W (p := 0)
  refine le_csInf ⟨_,l,hl,rfl⟩ ?_
  rintro _ ⟨k,hk,rfl⟩; exact h k hk

end OracleCount.BestWidth
