module
public import BestWidth.Real
public import BestWidth.Identity
public import Penalised.ClockLaw
import Mathlib.Tactic

/-! Fits with a least width d. Brownian scaling turns them into fits with least width one. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {θ d p q L : ℝ}

/-- The bins of l fill [a,b] and have widths at least d. -/
inductive Wide (d : ℝ) : ℝ → ℝ → List Bin → Prop
  | nil (a : ℝ) : Wide d a a []
  | cons {a b c : ℝ} {l : List Bin} (hab : a+d ≤ b) (tail : Wide d b c l) : Wide d a c ((a,b)::l)

theorem Wide.mono {d' a b : ℝ} {l : List Bin} (h : Wide d a b l) (hd : d' ≤ d) : Wide d' a b l := by
  induction h with
  | nil => exact .nil _
  | cons hab _ ih => exact .cons (by linarith) ih

theorem Wide.le {a b : ℝ} {l : List Bin} (h : Wide d a b l) (hd : 0 ≤ d) : a ≤ b := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ ih => linarith

/-- The path in units of d. -/
def dil (d : ℝ) (W : Path) : Path := ⟨fun x => (W (d*max x 0)-W 0)/√d,by fun_prop⟩

theorem dil_law (hd : 0 < d) : MeasurePreserving (dil d) wiener wiener := by
  have hm : Measurable (dil d) := ContinuousMap.measurable_iff_eval.mpr fun x =>
    ((ContinuousMap.measurable_eval (d*max x 0)).sub (ContinuousMap.measurable_eval (0:ℝ))).div_const _
  refine ⟨hm,?_⟩
  have h1 := scaledPath_map wiener_brownian (s := 0) le_rfl hd
  have h2 := scaledPath_aemeasurable wiener_brownian (s := 0) le_rfl hd
  have h3 := (stationary_shift 0).map_eq
  nth_rw 1 [← h1] at h3
  rw [AEMeasurable.map_map_of_aemeasurable (stationary_shift 0).measurable.aemeasurable h2] at h3
  refine Eq.trans (Measure.map_congr ?_) h3
  filter_upwards [scaledPath_ae wiener_brownian (s := 0) le_rfl hd] with W hW
  ext x
  have g1 := hW (max x 0) (le_max_right _ _)
  have g2 := hW 0 le_rfl
  simp only [zero_add,mul_zero,Real.toNNReal_zero,NNReal.coe_zero,sub_self,zero_div] at g1 g2
  rw [Real.coe_toNNReal _ (mul_nonneg hd.le (le_max_right _ _))] at g1
  simp only [Function.comp_apply,shift,ContinuousMap.coe_mk,Nat.cast_zero,add_zero,dil]
  rw [g1,g2,sub_zero]

def scaleBin (d : ℝ) (e : Bin) : Bin := (d*e.1,d*e.2)

theorem cost_dil (θ : ℝ) (hd : 0 < d) (W : Path) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hab' : a ≠ b) :
    cost W θ p q (scaleBin d (a,b)) = cost (dil d W) (d^(3/2:ℝ)*θ) p q (a,b) := by
  have hs : 0 < √d := Real.sqrt_pos.mpr hd
  have hs2 : √d*√d = d := Real.mul_self_sqrt hd.le
  have hb : 0 ≤ b := ha.trans hab
  have hL : b-a ≠ 0 := sub_ne_zero.mpr hab'.symm
  have e1 : d^(3/2:ℝ) = d*√d := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_one_add' hd.le (by norm_num)]; norm_num
  have e2 : (∫ x in a..b, dil d W x) = ((∫ x in d*a..d*b, W x)/d-(b-a)*W 0)/√d := by
    have : (∫ x in a..b, dil d W x) = ∫ x in a..b, (W (d*x)-W 0)/√d := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hab] at hx
      simp [dil,max_eq_left (ha.trans hx.1)]
    rw [this,intervalIntegral.integral_div,intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const,
      intervalIntegral.integral_const,intervalIntegral.integral_comp_mul_left _ hd.ne',smul_eq_mul,smul_eq_mul]
    ring
  unfold cost bias noise cross scaleBin
  simp only [e2]
  simp only [dil,ContinuousMap.coe_mk,max_eq_left ha,max_eq_left hb,e1]
  have e3 : d*b-d*a = d*(b-a) := by ring
  rw [e3]
  generalize (∫ x in d*a..d*b, W x) = I
  have e4 : ((W (d*b)-W 0)/√d-(W (d*a)-W 0)/√d)^2/(b-a) = (W (d*b)-W (d*a))^2/(d*(b-a)) := by
    rw [← sub_div,div_pow,sq √d,hs2]; field_simp; ring
  have e5 : d*√d*((b-a)*((W (d*a)-W 0)/√d+(W (d*b)-W 0)/√d)/2-(I/d-(b-a)*W 0)/√d) =
      d*(b-a)*(W (d*a)+W (d*b))/2-I := by
    field_simp; ring
  have e6 : (d*√d*θ)^2 = d^3*θ^2 := by rw [mul_pow,mul_pow,sq √d,hs2]; ring
  have e7 (x : ℝ) : d*√d*θ*x = θ*(d*√d*x) := by ring
  rw [e4,e7,e5,e6]
  ring

theorem Tiles.wide (θ : ℝ) (hd : 0 < d) (W : Path) (p q : ℝ) {a b : ℝ} {l : List Bin} (h : Tiles a b l) (ha : 0 ≤ a) :
    Wide d (d*a) (d*b) (l.map (scaleBin d)) ∧
      total (cost W θ p q) (l.map (scaleBin d)) = total (cost (dil d W) (d^(3/2:ℝ)*θ) p q) l := by
  induction h with
  | nil => exact ⟨.nil _,rfl⟩
  | @cons a b c l hab _ ih =>
    obtain ⟨h1,h2⟩ := ih (by linarith)
    refine ⟨.cons (by nlinarith) h1,?_⟩
    simp only [total,List.map_cons,List.sum_cons] at h2 ⊢
    rw [h2,cost_dil θ hd W ha (by linarith) (by linarith)]

theorem Wide.tiles (hd : 0 < d) {a b : ℝ} {l : List Bin} (h : Wide d a b l) :
    ∃ k, Tiles (a/d) (b/d) k ∧ k.map (scaleBin d) = l := by
  induction h with
  | nil => exact ⟨[],.nil _,rfl⟩
  | @cons a b c l hab _ ih =>
    obtain ⟨k,h1,h2⟩ := ih
    refine ⟨(a/d,b/d)::k,.cons ?_ h1,?_⟩
    · rw [← sub_nonneg]
      have : b/d-(a/d+1) = (b-(a+d))/d := by field_simp
      rw [this]; exact div_nonneg (by linarith) hd.le
    · simp only [List.map_cons,h2,scaleBin]
      rw [mul_div_cancel₀ _ hd.ne',mul_div_cancel₀ _ hd.ne']

/-- The least total cost at slope θ over all bins on [0,L] of width at least d. -/
def bestAt (θ d p q L : ℝ) (W : Path) : ℝ := least (d^(3/2:ℝ)*θ) p q (L/d) (dil d W)

theorem bestAt_attained (θ : ℝ) (hd : 0 < d) (hL : d ≤ L) (p q : ℝ) (W : Path) :
    ∃ l, Wide d 0 L l ∧ total (cost W θ p q) l = bestAt θ d p q L W := by
  obtain ⟨l,hl,he⟩ := least_attained (d^(3/2:ℝ)*θ) p q ((one_le_div hd).mpr hL) (dil d W)
  obtain ⟨h1,h2⟩ := Tiles.wide θ hd W p q hl le_rfl
  rw [mul_zero,mul_div_cancel₀ _ hd.ne'] at h1
  exact ⟨_,h1,h2.trans he⟩

theorem bestAt_le (θ : ℝ) (hd : 0 < d) (hL : d ≤ L) (p q : ℝ) (W : Path) {l : List Bin} (hl : Wide d 0 L l) :
    bestAt θ d p q L W ≤ total (cost W θ p q) l := by
  obtain ⟨k,h1,rfl⟩ := hl.tiles hd
  rw [zero_div] at h1
  rw [(Tiles.wide θ hd W p q h1 le_rfl).2]
  exact least_le _ _ _ ((one_le_div hd).mpr hL) _ h1

theorem bestAt_l1 (θ : ℝ) (hd : 0 < d) (hp : 0 ≤ p) (hq : |q| ≤ 1/2) {ε : ℝ} (hε : 0 < ε) :
    Dom (fun L W => |bestAt θ d p q L W/L-H (d^(3/2:ℝ)*θ) p q/d|) ε := by
  have h := least_l1 (d^(3/2:ℝ)*θ) hp hq (mul_pos hd hε)
  have h1 := (tendsto_id.atTop_div_const hd).eventually h
  filter_upwards [h1,eventually_gt_atTop 0] with L ⟨Y,g1,g2,g3⟩ hL
  refine ⟨fun W => Y (dil d W)/d,((dil_law hd).integrable_comp_of_integrable g1).div_const d,fun W => ?_,?_⟩
  · have := g2 (dil d W)
    rw [le_div_iff₀ hd]
    refine le_trans (le_of_eq ?_) this
    simp only [id]
    have ha (t : ℝ) : |t| *d = |t*d| := by rw [abs_mul,abs_of_pos hd]
    rw [ha]
    congr 1
    unfold bestAt
    field_simp
  · rw [integral_div,div_le_iff₀ hd]
    have hm : AEStronglyMeasurable Y (wiener.map (dil d)) := by
      rw [(dil_law hd).map_eq]; exact g1.aestronglyMeasurable
    have := integral_map (dil_law hd).measurable.aemeasurable hm
    rw [(dil_law hd).map_eq] at this
    rw [← this]; linarith

/-- The least total cost at slope one. -/
def best (d p q L : ℝ) (W : Path) : ℝ := bestAt 1 d p q L W

theorem best_attained' (hd : 0 < d) (hL : d ≤ L) (p q : ℝ) (W : Path) :
    ∃ l, Wide d 0 L l ∧ total (cost W 1 p q) l = best d p q L W := bestAt_attained 1 hd hL p q W

theorem best_le (hd : 0 < d) (hL : d ≤ L) (p q : ℝ) (W : Path) {l : List Bin} (hl : Wide d 0 L l) :
    best d p q L W ≤ total (cost W 1 p q) l := bestAt_le 1 hd hL p q W hl

theorem best_l1 (hd : 0 < d) (hp : 0 ≤ p) (hq : |q| ≤ 1/2) {ε : ℝ} (hε : 0 < ε) :
    Dom (fun L W => |best d p q L W/L-H (d^(3/2:ℝ)) p q/d|) ε := by
  have h := bestAt_l1 1 hd hp hq hε
  simp only [mul_one] at h
  exact h

end OracleCount.BestWidth
