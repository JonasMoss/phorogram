module

public import PseudoRegular.MergeOverlap
import Mathlib.Tactic

/-!
# A bound on local Lipschitz constants of merge-stable interpolants

For a bin-priced competitor, the adjacent merge inequality says that its
slopes are 1-Lipschitz at bin centers. Short bins may be compared to the
energy on the whole unit cell. Long bins contribute at least a full unit
of their own slope energy on the cell enlarged by one on each side.
-/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open AlmostSure

variable {B : Bins} {s L x u v : ℝ} {e f : ℝ × ℝ} {W : ℝ → ℝ}

/-- Merging any adjacent pair cannot lower the cost at bin price s. -/
def MergeStable (s : ℝ) (W : ℝ → ℝ) (B : Bins) : Prop :=
  ∀ e ∈ B, ∀ f ∈ B, e.2 = f.1 →
    pathCost 1 1 1 W e + pathCost 1 1 1 W f + s ≤ pathCost 1 1 1 W (e.1,f.2)

def binCenter (e : ℝ × ℝ) := (e.1 + e.2) / 2

private theorem merge_difference (W : ℝ → ℝ) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    pathCost 1 1 1 W (a,c) - pathCost 1 1 1 W (a,b) - pathCost 1 1 1 W (b,c) =
      ((b-a)*(c-b)/(c-a)) * (((c-a)/2)^2 - (binSlope W (a,b)-binSlope W (b,c))^2) := by
  have h1 := sub_pos.mpr hab
  have h2 := sub_pos.mpr hbc
  have h3 := sub_pos.mpr (hab.trans hbc)
  simp only [pathCost,one_pow,one_mul,mul_one,binSlope]
  field_simp
  ring

theorem MergeStable.adjacent (hm : MergeStable s W B) (hs : 0 ≤ s)
    (hb : PartOn 0 L B) (he : e ∈ B) (hf : f ∈ B) (hef : e.2 = f.1) :
    |binSlope W e - binSlope W f| ≤ binCenter f - binCenter e := by
  obtain ⟨a,b⟩ := e
  obtain ⟨d,c⟩ := f
  change b = d at hef
  subst d
  have hab : a < b := (hb.proper _ he).2.1
  have hbc : b < c := (hb.proper _ hf).2.1
  have hx := hm _ he _ hf rfl
  have hy : 0 ≤ pathCost 1 1 1 W (a,c) - pathCost 1 1 1 W (a,b) - pathCost 1 1 1 W (b,c) := by
    simp only at hx
    linarith
  rw [merge_difference W hab hbc] at hy
  have hp := div_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbc))
    (sub_pos.mpr (hab.trans hbc))
  have hle := sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hp).mp hy)
  simp only [binCenter]
  rw [show (b+c)/2-(a+b)/2 = (c-a)/2 by ring]
  exact abs_le_of_sq_le_sq hle (by linarith)

theorem MergeStable.center_le (hm : MergeStable s W B) (hs : 0 ≤ s)
    (hb : PartOn 0 L B) (he : e ∈ B) (hf : f ∈ B) (hef : e.1 ≤ f.1) :
    |binSlope W e - binSlope W f| ≤ binCenter f - binCenter e := by
  by_contra hn
  let S := B.filter fun g => g.1 ≤ f.1 ∧
    binCenter f - binCenter g < |binSlope W g - binSlope W f|
  have hm' : e ∈ S := Finset.mem_filter.mpr ⟨he,hef,not_le.mp hn⟩
  obtain ⟨g,hg,hl⟩ := Finset.exists_max_image S Prod.fst ⟨e,hm'⟩
  obtain ⟨hg,hg1,hg2⟩ := Finset.mem_filter.mp hg
  have h1 := (hb.proper _ hg).2.1
  have h2 := (hb.proper _ hf).2.1
  have h3 : g.2 ≤ f.1 := by
    rcases hb.sep g hg f hf with rfl|h|h
    · simp at hg2
    · exact h
    exact (h2.not_ge (h.trans hg1)).elim
  obtain ⟨k,hk,hkl,_⟩ := (hb.right_of hg).covers g.2
    ⟨le_rfl,h3.trans_lt (h2.trans_le (hb.proper _ hf).2.2)⟩
  obtain ⟨hk,hkr⟩ := Finset.mem_filter.mp hk
  have heq := le_antisymm hkr hkl
  have hadj := hm.adjacent hs hb hg hk heq
  have hlt : binCenter f - binCenter k < |binSlope W k - binSlope W f| := by
    linarith [abs_sub_le (binSlope W g) (binSlope W k) (binSlope W f)]
  exact (h1.trans_le hkr).not_ge (hl k (Finset.mem_filter.mpr ⟨hk,hkl.trans h3,hlt⟩))

theorem MergeStable.center (hm : MergeStable s W B) (hs : 0 ≤ s)
    (hb : PartOn 0 L B) (he : e ∈ B) (hf : f ∈ B) :
    |binSlope W e - binSlope W f| ≤ |binCenter e - binCenter f| := by
  rcases le_total e.1 f.1 with h|h
  · rw [abs_sub_comm (binCenter e)]
    exact (hm.center_le hs hb he hf h).trans (le_abs_self _)
  rw [abs_sub_comm (binSlope W e)]
  exact (hm.center_le hs hb hf he h).trans (le_abs_self _)

private theorem short_bin_slope (hm : MergeStable s W B) (hs : 0 ≤ s)
    (hb : PartOn 0 L B) (he : e ∈ B) (hf : f ∈ B)
    (he1 : e.1 < x+1) (he2 : x < e.2) (he3 : e.2-e.1 ≤ 1)
    (hf1 : f.1 < x+1) (hf2 : x < f.2) :
    binSlope W e ^ 2 ≤ 9 + (2 * binSlope W f ^ 2 + (f.2-f.1)^2) := by
  have h := hm.center hs hb he hf
  have h1 : |binCenter e - binCenter f| ≤ (3 + (f.2-f.1))/2 := by
    simp only [binCenter,abs_le]
    constructor <;> linarith
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (h.trans h1) 2
  rw [sq_abs] at h2
  nlinarith [sq_nonneg (binSlope W e - 2 * binSlope W f),sq_nonneg (3-(f.2-f.1))]

def mergeWeight (W : ℝ → ℝ) (e : ℝ × ℝ) :=
  2 * binSlope W e ^ 2 + (e.2-e.1)^2

private theorem mergeWeight_nonneg (W : ℝ → ℝ) (e : ℝ × ℝ) : 0 ≤ mergeWeight W e := by
  unfold mergeWeight
  positivity

/-- Explicit Lipschitz bound on the cell [x,x+1]. -/
def mergeLip (B : Bins) (W : ℝ → ℝ) (x : ℝ) :=
  √(9 + ∑ e ∈ B, binWeight e (x-1) (x+2) * mergeWeight W e)

theorem mergeLip_nonneg (B : Bins) (W : ℝ → ℝ) (x : ℝ) : 0 ≤ mergeLip B W x :=
  Real.sqrt_nonneg _

private theorem mergeLip_sq (B : Bins) (W : ℝ → ℝ) (x : ℝ) :
    mergeLip B W x ^ 2 = 9 + ∑ e ∈ B, binWeight e (x-1) (x+2) * mergeWeight W e :=
  Real.sq_sqrt (add_nonneg (by norm_num) (Finset.sum_nonneg fun e _ =>
    mul_nonneg (binWeight_nonneg e (by linarith)) (mergeWeight_nonneg W e)))

theorem MergeStable.slope_le (hm : MergeStable s W B) (hs : 0 ≤ s)
    (hb : PartOn 0 L B) (hl : 0 ≤ x) (hr : x+1 ≤ L)
    (he : e ∈ B) (he1 : e.1 < x+1) (he2 : x < e.2) :
    |binSlope W e| ≤ mergeLip B W x := by
  refine abs_le_of_sq_le_sq ?_ (mergeLip_nonneg _ _ _)
  rw [mergeLip_sq]
  rcases le_total 1 (e.2-e.1) with hlong|hshort
  · have h1 : 1 ≤ binWeight e (x-1) (x+2) := binWeight_wide_ge_one he1 he2 hlong
    have h2 : binSlope W e ^ 2 ≤ mergeWeight W e := by
      unfold mergeWeight; nlinarith [sq_nonneg (e.2-e.1),sq_nonneg (binSlope W e)]
    refine le_trans ?_ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 9))
    refine le_trans ?_ (Finset.single_le_sum (f := fun f =>
      binWeight f (x-1) (x+2) * mergeWeight W f)
      (fun f _ => mul_nonneg (binWeight_nonneg _ (by linarith)) (mergeWeight_nonneg W f)) he)
    exact h2.trans (le_mul_of_one_le_left (mergeWeight_nonneg _ _) h1)
  have hw : ∑ f ∈ B, binWeight f x (x+1) = 1 := by
    rw [binWeight_sum hb hl (by linarith) hr,add_sub_cancel_left]
  have h1 : ∑ f ∈ B, binWeight f x (x+1) * (binSlope W e ^ 2 - 9) ≤
      ∑ f ∈ B, binWeight f (x-1) (x+2) * mergeWeight W f := by
    refine Finset.sum_le_sum fun f hf => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (binWeight_le f (show x-1 ≤ x by linarith) (show x+1 ≤ x+2 by linarith))
      (mergeWeight_nonneg W f))
    rcases (binWeight_nonneg f (show x ≤ x+1 by linarith)).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    obtain ⟨h2,h3⟩ := binWeight_pos (hb.proper _ hf).2.1.le h
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr
      (short_bin_slope hm hs hb he hf he1 he2 hshort h2 h3)) h.le
  rw [← Finset.sum_mul,hw,one_mul] at h1
  exact sub_le_iff_le_add'.mp h1

private theorem mergeCurve_lip_le (hm : MergeStable s W B) (hs : 0 ≤ s)
    (hb : PartOn 0 L B) (hl : 0 ≤ x) (hr : x+1 ≤ L) (hu : x ≤ u) (hv : v ≤ x+1)
    (huv : u ≤ v) :
    |mergeCurve B W v - mergeCurve B W u| ≤ mergeLip B W x * |v-u| := by
  rw [mergeCurve_sub,abs_of_nonneg (sub_nonneg.mpr huv),mul_comm (mergeLip B W x),
    ← binWeight_sum hb (hl.trans hu) huv (hv.trans hr),Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
  rw [abs_mul,abs_of_nonneg (binWeight_nonneg e huv)]
  rcases (binWeight_nonneg e huv).eq_or_lt with hw|hw
  · rw [← hw,zero_mul,zero_mul]
  obtain ⟨h1,h2⟩ := binWeight_pos (hb.proper _ he).2.1.le hw
  exact mul_le_mul_of_nonneg_left
    (hm.slope_le hs hb hl hr he (h1.trans_le hv) (hu.trans_lt h2)) hw.le

theorem MergeStable.lip (hm : MergeStable s W B) (hs : 0 ≤ s)
    (hb : PartOn 0 L B) (hl : 0 ≤ x) (hr : x+1 ≤ L)
    (hu : u ∈ Icc x (x+1)) (hv : v ∈ Icc x (x+1)) :
    |mergeCurve B W u - mergeCurve B W v| ≤ mergeLip B W x * |u-v| := by
  rcases le_total v u with h|h
  · exact mergeCurve_lip_le hm hs hb hl hr hv.1 hu.2 h
  rw [abs_sub_comm,abs_sub_comm u]
  exact mergeCurve_lip_le hm hs hb hl hr hu.1 hv.2 h

theorem MergeStable.lipschitzOn (hm : MergeStable s W B) (hs : 0 ≤ s)
    (hb : PartOn 0 L B) (hl : 0 ≤ x) (hr : x+1 ≤ L) :
    LipschitzOnWith (mergeLip B W x).toNNReal (mergeCurve B W) (Icc x (x+1)) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (mergeLip_nonneg _ _ _)]
  exact hm.lip hs hb hl hr hu hv

private theorem mergeWeight_le_cost (W : ℝ → ℝ) (he : e.1 < e.2) :
    3 * (e.2-e.1) * mergeWeight W e ≤ 36 * pathCost 1 1 1 W e := by
  have hp := sub_pos.mpr he
  have heq : (e.2-e.1) * binSlope W e ^ 2 = (W e.2-W e.1)^2/(e.2-e.1) := by
    unfold binSlope
    field_simp
  have hn := div_nonneg (sq_nonneg (W e.2-W e.1)) hp.le
  simp only [mergeWeight,pathCost,one_pow,one_mul,mul_one]
  linarith

/-- Sum of squared local bounds, in terms of the unpriced objective. -/
theorem mergeLip_sum (hb : PartOn 0 L B) (W : ℝ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, mergeLip B W i ^ 2 ≤
      9 * N + 36 * ∑ e ∈ B, pathCost 1 1 1 W e := by
  simp_rw [mergeLip_sq]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm _ 9,
    Finset.sum_comm,Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun e he => ?_)
  rw [← Finset.sum_mul]
  have h := (hb.proper _ he).2.1
  exact (mul_le_mul_of_nonneg_right (binWeight_sum_wide h.le N)
    (mergeWeight_nonneg W e)).trans (mergeWeight_le_cost W h)

end OracleCount.PseudoRegular
