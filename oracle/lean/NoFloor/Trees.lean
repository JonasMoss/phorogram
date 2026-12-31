import NoFloor.Deviance
import AllowedBins.Tail
import Mathlib.Tactic

/-! A weighted sum over all finite trees of cuts below one bin. Each leaf has the weight
q exp(dev/2). For a small q the sum has a small mean, because disjoint bins are independent. -/
open Set MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
noncomputable section
namespace OracleCount.NoFloor
open AllowedBins

/-- The weight of a leaf [l,r) when the reference mean count is ν per unit of length. -/
def leafWeight (q : ℝ≥0∞) (ν l r : ℝ) (w : Batch) : ℝ≥0∞ :=
  q*ENNReal.ofReal (exp (dev (ν*(r-l)) (countIn (Ico l r) w)/2))

/-- The sum over the trees of height below d of the product of the weights of the leaves. -/
def treeSum (F : Finset ℝ) (q : ℝ≥0∞) (ν : ℝ) : ℕ → ℝ → ℝ → Batch → ℝ≥0∞
  | 0, _, _, _ => 0
  | d+1, l, r, w => leafWeight q ν l r w +
      ∑ p ∈ F, treeSum F q ν d l (l+p*(r-l)) w * treeSum F q ν d (l+p*(r-l)) r w

variable {F : Finset ℝ} {q : ℝ≥0∞} {ν a b l r : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℝ≥0}

theorem cut_mem (hF : ∀ p ∈ F, p ∈ Ioo (0:ℝ) 1) {p : ℝ} (hp : p ∈ F) (hlr : l < r) :
    l < l+p*(r-l) ∧ l+p*(r-l) < r := by
  have := hF p hp
  have := sub_pos.2 hlr
  constructor <;> nlinarith [(hF p hp).1, (hF p hp).2]

theorem leafWeight_meas (hl : a ≤ l) (hr : r ≤ b) : Measurable[zone a b] (leafWeight q ν l r) :=
  (measurable_from_nat (f := fun k : ℕ => q*ENNReal.ofReal (exp (dev (ν*(r-l)) k/2)))).comp
    (zone_count hl hr)

theorem treeSum_meas (hF : ∀ p ∈ F, p ∈ Ioo (0:ℝ) 1) (d : ℕ) (hl : a ≤ l) (hlr : l < r)
    (hr : r ≤ b) : Measurable[zone a b] (treeSum F q ν d l r) := by
  induction d generalizing l r with
  | zero => exact @measurable_const _ _ _ (zone a b) 0
  | succ d ih =>
    refine Measurable.add (m := zone a b) (f := leafWeight q ν l r) (leafWeight_meas hl hr) ?_
    refine Finset.measurable_sum (m := zone a b) _ fun p hp => ?_
    obtain ⟨h1, h2⟩ := cut_mem hF hp hlr
    exact Measurable.mul (m := zone a b) (ih hl h1 (h2.le.trans hr))
      (ih (hl.trans h1.le) h2 hr)

theorem treeSum_mono (d : ℕ) (w : Batch) : treeSum F q ν d l r w ≤ treeSum F q ν (d+1) l r w := by
  induction d generalizing l r with
  | zero => exact zero_le
  | succ d ih =>
    rw [treeSum, treeSum]
    gcongr
    · exact ih
    · exact ih

/-- Counts in the bins inside [a,b) are Poisson, and ν times the width is at least the mean and at
most the mean plus one. -/
def Near (μ : Measure ℝ) (n : ℝ≥0) (ν a b : ℝ) : Prop :=
  ∀ l r, a ≤ l → l < r → r ≤ b → ∃ s : ℝ≥0,
    (poissonSample μ n).map (countIn (Ico l r)) = poissonMeasure s ∧ (s:ℝ) ≤ ν*(r-l) ∧ ν*(r-l) ≤ s+1

theorem treeSum_mean (hF : ∀ p ∈ F, p ∈ Ioo (0:ℝ) 1) (hν : 0 < ν) (hN : Near μ n ν a b)
    (hq : F.card*(44*q) ≤ 1) (d : ℕ) (hl : a ≤ l) (hlr : l < r) (hr : r ≤ b) :
    ∫⁻ w, treeSum F q ν d l r w ∂poissonSample μ n ≤ 22*q := by
  induction d generalizing l r with
  | zero => simp [treeSum]
  | succ d ih =>
    have hm (l r : ℝ) (hl : a ≤ l) (hlr : l < r) (hr : r ≤ b) :
        Measurable (treeSum F q ν d l r) :=
      (treeSum_meas hF d le_rfl hlr le_rfl).mono (zone_le l r) le_rfl
    have hleaf : ∫⁻ w, leafWeight q ν l r w ∂poissonSample μ n ≤ 11*q := by
      obtain ⟨s, h1, h2, h3⟩ := hN l r hl hlr hr
      have hc : Measurable (countIn (Ico l r)) := measurable_countIn measurableSet_Ico
      have h4 := deviance_moment (mul_pos hν (sub_pos.2 hlr)) h2 h3
      rw [← h1, lintegral_map .of_discrete hc] at h4
      unfold leafWeight
      have h5 : Measurable fun w => ENNReal.ofReal (exp (dev (ν*(r-l)) (countIn (Ico l r) w)/2)) :=
        (Measurable.of_discrete (f := fun k : ℕ =>
          ENNReal.ofReal (exp (dev (ν*(r-l)) k/2)))).comp hc
      rw [lintegral_const_mul _ h5, mul_comm]
      gcongr
    have hsum : ∫⁻ w, ∑ p ∈ F, treeSum F q ν d l (l+p*(r-l)) w * treeSum F q ν d (l+p*(r-l)) r w
        ∂poissonSample μ n ≤ F.card*((22*q)*(22*q)) := by
      rw [lintegral_finsetSum _ fun p hp => ?_]
      · rw [← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
        obtain ⟨h1, h2⟩ := cut_mem hF hp hlr
        rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
          (zone_le l (l+p*(r-l))) (zone_le (l+p*(r-l)) r) (zone_indep _ _ _ n)
          (treeSum_meas hF d le_rfl h1 le_rfl) (treeSum_meas hF d le_rfl h2 le_rfl)]
        gcongr
        · exact ih hl h1 (h2.le.trans hr)
        · exact ih (hl.trans h1.le) h2 hr
      · obtain ⟨h1, h2⟩ := cut_mem hF hp hlr
        exact (hm _ _ hl h1 (h2.le.trans hr)).mul (hm _ _ (hl.trans h1.le) h2 hr)
    have hlm : Measurable (leafWeight q ν l r) :=
      (leafWeight_meas (a := l) (b := r) le_rfl le_rfl).mono (zone_le l r) le_rfl
    simp only [treeSum]
    rw [lintegral_add_left hlm]
    calc _ ≤ 11*q + F.card*((22*q)*(22*q)) := add_le_add hleaf hsum
      _ = 11*q + (F.card*(44*q))*(11*q) := by ring
      _ ≤ 11*q + 1*(11*q) := by gcongr
      _ = 22*q := by ring

/-- The sum over all finite trees. -/
def allTrees (F : Finset ℝ) (q : ℝ≥0∞) (ν l r : ℝ) (w : Batch) : ℝ≥0∞ := ⨆ d, treeSum F q ν d l r w

theorem allTrees_meas (hF : ∀ p ∈ F, p ∈ Ioo (0:ℝ) 1) (hlr : l < r) :
    Measurable (allTrees F q ν l r) :=
  Measurable.iSup fun d => (treeSum_meas hF d le_rfl hlr le_rfl).mono (zone_le l r) le_rfl

theorem allTrees_mean (hF : ∀ p ∈ F, p ∈ Ioo (0:ℝ) 1) (hν : 0 < ν) (hN : Near μ n ν l r)
    (hq : F.card*(44*q) ≤ 1) (hlr : l < r) :
    ∫⁻ w, allTrees F q ν l r w ∂poissonSample μ n ≤ 22*q := by
  unfold allTrees
  rw [lintegral_iSup (fun d => (treeSum_meas hF d le_rfl hlr le_rfl).mono (zone_le l r) le_rfl)
    (monotone_nat_of_le_succ fun d w => treeSum_mono d w)]
  exact iSup_le fun d => treeSum_mean hF hν hN hq d le_rfl hlr le_rfl

/-- The sum of R over all bins that at most d cuts can reach. -/
def reach (F : Finset ℝ) (R : ℝ → ℝ → Batch → ℝ≥0∞) : ℕ → ℝ → ℝ → Batch → ℝ≥0∞
  | 0, l, r, w => R l r w
  | d+1, l, r, w => R l r w + ∑ p ∈ F, (reach F R d l (l+p*(r-l)) w + reach F R d (l+p*(r-l)) r w)

variable {R : ℝ → ℝ → Batch → ℝ≥0∞}

theorem reach_self (d : ℕ) (w : Batch) : R l r w ≤ reach F R d l r w := by
  cases d with
  | zero => exact le_rfl
  | succ d => exact le_self_add

theorem reach_meas (hF : ∀ p ∈ F, p ∈ Ioo (0:ℝ) 1) (hR : ∀ l r, l < r → Measurable (R l r))
    (d : ℕ) (hlr : l < r) : Measurable (reach F R d l r) := by
  induction d generalizing l r with
  | zero => exact hR l r hlr
  | succ d ih =>
    refine (hR l r hlr).add (Finset.measurable_sum _ fun p hp => ?_)
    obtain ⟨h1, h2⟩ := cut_mem hF hp hlr
    exact (ih h1).add (ih h2)

theorem reach_mean (hF : ∀ p ∈ F, p ∈ Ioo (0:ℝ) 1) (hR : ∀ l r, l < r → Measurable (R l r))
    {P : Measure Batch} {y : ℝ≥0∞} (hy : ∀ l r, a ≤ l → l < r → r ≤ b → ∫⁻ w, R l r w ∂P ≤ y)
    (d : ℕ) (hl : a ≤ l) (hlr : l < r) (hr : r ≤ b) :
    ∫⁻ w, reach F R d l r w ∂P ≤ (1+2*F.card)^d*y := by
  induction d generalizing l r with
  | zero => simpa [reach] using hy l r hl hlr hr
  | succ d ih =>
    simp only [reach]
    rw [lintegral_add_left (hR l r hlr), lintegral_finsetSum _ fun p hp => ?_]
    · have h3 : ∑ p ∈ F, ∫⁻ w, (reach F R d l (l+p*(r-l)) w + reach F R d (l+p*(r-l)) r w) ∂P ≤
          F.card*(2*((1+2*F.card)^d*y)) := by
        rw [← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
        obtain ⟨h1, h2⟩ := cut_mem hF hp hlr
        rw [lintegral_add_left (reach_meas hF hR d h1), two_mul]
        exact add_le_add (ih hl h1 (h2.le.trans hr)) (ih (hl.trans h1.le) h2 hr)
      calc _ ≤ (1+2*F.card)^d*y + F.card*(2*((1+2*F.card)^d*y)) := by
            refine add_le_add ((hy l r hl hlr hr).trans ?_) h3
            exact le_mul_of_one_le_left' (one_le_pow₀ le_self_add)
        _ = _ := by ring
    · obtain ⟨h1, h2⟩ := cut_mem hF hp hlr
      exact (reach_meas hF hR d h1).add (reach_meas hF hR d h2)

end OracleCount.NoFloor
