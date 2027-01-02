module
public import AllowedBins.Squares
import Mathlib.Tactic

/-! The likelihood score of a histogram, for a density that is bounded below. -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open Penalised SharpRisk Penalised.Extreme.Fast Penalised.Extreme.Fast.Bias

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {R : ℝ × ℝ → ℝ} {h m H : ℝ}

/-- Twice the log likelihood of the histogram, divided by n, as a sum over the bins. -/
def logScore (X : Fin n → ℝ) (C : Bins) : ℝ :=
  2*∑ c ∈ C, sampleMass X c.1 c.2*log (sampleHeight X c.1 c.2)

theorem xlog {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x-y ≤ x*(log x-log y) ∧ x*(log x-log y) ≤ (x-y)+(x-y)^2/y := by
  rcases hx.eq_or_lt with rfl | hx
  · constructor
    · simp; linarith
    · have : (0-y)+(0-y)^2/y = 0 := by field_simp; ring
      rw [this]; simp
  · rw [← log_div hx.ne' hy.ne']
    constructor
    · have h1 := one_sub_inv_le_log_of_pos (div_pos hx hy)
      rw [inv_div] at h1
      calc x-y = x*(1-y/x) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hx.le
    · have h1 := log_le_sub_one_of_pos (div_pos hx hy)
      calc _ ≤ x*(x/y-1) := mul_le_mul_of_nonneg_left h1 hx.le
        _ = _ := by field_simp; ring

/-- The likelihood gap controls the squared difference of two heights. -/
theorem height_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y = 0 → x = 0) (hxH : x ≤ H)
    (hyH : y ≤ H) : (x-y)^2 ≤ 4*H*(x*(log x-log y)-x+y) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [hxy rfl]
  rcases hx.eq_or_lt with rfl | hx
  · simp only [zero_sub, neg_sq, zero_mul, sub_zero, zero_add]
    nlinarith
  have h1 := (xlog (sqrt_nonneg x) (sqrt_pos.2 hy)).1
  rw [log_sqrt hx.le, log_sqrt hy.le] at h1
  have h2 := sq_sqrt hx.le
  have h3 := sq_sqrt hy.le
  have h4 := sqrt_pos.2 hx
  have h5 := sqrt_pos.2 hy
  have h6 : (√x-√y)^2 ≤ x*(log x-log y)-x+y := by
    have h7 := mul_le_mul_of_nonneg_left h1 (mul_pos two_pos h4).le
    have h8 : 2*√x*(√x*(log x/2-log y/2)) = x*(log x-log y) := by
      rw [show 2*√x*(√x*(log x/2-log y/2)) = √x^2*(log x-log y) by ring, h2]
    rw [h8] at h7
    nlinarith
  have h9 : (√x+√y)^2 ≤ 4*H := by nlinarith [sq_nonneg (√x-√y)]
  calc (x-y)^2 = (√x+√y)^2*(√x-√y)^2 := by rw [← mul_pow, ← sq_sub_sq, h2, h3]
    _ ≤ _ := mul_le_mul h9 h6 (sq_nonneg _) (by linarith)

/-- Refining a partition gains likelihood, and the gain controls the gain of the square score. -/
theorem refine_gain (hr : Refines C B) (hB : FreePartition B) (hC : FreePartition C)
    (hHB : ∀ b ∈ B, sampleHeight X b.1 b.2 ≤ H) (hHC : ∀ c ∈ C, sampleHeight X c.1 c.2 ≤ H) :
    energy X C - energy X B ≤ 2*H*(logScore X C - logScore X B) := by
  unfold energy logScore
  rw [← hr.sum_children hB hC, ← hr.sum_children hB hC, ← mul_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  have hbw := (hB.proper b hb).2.1
  have hmem (c) (hc : c ∈ children C b) : c ∈ C := (Finset.mem_filter.1 hc).1
  have hh0 (l r : ℝ) (hlr : l < r) : 0 ≤ sampleHeight X l r :=
    div_nonneg (mass_bounds X l r).1 (sub_pos.2 hlr).le
  set y := sampleHeight X b.1 b.2 with hy
  have hmass := hr.sum_sampleMass hB hC hb X
  have hwid := hr.sum_width hB hC hb
  rw [← child_gain hr hB hC hb X, ← hmass, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hsum : ∑ c ∈ children C b, (c.2-c.1)*(-sampleHeight X c.1 c.2+y) = 0 := by
    have h1 : ∑ c ∈ children C b, (c.2-c.1)*(-sampleHeight X c.1 c.2+y) =
        ∑ c ∈ children C b, ((c.2-c.1)*y - sampleMass X c.1 c.2) :=
      Finset.sum_congr rfl fun c hc => by
        rw [← height_mass X (hC.proper c (hmem c hc)).2.1]; ring
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hwid, hmass, hy, height_mass X hbw, sub_self]
  have hterm (c) (hc : c ∈ children C b) :
      (c.2-c.1)*(sampleHeight X c.1 c.2-y)^2 ≤ 4*H*
        (sampleMass X c.1 c.2*log (sampleHeight X c.1 c.2) - sampleMass X c.1 c.2*log y +
          (c.2-c.1)*(-sampleHeight X c.1 c.2+y)) := by
    have hcw := (hC.proper c (hmem c hc)).2.1
    have h0 : y = 0 → sampleHeight X c.1 c.2 = 0 := by
      intro h1
      have h2 : ∑ c ∈ children C b, sampleMass X c.1 c.2 = 0 := by
        rw [hmass, ← height_mass X hbw, ← hy, h1, mul_zero]
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => (mass_bounds X c.1 c.2).1).1 h2 c hc
      rw [sampleHeight, h3, zero_div]
    have h1 := mul_le_mul_of_nonneg_left (height_gap (hh0 _ _ hcw) (hh0 _ _ hbw) h0
      (hHC c (hmem c hc)) (hHB b hb)) (sub_pos.2 hcw).le
    refine h1.trans_eq ?_
    rw [← height_mass X hcw]; ring
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum, add_zero]
  ring

theorem massErr_total (hf : Continuous f) (hC : FreePartition C) :
    ∑ c ∈ C, massErr f X c.1 c.2 = massErr f X 0 1 := by
  have h1 := (refines_unit hC).sum_sampleMass (unit_partition (G := 1) (by decide)).free hC
    (b := (0,1)) (by simp) X
  rw [children_unit hC] at h1
  unfold massErr
  rw [Finset.sum_sub_distrib, h1]
  congr 1
  rw [prim_sub hf, ← sum_integral_eq hC (hf.intervalIntegrable _ _)]
  exact Finset.sum_congr rfl fun c _ => prim_sub hf _ _

/-- **The likelihood score.** Up to a constant that does not depend on the bins it is noise and
bias. -/
theorem logScore_near (hf : Dens f g) (hm : 0 < m) (hfm : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x)
    (ht : Tame (fun x => log (f x)) g (1/m)) (hn : 0 < n) (hC : FreePartition C)
    (hR : Controls f X C R) (hh : ∀ c ∈ C, c.2-c.1 ≤ h) :
    |logScore X C - (base (fun x => log (f x)) X + 2*massErr f X 0 1)| ≤
      4/m*(noiseOf R C + h^2*slopeEnergy g) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hav (c) (hc : c ∈ C) : ∃ z ∈ Icc c.1 c.2, f z = avg f c := by
    obtain ⟨z, hz, hz'⟩ := avg_attained hf.cont (hC.proper c hc)
    exact ⟨z, Ioo_subset_Icc_self hz, hz'⟩
  have ham (c) (hc : c ∈ C) : m ≤ avg f c := by
    obtain ⟨z, hz, hz'⟩ := hav c hc
    rw [← hz']
    exact hfm z ⟨(hC.proper c hc).1.trans hz.1, hz.2.trans (hC.proper c hc).2.2⟩
  have h1 := abs_le.1 (cross_le hf hn hC hR ht (by positivity) hh (v := fun c => log (avg f c))
    fun c hc => by
      obtain ⟨z, hz, hz'⟩ := hav c hc
      exact ⟨z, hz, by simp only [hz']⟩)
  have h2 := bias_total hf hC hh
  have h3 := mass_total hC hR
  -- the two remainders of one bin
  let G : ℝ × ℝ → ℝ := fun c =>
    sampleMass X c.1 c.2*(log (sampleHeight X c.1 c.2)-log (avg f c)) - massErr f X c.1 c.2
  let L : ℝ × ℝ → ℝ := fun c => ∫ x in c.1..c.2, f x*(log (f x)-log (avg f c))
  have hlogc (c) (hc : c ∈ C) : ContinuousOn (fun x => log (f x)) (uIcc c.1 c.2) := by
    refine hf.cont.continuousOn.log fun x hx => ?_
    have := hfm x (by
      have := unit_sub (hC.proper c hc) hx
      rwa [uIcc_of_le zero_le_one] at this)
    linarith
  have hG (c) (hc : c ∈ C) : 0 ≤ G c ∧ G c ≤ 1/m*(massErr f X c.1 c.2^2/(c.2-c.1)) := by
    have hw := sub_pos.2 (hC.proper c hc).2.1
    have ha := ham c hc
    have hap := hm.trans_le ha
    have ha' : (c.2-c.1)*avg f c = prim f c.2 - prim f c.1 := mul_div_cancel₀ _ hw.ne'
    have hs : (c.2-c.1)*sampleHeight X c.1 c.2 = sampleMass X c.1 c.2 :=
      height_mass X (hC.proper c hc).2.1
    have he : massErr f X c.1 c.2 = (c.2-c.1)*(sampleHeight X c.1 c.2-avg f c) := by
      rw [mul_sub, hs, ha', massErr]
    have hH0 : 0 ≤ sampleHeight X c.1 c.2 := div_nonneg (mass_bounds X c.1 c.2).1 hw.le
    obtain ⟨k1, k2⟩ := xlog hH0 hap
    have hGe : G c = (c.2-c.1)*(sampleHeight X c.1 c.2*(log (sampleHeight X c.1 c.2)-log (avg f c)) -
        (sampleHeight X c.1 c.2-avg f c)) := by
      simp only [G]; rw [he, ← hs]; ring
    rw [hGe]
    refine ⟨mul_nonneg hw.le (by linarith), ?_⟩
    rw [he]
    calc _ ≤ (c.2-c.1)*((sampleHeight X c.1 c.2-avg f c)^2/avg f c) :=
          mul_le_mul_of_nonneg_left (by linarith) hw.le
      _ ≤ (c.2-c.1)*((sampleHeight X c.1 c.2-avg f c)^2/m) := by gcongr
      _ = _ := by field_simp
  have hL (c) (hc : c ∈ C) : 0 ≤ L c ∧ L c ≤ 1/m*SharpRisk.bias f c.1 c.2 := by
    have hw := (hC.proper c hc).2.1
    have hap := hm.trans_le (ham c hc)
    have hi : IntervalIntegrable (fun x => f x*(log (f x)-log (avg f c))) volume c.1 c.2 :=
      (hf.cont.continuousOn.mul ((hlogc c hc).sub continuousOn_const)).intervalIntegrable
    have hi1 : IntervalIntegrable (fun x => f x-avg f c) volume c.1 c.2 :=
      (hf.cont.sub continuous_const).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => 1/m*(f x-avg f c)^2) volume c.1 c.2 :=
      (continuous_const.mul ((hf.cont.sub continuous_const).pow 2)).intervalIntegrable _ _
    have h0 : ∫ x in c.1..c.2, (f x-avg f c) = 0 := by
      rw [intervalIntegral.integral_sub (hf.cont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, ← prim_sub hf.cont]
      have := (sub_pos.2 hw).ne'
      unfold avg; field_simp; ring
    constructor
    · rw [← h0]
      exact intervalIntegral.integral_mono_on hw.le hi1 hi fun x _ => (xlog (hf.nonneg x) hap).1
    · have h4 := intervalIntegral.integral_mono_on hw.le hi (hi1.add hi2) fun x _ =>
        (xlog (hf.nonneg x) hap).2.trans (add_le_add_right (show (f x-avg f c)^2/avg f c ≤
          1/m*(f x-avg f c)^2 by
            rw [one_div_mul_eq_div]
            exact div_le_div_of_nonneg_left (sq_nonneg _) hm (ham c hc)) _)
      rw [intervalIntegral.integral_add hi1 hi2, h0, zero_add,
        intervalIntegral.integral_const_mul] at h4
      exact h4
  have heq : logScore X C - (base (fun x => log (f x)) X + 2*massErr f X 0 1) =
      2*∑ c ∈ C, G c - 2*∑ c ∈ C, L c - 2*crossSum (fun x => log (f x)) f X C (fun c => log (avg f c)) := by
    unfold logScore base crossSum
    rw [← sum_bins hC X (fun x => log (f x)), ← massErr_total hf.cont hC, Finset.sum_div, Finset.sum_div]
    simp only [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    have hw := (sub_pos.2 (hC.proper c hc).2.1).ne'
    have ha : (c.2-c.1)*avg f c = prim f c.2 - prim f c.1 := mul_div_cancel₀ _ hw
    have hLe : L c = (∫ x in c.1..c.2, f x*log (f x)) - log (avg f c)*(prim f c.2-prim f c.1) := by
      have i1 : IntervalIntegrable (fun x => f x*log (f x)) volume c.1 c.2 :=
        (hf.cont.continuousOn.mul (hlogc c hc)).intervalIntegrable
      have i2 : IntervalIntegrable (fun x => f x*log (avg f c)) volume c.1 c.2 :=
        (hf.cont.mul continuous_const).intervalIntegrable _ _
      simp only [L]
      rw [show (fun x => f x*(log (f x)-log (avg f c))) =
        fun x => f x*log (f x) - f x*log (avg f c) from funext fun x => mul_sub _ _ _,
        intervalIntegral.integral_sub i1 i2,
        intervalIntegral.integral_mul_const, ← prim_sub hf.cont]
      ring
    rw [hLe]
    simp only [G, localTerm, massErr]
    field_simp
    ring
  have s1 := Finset.sum_nonneg fun c hc => (hG c hc).1
  have s2 := Finset.sum_le_sum fun c hc => (hG c hc).2
  have s3 := Finset.sum_nonneg fun c hc => (hL c hc).1
  have s4 := Finset.sum_le_sum fun c hc => (hL c hc).2
  rw [← Finset.mul_sum] at s2 s4
  have hm' : 0 < 1/m := by positivity
  have t1 := mul_le_mul_of_nonneg_left h3.2 hm'.le
  have t2 := mul_le_mul_of_nonneg_left h2.2 hm'.le
  have t3 := mul_nonneg hm'.le (noiseOf_nonneg hC R)
  have t4 := mul_nonneg hm'.le (mul_nonneg (sq_nonneg h) (slopeEnergy_nonneg g))
  rw [heq, show 4/m = 4*(1/m) by ring, abs_le]
  constructor <;> nlinarith [h1.1, h1.2]

end OracleCount.AllowedBins
