module
public import RegularSecond.Continuous.ErrorOrd
public import RegularSecond.Continuous.Menu

/-! # Uniform error bounds for the spline criterion on real grids

We keep the scalar residual separate. On the whole menu the deterministic
term is negligible on the scale m₀/n. Near m₀ the bound tracks the
distance from m₀. In the smaller window, outside the exceptional
frequencies, it is below the spacing scale. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open LineSpline
open Spline (wav saw)
variable {U : Set ℝ} {f v e w g d : ℝ → ℝ} {C c δ h a T : ℝ} {n : ℕ}

open Spline (Ord ord_small)
theorem allowed_ord (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 < h → allowed n h →
      Ord n h 1 (-(1/3-1/100)) ∧ h ≤ gap4 c n := by
  filter_upwards [allowed_bounds, ord_small 1
    (a := -(1/3-1/100)) (b := -(1/4)) (ε := c) (by norm_num) hc]
    with n hb hs h hh hm
  have ho : Ord n h 1 (-(1/3-1/100)) := ⟨hh.le, by rw [one_mul]; exact (hb h hh hm).2.2⟩
  exact ⟨ho, hs h ho⟩

theorem near_ord (O : Nums v c n) (hh : 0 < h)
    (hnr : |1/h - lineCount v n| ≤ lineCount v n / 2) :
    Ord n h (2 * ((slopeEnergy (LineSpline.pr v)/6) ^ (1/3:ℝ))⁻¹) (-(1/3)) := by
  have hM := O.Mpos
  have hi := O.Mi
  rw [pr_count] at hM hi
  have hl : lineCount v n / 2 ≤ 1 / h := by linarith [(abs_le.mp hnr).1]
  have ht := inv_anti₀ (by positivity) hl
  rw [one_div, inv_inv, inv_div, div_eq_mul_inv] at ht
  refine ⟨hh.le, ht.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hi.2 (by norm_num)

section
variable (D : LineSpline.Dens U f v C) (hc : 0 < c)
include D hc

theorem exc_menu {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {g d : ℝ → ℝ} {h a : ℝ},
      Err U (gap4 c n) f v g d → nrm d ≤ (n:ℝ)^(-(1/8) + 1/200 : ℝ) →
      0 < h → allowed n h → Aligned U a → ∀ r : ℝ,
        |exc f v d c (fun x => g x - f x) n h a r| ≤ ε * (lineCount v n / n) + 2 * |r| := by
  have hA := D.energy_pos
  let α := (slopeEnergy (LineSpline.pr v)/6) ^ (1/3:ℝ)
  have hα : 0 < α := by unfold α; positivity
  let q : ℝ := 1/3 - 1/100
  obtain ⟨W, hw⟩ := wave_ord (c := c) D 1 (p := q) (by unfold q; norm_num)
  obtain ⟨L, hL, hb⟩ := exc_ord D (k := 1) (q := q) (p := 4/5) (W := W) (w := q/2)
    (by unfold q; norm_num) (by unfold q; norm_num) (by unfold q; norm_num) c
  filter_upwards [nums D hc, allowed_ord hc, eventually_log_le 1
    (by norm_num : (0:ℝ) < 1/100) one_pos, ord_small (L + L * (1 + α))
    (a := -(7/10)) (b := -(2/3)) (ε := ε * α) (by norm_num) (by positivity)]
    with n O hO hlog hsmall g d h a E hd hh hm ha r
  obtain ⟨ho, hfit⟩ := hO h hh hm
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have hμ : Ord n (1/h) 1 (1/3 + 1/100) := by
    rw [rpow_one, one_mul] at hlog
    refine ⟨by positivity, hm.2.trans ?_⟩
    rw [one_mul, rpow_add hn]
    gcongr
  have hM := O.M
  rw [pr_count] at hM
  have hΔ : Ord n |1/h - lineCount v n| (1 + α) (1/3 + 1/100) := by
    have h1 := hμ.add hn1 hM (c := 1/3 + 1/100) le_rfl (by norm_num)
    exact ⟨abs_nonneg _, (abs_sub _ _).trans (by rw [abs_of_nonneg hμ.1, abs_of_nonneg hM.1]; exact h1.2)⟩
  refine (hb O E hd hh (hfit.trans O.le) ha ho ho (hw O hh hfit ha ho) r).trans (add_le_add ?_ le_rfl)
  have x (p : ℝ) : Ord n (L * (n:ℝ)^p) L p := ⟨by positivity, le_rfl⟩
  have hs := hsmall _ ((x (-(4/5))).add hn1 ((x (-(12/100)-2*q-1/3)).mul hn hΔ)
    (by norm_num) (by unfold q; norm_num))
  refine hs.trans_eq ?_
  rw [← pr_count, bestCount_eq hA, show (-(2/3):ℝ) = 1/3 - 1 by norm_num, rpow_sub_one hn.ne']
  unfold α
  ring

theorem exc_near : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ {g d : ℝ → ℝ} {h a : ℝ},
      Err U (gap4 c n) f v g d → nrm d ≤ (n:ℝ)^(-(1/8) + 1/200 : ℝ) →
      0 < h → allowed n h → Aligned U a →
      |1/h - lineCount v n| ≤ lineCount v n / 2 → ∀ r : ℝ,
        |exc f v d c (fun x => g x - f x) n h a r| ≤ K * (n:ℝ)^(-(5/6):ℝ) +
          K * (n:ℝ)^(-(112/100):ℝ) * |1/h - lineCount v n| + 2 * |r| := by
  let k := 2 * ((slopeEnergy (LineSpline.pr v)/6) ^ (1/3:ℝ))⁻¹
  obtain ⟨W, hw⟩ := wave_ord (c := c) D k (p := 1/3) le_rfl
  obtain ⟨L, hL, hb⟩ := exc_ord D (k := k) (q := 1/3) (p := 5/6) (W := W) (w := (1/3)/2)
    le_rfl (by norm_num) (by norm_num) c
  refine ⟨L, hL, ?_⟩
  filter_upwards [nums D hc, allowed_ord hc] with n O hO g d h a E hd hh hm ha hnr r
  obtain ⟨ho, hfit⟩ := hO h hh hm
  have hi := near_ord O hh hnr
  have h1 := hb O E hd hh (hfit.trans O.le) ha ho hi (hw O hh hfit ha hi) r
  rwa [show (-(12/100)-2*(1/3)-1/3:ℝ) = -(112/100) by norm_num] at h1

theorem exc_rate :
    ∀ᶠ n : ℕ in atTop, ∀ {g d : ℝ → ℝ} {h a : ℝ},
      Err U (gap4 c n) f v g d → nrm d ≤ (n:ℝ)^(-(1/8) + 1/200 : ℝ) →
      0 < h → allowed n h → Aligned U a →
      |1/h - lineCount v n| ≤ lineCount v n ^ (3/4+1/20:ℝ) →
      |wave v (gap4 c n) (1/h) (a/h)| ≤ thr C c * (n:ℝ)^(-(1/6+1/100):ℝ) → ∀ r : ℝ,
        |exc f v d c (fun x => g x - f x) n h a r| ≤ (n:ℝ)^(-(5/6+1/200):ℝ) + 2 * |r| := by
  have hA := D.energy_pos
  let α := (slopeEnergy (LineSpline.pr v)/6) ^ (1/3:ℝ)
  have hα : 0 < α := by unfold α; positivity
  let k := 2 * α⁻¹
  obtain ⟨L, hL, hb⟩ := exc_ord D (k := k) (q := 1/3) (p := 5/6+1/100) (W := thr C c)
    (w := 1/6+1/100) le_rfl (by norm_num) (by norm_num) c
  filter_upwards [nums D hc, allowed_ord hc, ord_small (α ^ (4/5:ℝ)) (a := 4/15) (b := 1/3)
    (ε := α / 2) (by norm_num) (by positivity), ord_small (L + L * (α ^ (4/5:ℝ)))
    (a := -(5/6+1/100)) (b := -(5/6+1/200)) (ε := 1) (by norm_num) one_pos]
    with n O hO hnsmall hsmall g d h a E hd hh hm ha hnr hw r
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  have hΔ : Ord n |1/h - lineCount v n| (α ^ (4/5:ℝ)) (4/15) := by
    refine ⟨abs_nonneg _, hnr.trans_eq ?_⟩
    rw [← pr_count, bestCount_eq hA, mul_rpow hα.le (by positivity), ← rpow_mul hn.le]
    norm_num
  have hnr' : |1/h - lineCount v n| ≤ lineCount v n / 2 := by
    refine (hnsmall _ hΔ).trans_eq ?_
    rw [← pr_count, bestCount_eq hA]
    unfold α
    ring
  obtain ⟨ho, hfit⟩ := hO h hh hm
  refine (hb O E hd hh (hfit.trans O.le) ha ho (near_ord O hh hnr') ⟨abs_nonneg _, hw⟩ r).trans
    (add_le_add ?_ le_rfl)
  have x (p : ℝ) : Ord n (L * (n:ℝ)^p) L p := ⟨by positivity, le_rfl⟩
  rw [← one_mul ((n:ℝ)^(-(5/6+1/200):ℝ))]
  exact hsmall _ ((x _).add hn1 ((x _).mul hn hΔ) le_rfl (by norm_num))

end
end OracleCount.RegularSecond.Continuous
