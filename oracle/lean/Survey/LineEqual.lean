import Survey.EqualWords
import PoleRisk.Main

/-! # Equal bins for the density ½ + x

The mean loss of m equal bins for the density of the survey, for every n and m. -/

open MeasureTheory Set
noncomputable section
namespace Survey
open OracleCount OracleCount.PoleRisk

/-- The line, set to 0 outside (0,1]. -/
def lineCut (x : ℝ) : ℝ := (Ioc (0:ℝ) 1).indicator line x

theorem lineCut_eq {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : lineCut x = line x := indicator_of_mem hx _

theorem line_cont : Continuous line := by unfold line; fun_prop

theorem lineCut_dens : SquareRisk.Lower.SDens lineCut where
  meas := line_cont.measurable.indicator measurableSet_Ioc
  nonneg x := indicator_nonneg (fun x hx => by unfold line; linarith [hx.1]) x
  sq a b := by
    have h : IntegrableOn (fun x => line x ^ 2) (Ioc 0 1) :=
      ((line_cont.pow 2).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
    have e : (fun x => lineCut x ^ 2) = (Ioc (0:ℝ) 1).indicator fun x => line x ^ 2 := by
      funext x
      by_cases hx : x ∈ Ioc (0:ℝ) 1 <;> simp [lineCut, hx]
    rw [e]
    exact ((integrable_indicator_iff measurableSet_Ioc).mpr h).intervalIntegrable
  mass := by
    refine Eq.trans ?_ line_density.mass
    exact intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => lineCut_eq (by rwa [uIoc_of_le zero_le_one] at hx))

theorem line_prim {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : prim lineCut t = t/2 + t^2/2 := by
  rw [prim, intervalIntegral.integral_congr_ae (g := line) (ae_of_all _ fun x hx => lineCut_eq (by
    rw [uIoc_of_le h0] at hx; exact ⟨hx.1, hx.2.trans h1⟩))]
  simp only [line]
  rw [intervalIntegral.integral_add (by simp) (by simp)]
  simp [integral_id]; ring

theorem line_bias {l r : ℝ} (h0 : 0 ≤ l) (hl : l < r) (h1 : r ≤ 1) : SharpRisk.bias lineCut l r = (r-l)^3/12 := by
  have hne : r - l ≠ 0 := (sub_pos.mpr hl).ne'
  have e : (prim lineCut r - prim lineCut l)/(r-l) = 1/2 + (l+r)/2 := by
    rw [line_prim (h0.trans hl.le) h1, line_prim h0 (hl.le.trans h1)]; field_simp; ring
  rw [SharpRisk.bias, e, intervalIntegral.integral_congr_ae (g := fun x => (x - (l+r)/2)^2) (ae_of_all _ fun x hx => by
    rw [uIoc_of_le hl.le] at hx
    rw [lineCut_eq ⟨h0.trans_lt hx.1, hx.2.trans h1⟩, line]; ring),
    intervalIntegral.integral_comp_sub_right (fun x => x^2), integral_pow]
  ring

/-- **Equal bins for ½ + x.** With m equal bins and n observations the mean loss is exactly
1/(12 m²) + (m - 13/12 + 1/(12 m²)) / n. -/
theorem line_equal {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : ∫ X, squareLoss line n m X ∂samples line n =
    1/(12*(m:ℝ)^2) + 1/(n:ℝ) * (m - 13/12 + 1/(12*(m:ℝ)^2)) := by
  have hm0 : (m:ℝ) ≠ 0 := by positivity
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have hae : ∀ x ∈ Icc (0:ℝ) 1, x ≠ 0 → lineCut x = line x := fun x hx h => lineCut_eq ⟨lt_of_le_of_ne hx.1 h.symm, hx.2⟩
  have hl : law (Icc 0 1) line = law (Icc 0 1) lineCut := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 0))]
      with x hx h
    rw [hae x hx h]
  have h1 : samples line n = samples lineCut n := by rw [samples, samples, hl]
  have h2 (X : Sample n) : squareLoss line n m X = squareLoss lineCut n m X := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    rw [lineCut_eq hx]
  rw [h1, integral_congr_ae (ae_of_all _ h2)]
  simp only [samples_eq, squareLoss, loss_hist]
  refine (mean_equal lineCut_dens hn hm).trans ?_
  have hb : evenBias lineCut m = 1/(12*(m:ℝ)^2) := by
    rw [evenBias, Finset.sum_congr rfl fun j hj => line_bias (by positivity) (edge_lt hm j)
      (edge_le (Finset.mem_range.mp hj))]
    have e (j : ℕ) : (((j:ℝ)+1)/m - j/m)^3/12 = 1/(12*(m:ℝ)^3) := by field_simp; ring
    simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hs : ∑ j ∈ Finset.range m, PoleRisk.mass lineCut m j ^ 2 = 13/(12*m) - 1/(12*(m:ℝ)^3) := by
    have e (j) (hj : j ∈ Finset.range m) : PoleRisk.mass lineCut m j ^ 2 = ((m:ℝ) + 2*j + 1)^2/(4*(m:ℝ)^4) := by
      have h3 := edge_le (Finset.mem_range.mp hj)
      have h4 := edge_lt hm j
      rw [PoleRisk.mass, line_prim (by positivity) h3, line_prim (by positivity) (h4.le.trans h3)]
      field_simp; ring
    have s (k : ℕ) : ∑ j ∈ Finset.range k, ((m:ℝ) + 2*j + 1)^2 = k*(m:ℝ)^2 + 2*m*k^2 + (4*(k:ℝ)^3 - k)/3 := by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_div, s]
    field_simp; ring
  rw [hb, hs]
  field_simp; ring

end Survey
