module

public import SquareRisk.Block.Transfer
public import RoughRisk.Slope.Classes
public import JumpRisk.Oracle.Cut

/-! # Full bins

`mean_bias` is Lemma 1 of the note: the mean height times the bias is at most the bias of f². A bin
is full if its squared bias is the noise plus a small number τ. `full_cost` bounds the squared bias of
a full bin by the roughness of f² and a remainder. The remainder is additive, and it is small for
small τ: a bin with a low mean has a small integral of f², since f² ≤ R f + f⁴/R². -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Block
open GeneralPilot hiding bias
open SharpRisk JumpRisk FrequencyRule RoughRisk

variable {f : ℝ → ℝ} {n : ℕ} {l r l' r' a b R s τ : ℝ}

/-- The mean height of a bin. -/
def height (f : ℝ → ℝ) (l r : ℝ) : ℝ := (prim f r - prim f l) / (r - l)

/-- The squared bias less the noise and τ. The bin is full if this is 0. -/
def gap (f : ℝ → ℝ) (n : ℕ) (τ l r : ℝ) : ℝ := bias f l r - (height f l r / n + τ)

namespace LDens
variable (h : LDens f)
include h

theorem height_nonneg (hlr : l ≤ r) : 0 ≤ height f l r :=
  div_nonneg (sub_nonneg.mpr (h.mono hlr)) (sub_nonneg.mpr hlr)

/-- The bias in terms of f². -/
theorem bias_eq (hlr : l < r) :
    bias f l r = (prim (sq f) r - prim (sq f) l) - height f l r ^ 2 * (r - l) := by
  have h0 := (sub_pos.mpr hlr).ne'
  have h1 := h.sq_dist hlr 0
  have h2 : prim (sq f) r - prim (sq f) l = ∫ x in l..r, (f x - 0)^2 := by
    simp only [sub_zero]
    exact intervalIntegral.integral_interval_sub_left h.two.intervalIntegrable
      h.two.intervalIntegrable
  rw [h2, h1, height]
  field_simp; ring

theorem sq_mono : Monotone (prim (sq f)) := fun x y hxy => sub_nonneg.mp (by
  have : prim (sq f) y - prim (sq f) x = ∫ t in x..y, sq f t :=
    intervalIntegral.integral_interval_sub_left h.two.intervalIntegrable h.two.intervalIntegrable
  rw [this]; exact intervalIntegral.integral_nonneg_of_forall hxy fun _ => sq_nonneg _)

theorem sq_cont : Continuous (prim (sq f)) :=
  intervalIntegral.continuous_primitive (fun _ _ => h.two.intervalIntegrable) 0

theorem bias_le_sq (hlr : l < r) : bias f l r ≤ prim (sq f) r - prim (sq f) l := by
  have := sub_pos.mpr hlr
  rw [h.bias_eq hlr]
  exact sub_le_self _ (by positivity)

/-- The bias of a part is at most that of the whole. -/
theorem bias_part (hl : l ≤ l') (hlr : l' < r') (hr : r' ≤ r) : bias f l' r' ≤ bias f l r :=
  (h.bias_le hlr _).trans (intervalIntegral.integral_mono_interval hl hlr.le hr
    (ae_of_all _ fun _ => sq_nonneg _) (h.sq_int _ _ _))

/-- The mean height of a part is at most twice that of the whole if the part has half the length. -/
theorem height_part (hl : l ≤ l') (hlr : l < r) (hlr' : l' < r') (hr : r' ≤ r)
    (hw : r - l ≤ 2*(r'-l')) : height f l' r' ≤ 2 * height f l r := by
  have h1 := sub_pos.mpr hlr
  have h2 := sub_pos.mpr hlr'
  have h3 := h.mono hl
  have h4 := h.mono hr
  have h5 := h.mono hlr.le
  rw [height, height, div_le_iff₀ h2]
  calc prim f r' - prim f l' ≤ prim f r - prim f l := by linarith
    _ = (prim f r - prim f l)/(r-l) * (r-l) := by field_simp
    _ ≤ (prim f r - prim f l)/(r-l) * (2*(r'-l')) :=
      mul_le_mul_of_nonneg_left hw (h.height_nonneg hlr.le)
    _ = _ := by ring

/-- **Lemma 1.** The mean height times the bias is at most the bias of f². -/
theorem mean_bias (hlr : l < r) : height f l r ^ 2 * bias f l r ≤ bias (sq f) l r := by
  have hw := sub_pos.mpr hlr
  have hb : 0 ≤ bias f l r := bias_nonneg hlr.le
  set m := (prim (sq f) r - prim (sq f) l)/(r-l)
  have hm : height f l r ^ 2 ≤ m := by
    rw [le_div_iff₀ hw]; linarith [h.bias_eq hlr]
  have hm0 : 0 ≤ m := (sq_nonneg _).trans hm
  have h4 : IntervalIntegrable (fun x => (sq f x - m)^2) volume l r := by
    refine ((h.four.intervalIntegrable.sub (h.two.intervalIntegrable.const_mul (2*m))).add
      (intervalIntegrable_const (c := m^2))).congr fun x _ => ?_
    simp only [sq]; ring
  have h1 := intervalIntegral.integral_mono_on hlr.le ((h.sq_int √m l r).const_mul m) h4
    fun x _ => by
      have e : (sq f x - m)^2 = (f x - √m)^2 * (f x + √m)^2 := by
        rw [← mul_pow, sq]; congr 1; linear_combination Real.sq_sqrt hm0
      have h2 : m ≤ (f x + √m)^2 := by
        nlinarith [Real.sq_sqrt hm0, h.nonneg x, Real.sqrt_nonneg m,
          mul_nonneg (h.nonneg x) (Real.sqrt_nonneg m)]
      rw [e, mul_comm m]
      exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul] at h1
  calc _ ≤ m * bias f l r := mul_le_mul_of_nonneg_right hm hb
    _ ≤ m * ∫ x in l..r, (f x - √m)^2 := mul_le_mul_of_nonneg_left (h.bias_le hlr _) hm0
    _ ≤ _ := h1

/-- The risk of one bin. -/
theorem bin_fit (hn : 0 < n) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    Fits (iidLaw (densLaw f) n) f l r (n * bias f l r + height f l r) := by
  have := h.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw := sub_pos.mpr hlr
  obtain ⟨h1, h2⟩ := h.mass_var hn hl hlr.le hr
  have h3 := (integrable_const (bias f l r) (μ := iidLaw (densLaw f) n)).add (h1.div_const (r-l))
  refine ⟨fun _ => {(l,r)}, ae_of_all _ fun _ => Patch.singleton hlr trivial trivial, ?_, ?_⟩
  · simp only [lossOf, Finset.sum_singleton, h.binLoss _ hlr]; exact h3
  simp only [lossOf, Finset.sum_singleton, h.binLoss _ hlr]
  rw [integral_add (integrable_const _) (h1.div_const _), integral_const, probReal_univ, one_smul,
    integral_div]
  calc _ ≤ (n:ℝ)*(bias f l r + (prim f r - prim f l)/n/(r-l)) := by gcongr
    _ = _ := by rw [height]; field_simp

/-- The remainder of a bin with a low mean. -/
theorem low_cost (hlr : l < r) (hR : 0 < R) (hs : height f l r ≤ s) : bias f l r ≤
    R*s*(r-l) + (prim (fun x => f x^4) r - prim (fun x => f x^4) l)/R^2 := by
  have hw := sub_pos.mpr hlr
  have h4 (a b : ℝ) : IntervalIntegrable (fun x => f x^4) volume a b := h.four.intervalIntegrable
  refine (h.bias_le hlr 0).trans ?_
  have h1 := intervalIntegral.integral_mono_on hlr.le (h.sq_int 0 l r)
    (((h.int l r).const_mul R).add ((h4 l r).div_const (R^2))) fun x _ => by
      have h0 := h.nonneg x
      change (f x - 0)^2 ≤ R * f x + f x^4/R^2
      rw [sub_zero]
      rcases le_total (f x) R with h2 | h2
      · have : 0 ≤ f x^4/R^2 := by positivity
        nlinarith
      · have h3 : f x^2 ≤ f x^4/R^2 := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [pow_le_pow_left₀ hR.le h2 2, sq_nonneg (f x)]
        nlinarith [mul_nonneg hR.le h0]
  rw [intervalIntegral.integral_add ((h.int l r).const_mul R) ((h4 l r).div_const _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div, ← h.prim_sub,
    ← intervalIntegral.integral_interval_sub_left (h4 0 r) (h4 0 l)] at h1
  rw [height, div_le_iff₀ hw] at hs
  have h2 := mul_le_mul_of_nonneg_left hs hR.le
  rw [← mul_assoc] at h2
  exact h1.trans (by simp only [prim] at h2 ⊢; linarith)

/-- **The cost of a full bin.** -/
theorem full_cost (hn : 0 < n) (hlr : l < r) (hR : 0 < R) (hs : 0 ≤ s) (hτ : τ ≤ s/n)
    (hg : gap f n τ l r = 0) :
    n * bias f l r ≤ 2 * (n:ℝ)^(1/3:ℝ) * bias (sq f) l r ^ (1/3:ℝ) +
      n * (R*s*(r-l) + (prim (fun x => f x^4) r - prim (fun x => f x^4) l)/R^2) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw := sub_pos.mpr hlr
  have hγ : 0 ≤ bias (sq f) l r := bias_nonneg hlr.le
  have hβ : 0 ≤ bias f l r := bias_nonneg hlr.le
  have hh := h.height_nonneg hlr.le
  rcases le_total (height f l r) s with h1 | h1
  · have := mul_le_mul_of_nonneg_left (h.low_cost hlr hR h1) hn'.le
    have h2 : 0 ≤ 2 * (n:ℝ)^(1/3:ℝ) * bias (sq f) l r ^ (1/3:ℝ) := by positivity
    linarith
  have h4 : 0 ≤ prim (fun x => f x^4) r - prim (fun x => f x^4) l := by
    have h4 (a b : ℝ) : IntervalIntegrable (fun x => f x^4) volume a b :=
      h.four.intervalIntegrable
    unfold prim
    rw [intervalIntegral.integral_interval_sub_left (h4 _ _) (h4 _ _)]
    exact intervalIntegral.integral_nonneg_of_forall hlr.le fun x => pow_nonneg (h.nonneg x) 4
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  have h2 : n * bias f l r ≤ 2 * height f l r := by
    have e : bias f l r = height f l r/n + τ := sub_eq_zero.mp hg
    have h5 : τ ≤ height f l r/n := hτ.trans (by gcongr)
    calc _ ≤ (n:ℝ) * (height f l r/n + height f l r/n) := by rw [e]; gcongr
      _ = _ := by field_simp; ring
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
  have e1 (x : ℝ) (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  rw [mul_pow (2 * _), mul_pow 2, e1 _ hn'.le, e1 _ hγ]
  have h6 := mul_le_mul_of_nonneg_left (h.mean_bias hlr) hn'.le
  calc _ = (n * bias f l r)^2 * (n * bias f l r) := by ring
    _ ≤ (2 * height f l r)^2 * (n * bias f l r) := by gcongr
    _ = 4 * (n * (height f l r^2 * bias f l r)) := by ring
    _ ≤ _ := by nlinarith [mul_nonneg hn'.le hγ]

end LDens
end OracleCount.SquareRisk.Block
