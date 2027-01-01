module

public import SquareRisk.Pilot.Mean
public import SquareRisk.Pilot.Levels

/-! # The last level

On parts of length at most 1/(2m²) the best line costs at most the minimum of its error and the
price, plus the part of ∫f² where f > m^(1/3) (`tl`). This part is o(m^(-2/3)) by the moment of f. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Pilot
open JumpRisk GeneralPilot
variable {f : ℝ → ℝ} {m : ℕ} {a w G : ℝ} {k : ℕ}

open Classical in
/-- The square of f where f is above G. -/
def top (f : ℝ → ℝ) (G x : ℝ) : ℝ := if G < f x then f x ^ 2 else 0

/-- Its integral over a part. -/
def tl (f : ℝ → ℝ) (G a w : ℝ) : ℝ := ∫ x in a..(a+w), top f G x

theorem top_nonneg (f : ℝ → ℝ) (G x : ℝ) : 0 ≤ top f G x := by
  unfold top; split_ifs <;> positivity

theorem top_le (f : ℝ → ℝ) (G x : ℝ) : top f G x ≤ f x ^ 2 := by
  unfold top; split_ifs
  · exact le_rfl
  · positivity

theorem top_meas (h : Measurable f) (G : ℝ) : Measurable (top f G) := by
  classical
  exact Measurable.ite (measurableSet_lt measurable_const h) (h.pow_const 2) measurable_const

theorem tl_nonneg (hw : 0 ≤ w) : 0 ≤ tl f G a w :=
  intervalIntegral.integral_nonneg (by linarith) fun _ _ => top_nonneg _ _ _

theorem top_int (h : QDens f) (G : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (top f G) volume a b :=
  (h.nice a b ha hab hb).2.mono_fun (top_meas h.meas G).aestronglyMeasurable
    (ae_of_all _ fun x => by
      beta_reduce
      rw [Real.norm_of_nonneg (top_nonneg _ _ _), Real.norm_of_nonneg (sq_nonneg _)]
      exact top_le _ _ _)

theorem tl_add (h : QDens f) (ha : 0 ≤ a) (hw : 0 < w) (hb : a + w ≤ 1) :
    tl f G a (w/2) + tl f G (a + w/2) (w/2) = tl f G a w := by
  unfold tl
  rw [intervalIntegral.integral_add_adjacent_intervals
    (top_int h G ha (by linarith) (by linarith))
    (top_int h G (by linarith) (by linarith) (by linarith)), show a + w/2 + w/2 = a + w by ring]

/-- **Very short parts.** -/
theorem short_part (h : QDens f) (hm : 0 < m) (hk : 1 ≤ k) (ha : 0 ≤ a) (hw : 0 < w)
    (hb : a + w ≤ 1) (hG : 0 ≤ G) (hw2 : 2 * (G * (m * w)) ≤ 1) :
    rss f a w ≤ min (lineErr f a (a+w)) (pr k (rate m w) (m * mo0 f a w) / (m ^ 2 * w)) +
      2 * tl f G a w := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h0 := mo0_nonneg (a := a) h hw.le
  have ht := tl_nonneg (f := f) (G := G) (a := a) hw.le
  obtain ⟨i1, i2⟩ := h.nice a (a+w) ha (by linarith) hb
  have h1 := rss_le h.nice ha hw hb
  have h2 : lineErr f a (a+w) ≤ G * mo0 f a w + tl f G a w := by
    have h3 : lineErr f a (a+w) ≤ ∫ y in a..(a+w), (f y - (0:ℝ × ℝ).1 - (0:ℝ × ℝ).2 * y) ^ 2 :=
      ciInf_le ⟨0, by
        rintro _ ⟨c, rfl⟩
        exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _⟩ 0
    refine h3.trans ?_
    rw [mo0, tl, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i1.const_mul G) (top_int h G ha (by linarith) hb)]
    refine intervalIntegral.integral_mono_on (by linarith) ?_
      ((i1.const_mul G).add (top_int h G ha (by linarith) hb)) fun x _ => ?_
    · simpa using i2
    · have := h.nonneg x
      simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, zero_mul]
      unfold top
      split_ifs with c
      · have := mul_nonneg hG this; linarith
      · nlinarith [not_lt.mp c]
  have h4 : 2 * (G * mo0 f a w) ≤ pr k (rate m w) (m * mo0 f a w) / (m ^ 2 * w) := by
    rw [le_div_iff₀ (by positivity), pr]
    have h5 := log_nonneg' (rate_nonneg m w) (mul_nonneg hm'.le h0)
    have h6 : 1 ≤ (k:ℝ) * (1 + Real.log (1 + rate m w * (m * mo0 f a w))) := by nlinarith
    calc _ = 2 * (G * (m * w)) * (m * mo0 f a w) := by ring
      _ ≤ 1 * (m * mo0 f a w) := by gcongr
      _ ≤ _ := by gcongr
  rcases min_choice (lineErr f a (a+w)) (pr k (rate m w) (m * mo0 f a w) / (m ^ 2 * w)) with c | c
  · rw [c]; linarith
  · rw [c]; linarith [mul_nonneg hG h0]

/-- Powers of f above a level. -/
theorem high_le {δ t r : ℝ} (hr : 0 ≤ r) (hr4 : r ≤ 4 + δ) (ht : 0 < t) (x : ℝ)
    (hx : t < f x) : f x ^ r ≤ t ^ (-(4 + δ - r)) * f x ^ (4+δ) := by
  have h1 : 0 < f x := ht.trans hx
  have e : f x ^ r = f x ^ (-(4 + δ - r)) * f x ^ (4+δ) := by
    rw [← Real.rpow_add h1]; congr 1; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos ht hx.le (by linarith)) (by positivity)

theorem tl_le (h : QDens f) {δ : ℝ} (hδ : 0 < δ)
    (hi : Integrable (fun x => f x ^ (4+δ)) unitVol) (hG : 0 < G) :
    tl f G 0 1 ≤ G ^ (-(2+δ)) * ∫ x, f x ^ (4+δ) ∂unitVol := by
  rw [tl, zero_add, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => top_nonneg _ _ _) (hi.const_mul _)
    (ae_of_all _ fun x => ?_)
  have h0 := h.nonneg x
  simp only [top]
  split_ifs with c
  · have := high_le (f := f) (δ := δ) (r := 2) (by norm_num) (by linarith) hG x c
    rw [show -(4 + δ - 2) = -(2+δ) by ring] at this
    exact_mod_cast this
  · positivity

/-- **The top of f does not matter.** -/
theorem tl_small (h : QDens f) (hc : Cheap f) :
    Tendsto (fun m : ℕ => (m:ℝ) ^ (2/3:ℝ) * tl f ((m:ℝ) ^ (1/3:ℝ)) 0 1) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hi⟩ := hc.moment
  have h1 : Tendsto (fun m : ℕ => (m:ℝ) ^ (-(δ/3)) * ∫ x, f x ^ (4+δ) ∂unitVol) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by positivity : 0 < δ/3)).comp
      tendsto_natCast_atTop_atTop).mul_const (∫ x, f x ^ (4+δ) ∂unitVol)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun m => mul_nonneg (by positivity)
    (tl_nonneg zero_le_one)) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  refine (mul_le_mul_of_nonneg_left (tl_le h hδ hi (by positivity)) (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← Real.rpow_mul hm'.le, ← Real.rpow_add hm']
  congr 2; ring

end OracleCount.SquareRisk.Pilot
