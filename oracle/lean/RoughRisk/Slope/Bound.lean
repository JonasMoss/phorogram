module

public import RoughRisk.Slope.Good

/-! # The slope exists almost everywhere, and the bound for its integral

If the sums of b(I)^(2/3) over the families in [c,e] are at most V, then f has a slope D at almost
every x in (c,e), and ∫ (D²/12)^(1/3) ≤ V. The bound is Fatou's lemma for equal bins, since
b(I)²/|I|³ is at least about D(x)²/12 for the short intervals around x. -/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk

variable {f : ℝ → ℝ} {M c e V x d : ℝ}

/-- **A slope almost everywhere.** -/
theorem ae_slope (h : BDens f M) (hc : 0 ≤ c) (he : e ≤ 1) (hV : RoughOn f c e V) :
    ∀ᵐ x, x ∈ Ioo c e → SlopeAt f x (slope f x) := by
  have h1 : ∀ᵐ x, ∀ K : ℕ, x ∈ {x | x ∈ Ioo c e ∧ Flat f c e K x ∧ Leb f x} →
      SlopeAt f x (slope f x) := by
    refine ae_all_iff.mpr fun K => ?_
    set S := {x | x ∈ Ioo c e ∧ Flat f c e K x ∧ Leb f x}
    have hK : (0:ℝ) ≤ K := Nat.cast_nonneg K
    have hl : LipschitzOnWith (8*K : ℝ≥0) f S := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.dist_eq, Real.dist_eq]
      push_cast
      rcases lt_trichotomy x y with hxy | hxy | hxy
      · rw [abs_sub_comm x y, abs_of_pos (sub_pos.mpr hxy)]
        exact flat_lip h hK hx.1 hy.1 hx.2.1 hx.2.2 hy.2.1 hy.2.2 hxy
      · simp [hxy]
      · rw [abs_sub_comm (f x), abs_of_pos (sub_pos.mpr hxy)]
        exact flat_lip h hK hy.1 hx.1 hy.2.1 hy.2.2 hx.2.1 hx.2.2 hxy
    obtain ⟨g, hg, hfg⟩ := hl.extend_real
    filter_upwards [hg.ae_differentiableAt_real,
      ae_imp_of_ae_restrict (Besicovitch.ae_tendsto_measure_inter_div volume S)] with x h2 h3 hx
    exact (slopeAt_of_close h hg.continuous (hfg hx) h2.hasDerivAt
      (ext_close h hK hg hfg (fun s hs => hs.2) hx.1 (h3 hx))).slopeAt
  filter_upwards [h1, ae_flat hc he hV, ae_leb h] with x h2 h3 h4 hx
  obtain ⟨K, hK⟩ := h3 hx
  exact h2 K ⟨hx, hK, h4⟩

/-- The bias of a line. -/
theorem line_bias (A d l L : ℝ) (hL : 0 ≤ L) :
    d^2*L^3/12 ≤ ∫ y in l..(l+L), (A + d*y)^2 := by
  have h1 : ∫ y in l..(l+L), (A + d*y)^2 = L*(A + d*(l+L/2))^2 + d^2*L^3/12 := by
    have e : ∀ y, (A + d*y)^2 = A^2 + 2*A*d*y + d^2*y^2 := fun y => by ring
    simp only [e]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow, smul_eq_mul]
    norm_num; ring
  rw [h1]
  have : 0 ≤ L*(A + d*(l+L/2))^2 := by positivity
  linarith

/-- **The bias of the short intervals around x** is at least about d²/12 times the cubed length. -/
theorem SlopeAt.bias_ge (hs : SlopeAt f x d) (h : BDens f M) {t : ℝ} (ht : t < d^2/12) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ l, l ≤ x → x ≤ l+L → t*L^3 ≤ bias f l (l+L) := by
  obtain ⟨s, hs0, hs1⟩ : ∃ s : ℝ, 0 < s ∧ (1+s)*t < d^2/12 := by
    refine ⟨(d^2/12-t)/(2*(|t|+1)), div_pos (by linarith) (by positivity), ?_⟩
    have h1 : (d^2/12-t)/(2*(|t|+1)) * t ≤ (d^2/12-t)/2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [le_abs_self t]
    linarith
  have hε : 0 < (d^2/12 - (1+s)*t)/(1+1/s) := div_pos (by linarith) (by positivity)
  filter_upwards [hs.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with L h1 (hL : 0 < L) l hl hr
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
  set m := (prim f (l+L) - prim f l)/(l+L-l)
  have i1 : IntervalIntegrable (fun y => (f y - f x - d*(y-x))^2) volume (x-L) (x+L) := by
    simpa only [sub_sub] using sub_sq_ii h (v := fun y => f x + d*(y-x)) (by fun_prop) (x-L) (x+L)
  have i2 : IntervalIntegrable (fun y => (f y - f x - d*(y-x))^2) volume l (l+L) := by
    simpa only [sub_sub] using sub_sq_ii h (v := fun y => f x + d*(y-x)) (by fun_prop) l (l+L)
  have h2 : ∫ y in l..(l+L), (f y - f x - d*(y-x))^2 ≤
      ∫ y in (x-L)..(x+L), (f y - f x - d*(y-x))^2 :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_of_all _ fun _ => sq_nonneg _) i1
  have h3 := line_bias (f x - d*x - m) d l L hL.le
  have h4 := intervalIntegral.integral_mono_on (by linarith : l ≤ l+L)
    (Continuous.intervalIntegrable (by fun_prop) _ _ :
      IntervalIntegrable (fun y => (f x - d*x - m + d*y)^2) volume l (l+L))
    (((h.sq_int m l (l+L)).const_mul (1+s)).add (i2.const_mul (1+1/s))) fun y _ => by
      have h5 : 0 ≤ 1/s*(s*(f y - m) + (f y - f x - d*(y-x)))^2 := by positivity
      have h6 : (1+s)*(f y - m)^2 + (1+1/s)*(f y - f x - d*(y-x))^2 - (f x - d*x - m + d*y)^2 =
        1/s*(s*(f y - m) + (f y - f x - d*(y-x)))^2 := by field_simp; ring
      linarith
  rw [intervalIntegral.integral_add ((h.sq_int m l (l+L)).const_mul _) (i2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h4
  change _ ≤ (1+s)*bias f l (l+L) + _ at h4
  have h7 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1+1/s)
  have h8 : (1+s)*(t*L^3) ≤ (1+s)*bias f l (l+L) := by nlinarith
  exact le_of_mul_le_mul_left h8 (by linarith)

end OracleCount.RoughRisk
