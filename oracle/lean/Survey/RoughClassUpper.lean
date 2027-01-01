import Survey.RoughClassLower
import RoughRisk.Pilot.Main

/-! # An estimator with the rate n^(-2/3) on every class of rough densities with p > 2/3

The estimator is `lineEst`, the first estimate of the rule for rough densities. It does not know p, M or v, and it is not a
histogram. Halve an interval as long as its squared bias is above 1/m. At the level l at most 2^l intervals are halved, and
at most v m^(p/2) 2^(-l(3p/2-1)). The two bounds meet at 2^l = m^(1/3) and fall geometrically on both sides, so the tree has
at most a constant times m^(1/3) pieces, for the whole class. -/

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section
namespace Survey
open OracleCount OracleCount.RoughRisk OracleCount.JumpRisk

variable {p M v r : ℝ} {f : ℝ → ℝ}

/-- **The number of bad intervals of one level**, from the roughness of order p. -/
theorem level_le (h : RoughLE f p v) (hp : 0 < p) (hr : 0 < r) (l : ℕ) :
    (cnt f (1/r^3) l 0 1 : ℝ) ≤ v * r * (r * (1/2)^l)^(3*p/2-1) := by
  obtain ⟨S, h1, h2, -, h4⟩ := unit_family f (1/r^3) l
  have hw : (0:ℝ) < (1/2)^l := by positivity
  have h5 : (cnt f (1/r^3) l 0 1 : ℝ) * (r^(-(3*p/2)) * ((1/2:ℝ)^l)^(1-3*p/2)) ≤ v := by
    refine le_trans ?_ (h S h2)
    rw [← h1, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun I hI => ?_
    obtain ⟨a1, a2⟩ := h4 I hI
    have a3 := (bias_of_bad a2).le
    have a4 : I.2 - I.1 = (1/2:ℝ)^l := by rw [a1, one_div_pow]
    rw [a4]
    calc _ = (1/r^3/(1/2:ℝ)^l)^(p/2) * ((1/2:ℝ)^l)^(1-p) := by
          rw [Real.div_rpow (by positivity) hw.le, one_div (r^3), Real.inv_rpow (by positivity), ← Real.rpow_natCast r 3,
            ← Real.rpow_mul hr.le, ← Real.rpow_neg hr.le, show ((3:ℕ):ℝ)*(p/2) = 3*p/2 by push_cast; ring,
            show 1-3*p/2 = 1-p-p/2 by ring, Real.rpow_sub hw (1-p)]
          field_simp
      _ ≤ _ := by gcongr
  rw [← le_div_iff₀ (by positivity)] at h5
  refine h5.trans_eq ?_
  rw [Real.mul_rpow hr.le hw.le, Real.rpow_neg hr.le, show 1-3*p/2 = -(3*p/2-1) by ring, Real.rpow_neg hw.le,
    Real.rpow_sub hr, Real.rpow_one]
  field_simp

/-- **All levels together.** -/
theorem levels_le (h : RoughLE f p v) (hp : 2/3 < p) (hv : 0 ≤ v) (hr : 1 ≤ r) (d : ℕ) :
    ∑ l ∈ Finset.range d, (cnt f (1/r^3) l 0 1 : ℝ) ≤ (2 + v/(1-(1/2)^(3*p/2-1))) * r := by
  have hr0 : 0 < r := by linarith
  have hs : 0 < 3*p/2-1 := by linarith
  set ρ : ℝ := (1/2)^(3*p/2-1) with hρ
  have h0 : 0 < ρ := by positivity
  have h1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs
  obtain ⟨K, k1, k2⟩ := exists_nat_pow_near hr one_lt_two
  calc _ ≤ ∑ l ∈ Finset.range (K + 1 + d), (cnt f (1/r^3) l 0 1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity
    _ = ∑ l ∈ Finset.range (K + 1), (cnt f (1/r^3) l 0 1 : ℝ) + ∑ t ∈ Finset.range d, (cnt f (1/r^3) (K+1+t) 0 1 : ℝ) :=
        Finset.sum_range_add _ _ _
    _ ≤ 2*r + v*r*(1-ρ)⁻¹ := by
        refine add_le_add ?_ ?_
        · calc _ ≤ ∑ l ∈ Finset.range (K+1), (2:ℝ)^l := Finset.sum_le_sum fun l _ => by exact_mod_cast cnt_le l 0 1
            _ = 2^(K+1) - 1 := by rw [geom_sum_eq (by norm_num)]; norm_num
            _ ≤ _ := by rw [pow_succ]; linarith
        · calc _ ≤ ∑ t ∈ Finset.range d, v*r*ρ^t := Finset.sum_le_sum fun t _ => by
                refine (level_le h (by linarith) hr0 _).trans ?_
                gcongr
                rw [hρ, show ((1/2:ℝ)^(3*p/2-1))^t = ((1/2:ℝ)^t)^(3*p/2-1) by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
                    Real.rpow_natCast]]
                gcongr
                rw [pow_add, ← mul_assoc]
                refine mul_le_of_le_one_left (by positivity) ?_
                rw [one_div_pow, mul_one_div, div_le_one (by positivity)]
                exact k2.le
            _ = v*r*∑ t ∈ Finset.range d, ρ^t := by rw [Finset.mul_sum]
            _ ≤ _ := by
                gcongr
                rw [← tsum_geometric_of_lt_one h0.le h1]
                exact (summable_geometric_of_lt_one h0.le h1).sum_le_tsum _ fun _ _ => by positivity
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- One tree for each density of the class, with one bound for the number of its pieces. -/
theorem tree_class (h : RoughClass p M v f) (hp : 2/3 < p) (hv : 0 ≤ v) (hr : 1 ≤ r) :
    ∃ T : Tree, (T.leaves : ℝ) ≤ (3 + v/(1-(1/2)^(3*p/2-1))) * r ∧ JumpRisk.Good f T 0 1 (1/r^3 * T.leaves) := by
  have hB := h.bdens
  have he : 0 < 1/r^3 := by positivity
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (M^2/(1/r^3)) one_lt_two
  obtain ⟨T, t1, t2⟩ := tree_cnt (f := f) (e := 1/r^3) d 0 1 fun b => by
    refine ⟨0, 0, ?_⟩
    have hw : (0:ℝ) < 1/2^d := by positivity
    have h3 := intervalIntegral.integral_mono_on (a := b) (b := b + 1/2^d) (by linarith)
      (line_int hB (u := fun x => 0 + 0 * (x - (b + 1/2^d/2))) (by fun_prop) _ _)
      (intervalIntegrable_const (c := M^2)) fun x _ => by
        rw [zero_mul, add_zero, zero_sub, neg_sq]
        exact pow_le_pow_left₀ (h.nonneg x) (h.le x) 2
    refine h3.trans ?_
    rw [div_lt_iff₀ he] at hd
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨T, ?_, t2⟩
  have h3 : (T.leaves : ℝ) ≤ 1 + ∑ l ∈ Finset.range d, (cnt f (1/r^3) l 0 1 : ℝ) := by exact_mod_cast t1
  linarith [levels_le h.roughLE hp hv hr d]

/-- The mean squared error of the estimate, in terms of its part on m = n/3 observations. -/
theorem est_risk (h : BDens f M) (n : ℕ) :
    Integrable (fun X => GeneralPilot.sqDist (lineEst oneTree_good n X) f) (GeneralPilot.sampleLaw f n) ∧
    ∫ X, GeneralPilot.sqDist (lineEst oneTree_good n X) f ∂GeneralPilot.sampleLaw f n =
      ∫ p, GeneralPilot.sqDist (piece oneTree_good (size (n/3)) (n/3) p) (onLine f)
        ∂threeLaw (moved (densLaw f) 0) (n/3) := by
  have := h.prob
  have := moved_prob (densLaw f) 0
  have hi : Integrable (fun p => GeneralPilot.sqDist (piece oneTree_good (size (n/3)) (n/3) p) (onLine f))
      (threeLaw (moved (densLaw f) 0) (n/3)) :=
    loss_integrable (measurable_piece oneTree_good _ _) (piece_cand oneTree_good) (unit_box h).cand
  have e (X : Fin n → ℝ) : GeneralPilot.sqDist (lineEst oneTree_good n X) f =
      GeneralPilot.sqDist (piece oneTree_good (size (n/3)) (n/3) (parts 0 X)) (onLine f) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    have h2 : ⌈x⌉ - 1 = 0 := by rw [show ⌈x⌉ = 1 from Int.ceil_eq_iff.mpr (by simpa using hx)]; rfl
    simp only [lineEst, h2, cellEst, Int.cast_zero, sub_zero, onLine, indicator_of_mem hx]
  have hp := parts_law (P := densLaw f) n 0
  simp only [e]
  refine ⟨hp.integrable_comp_of_integrable hi, ?_⟩
  rw [← hp.map_eq] at hi ⊢
  exact (integral_map hp.aemeasurable hi.aestronglyMeasurable).symm

/-- **The risk of the estimate on the class.** -/
theorem est_class (hp : 2/3 < p) (hM : 0 < M) (hv : 0 < v) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ f, RoughClass p M v f →
    ∫ X, GeneralPilot.sqDist (lineEst oneTree_good n X) f ∂GeneralPilot.sampleLaw f n ≤ A * (n:ℝ)^(-(2/3:ℝ)) := by
  have h1 : (1/2:ℝ)^(3*p/2-1) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  set D := 3 + v/(1-(1/2)^(3*p/2-1)) with hD
  have D0 : 0 < D := by have : 0 < 1-(1/2:ℝ)^(3*p/2-1) := by linarith
                        positivity
  refine ⟨4*(800*(D+M*(D+1))), by positivity, ?_⟩
  have h3 : Tendsto (fun n : ℕ => n/3) atTop atTop := Nat.tendsto_div_const_atTop three_ne_zero
  have hc : Tendsto (fun m : ℕ => (m:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h3.eventually (eventually_gt_atTop 0), h3.eventually (tendsto_natCast_atTop_atTop.eventually_ge_atTop M),
    h3.eventually (size_small.eventually (ge_mem_nhds one_pos)), h3.eventually (hc.eventually_ge_atTop D)]
    with n n0 nM ns nD f hf
  rw [(est_risk hf.bdens n).2]
  set m := n/3
  obtain ⟨r, r1, r2, r3, r4⟩ := cube_root n0
  rw [← r1] at ns nD
  have hr0 : 0 < r := by linarith
  have := hf.bdens.prob
  have := moved_prob (densLaw f) 0
  have hT : TreeRisk M (onLine f) m (∫ p, GeneralPilot.sqDist (piece oneTree_good (size m) m p) (onLine f)
      ∂threeLaw (moved (densLaw f) 0) m) := fun T hT e he =>
    piece_risk oneTree_good (unit_box hf.bdens) hM (nM.trans (le_two_pow_size m)) n0 (le_two_pow_size m) hT he
  obtain ⟨T, t1, t2⟩ := tree_class hf hp hv.le r2
  have t3 : (T.leaves:ℝ)/r ≤ D := (div_le_iff₀ hr0).mpr t1
  have t4 : (T.leaves:ℝ) ≤ m := by
    rw [r3]; exact t1.trans (by nlinarith [mul_le_mul nD r2 zero_le_one hr0.le])
  have h4 := hT.scaled r2 r3 t4 (good_congr (g := onLine f) (fun x hx => indicator_of_mem hx _)
    le_rfl zero_le_one (zero_add _).le t2)
  rw [show r^2 * (1/r^3*T.leaves) = T.leaves/r by field_simp] at h4
  set R := ∫ p, GeneralPilot.sqDist (piece oneTree_good (size m) m p) (onLine f) ∂threeLaw (moved (densLaw f) 0) m
  have h5 : r^2 * R ≤ 800*(D+M*(D+1)) := h4.trans (by gcongr)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h6 : (n:ℝ)^(2/3:ℝ) ≤ 4*r^2 := by
    have e4 : (4:ℝ) = 8^(2/3:ℝ) := by
      rw [show (8:ℝ) = 2^(3:ℝ) by norm_num, ← Real.rpow_mul two_pos.le]; norm_num
    rw [← r4, e4, ← Real.mul_rpow (by norm_num) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    exact_mod_cast (by omega : n ≤ 8*(n/3))
  have hR : 0 ≤ R := integral_nonneg fun _ => GeneralPilot.sqDist_nonneg _ _
  rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h6 hR]

/-- **The rate for all estimators is n^(-2/3) if p > 2/3.** One estimator h has it for all p > 2/3, M > 1 and v > 0, and it
knows none of them. No estimator has a better rate on any class. The density may be 0 on a part of [0,1]. The estimator h is
not a histogram. -/
theorem class_rate : ∃ h : ∀ n, Sample n → ℝ → ℝ, (∀ n, Measurable (uncurry (h n))) ∧
    ∀ p M v : ℝ, 2/3 < p → 1 < M → 0 < v → ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
      (∀ᶠ n : ℕ in atTop, ∀ f, RoughClass p M v f →
        ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((h n X x - f x)^2)) ∂samples f n ≤
          ENNReal.ofReal (A * (n:ℝ)^(-(2/3:ℝ)))) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ g : Sample n → ℝ → ℝ, Measurable (uncurry g) → ∃ f, RoughClass p M v f ∧
        ENNReal.ofReal (c * (n:ℝ)^(-(2/3:ℝ))) ≤
          ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((g X x - f x)^2)) ∂samples f n := by
  have hq := fun n => linePilot oneTree_good n
  refine ⟨fun n => lineEst oneTree_good n, fun n => (hq n).meas, fun p M v hp hM hv => ?_⟩
  obtain ⟨A, hA, H⟩ := est_class hp (by linarith : 0 < M) hv
  obtain ⟨c, hc, L⟩ := class_lower (by linarith : 0 < p) hM hv
  refine ⟨c, A, hc, hA, H.mono fun n H f hf => ?_, L⟩
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (H f hf))
  rw [ofReal_integral_eq_lintegral_ofReal (est_risk hf.bdens n).1 (ae_of_all _ fun _ => GeneralPilot.sqDist_nonneg _ _),
    samples_eq, unit_eq]
  refine lintegral_congr fun X => ?_
  have hi : Integrable (fun x => (lineEst oneTree_good n X x - f x)^2) (volume.restrict (Ioc 0 1)) :=
    (((hq n).memLp X).restrict _ |>.sub hf.bdens.memLp).integrable_sq
  rw [GeneralPilot.sqDist, intervalIntegral.integral_of_le zero_le_one,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  rfl

end Survey
