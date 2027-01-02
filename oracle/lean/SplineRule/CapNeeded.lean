import SplineRule.Parts
import SplineRule.Distance

/-! # Some limit on the cells is needed

Separate pieces of any order `s ≥ 1`. A rule gets a function `d` in place of f^(s) and picks the cuts that
minimize `crit`. Let `d` be zero on [0,η]. With no limit on the cells, every near minimizer is then bad, at every
sample with observations in [0,1).

* `exists_near`: near minimizers exist, so the statements below are not empty.
* `merge_crit`: merging the cells to the left of a cut in [0,η] lowers `crit` by the squared change of the fit.
* `flat_far`: so the loss is at least half the squared distance from f to polynomials of degree below `s` on an
  interval of length η/2 in [0,η], less τ. This holds for every square integrable `f`.
* `flat_loss`: for a polynomial `f` of degree `s` the loss is at least ½ b_s a² (η/2)^(2s+1) - τ.
* `limit_needed`: for the density (s+1)x^s there are such `d` that converge to f^(s) in L², while the scaled loss
  of all near minimizers tends to infinity, uniformly over the samples.

For `s = 1` the last two are `flat_loss` and `cap_needed` in SlopeRule/CapNeeded.lean. -/

open MeasureTheory Set Polynomial Filter
open scoped Nat Topology Finset
noncomputable section
namespace SplineRule
variable {n m s : ℕ} {X : Fin n → ℝ} {f d u : Fun} {V : Submodule ℝ Fun} {Z : Finset ℝ} {η τ c : ℝ}

/-- `V` nearly minimizes `crit`, up to `τ`, among separate pieces of order `s` with any finite set of cuts. By
`closest_iff_crit`, for a pilot `g` in H^s and `d = g^(s)` this says that the fit is closest to `g`, up to `τ`. -/
def Near (s : ℕ) (d : Fun) (X : Fin n → ℝ) (V : Submodule ℝ Fun) (τ : ℝ) : Prop :=
  V ∈ separateSpaces s ∧ ∀ V' ∈ separateSpaces s, crit s X d (fit V X) ≤ crit s X d (fit V' X) + τ

/-! ## Near minimizers exist -/

theorem pair_sq_le {u v : Fun} (hu : Square u) (hv : Square v) : |pair u v| ≤ √(pair u u) * √(pair v v) := by
  have h (w : Fun) (hw : Square w) : √(pair w w) = ‖hw.toLp w‖ := by
    rw [← inner_toLp hw hw, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [h u hu, h v hv, ← inner_toLp hu hv]
  exact abs_real_inner_le_norm _ _

theorem gap_bound (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) {h : Fun} (hh : Square h) {x : ℝ} (hx : x ≤ 1) :
    |gap s X h x| ≤ 1 + √(pair h h) := by
  have hr := ramp_square (s - 1) hx
  have h1 : |mean X fun y => ramp (s - 1) (x - y)| ≤ 1 := by
    rw [mean, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => ramp_nonneg _ _) n.cast_nonneg)]
    refine div_le_one_of_le₀ ?_ n.cast_nonneg
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ramp_le _ (by linarith [(hX i).1])).trans ?_
    simp
  have h2 : pair (fun y => ramp (s - 1) (x - y)) (fun y => ramp (s - 1) (x - y)) ≤ 1 := by
    have h3 : ∫ _ in (0:ℝ)..1, (1:ℝ) = 1 := by simp
    rw [← h3]
    refine intervalIntegral.integral_mono_on zero_le_one (hr.mul hr) intervalIntegrable_const fun y hy => ?_
    have h4 := ramp_nonneg (s - 1) (x - y)
    have h5 := ramp_le (s - 1) (t := x - y) (by linarith [hy.1])
    nlinarith
  have h6 := (pair_sq_le hh hr).trans
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr h2))
  exact (abs_sub _ _).trans (add_le_add h1 h6)

/-- **Near minimizers exist** for every square integrable `d` and `τ > 0`. -/
theorem exists_near (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hd : Square d) (hτ : 0 < τ) : ∃ V, Near s d X V τ := by
  have hbd : BddBelow (range fun V : separateSpaces s => crit s X d (fit V X)) := by
    set D := ∫ x in (0:ℝ)..1, |d x|
    refine ⟨-2 * D - D ^ 2, ?_⟩
    rintro _ ⟨V, rfl⟩
    have hh := (separate_fitSpace V V.2).square _ (fit_mem V X)
    beta_reduce
    set h := fit V X
    have h1 : |pair (gap s X h) d| ≤ (1 + √(pair h h)) * D := by
      rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one (.of_forall fun x hx => ?_)
        (hd.int.abs.const_mul _)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (gap_bound hX hh hx.2) (abs_nonneg _)
    have h2 : |2 * (-1) ^ s * pair (gap s X h) d| ≤ 2 * ((1 + √(pair h h)) * D) := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_two]; linarith
    have h3 : √(pair h h) ^ 2 = pair h h := Real.sq_sqrt
      (intervalIntegral.integral_nonneg zero_le_one fun x _ => mul_self_nonneg _)
    rw [crit]
    nlinarith [neg_abs_le (2 * (-1) ^ s * pair (gap s X h) d), sq_nonneg (√(pair h h) - D)]
  have : Nonempty (separateSpaces s) := separate_nonempty.to_subtype
  obtain ⟨V, hV⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right
    (⨅ V : separateSpaces s, crit s X d (fit V X)) hτ)
  exact ⟨V, V.2, fun V' hV' => hV.le.trans (by gcongr; exact ciInf_le hbd ⟨V', hV'⟩)⟩

/-! ## Merging the cells to the left of c -/

/-- The cuts from `c` on. -/
def from_ (c : ℝ) (Z : Finset ℝ) : Finset ℝ := {z ∈ Z | c ≤ z}

theorem count_from_left {x : ℝ} (hx : x < c) : #{z ∈ from_ c Z | z ≤ x} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z hz h
  exact absurd ((Finset.mem_filter.mp hz).2.trans h) (not_le.mpr hx)

theorem count_left {x : ℝ} (hx : x < c) : #{z ∈ Z | z ≤ x} ≤ #{z ∈ Z | z < c} :=
  Finset.card_le_card fun z hz => by
    simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans_lt hx⟩

theorem count_from_right {x : ℝ} (hx : c ≤ x) :
    #{z ∈ Z | z ≤ x} = #{z ∈ from_ c Z | z ≤ x} + #{z ∈ Z | z < c} := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext z
    simp only [from_, Finset.mem_filter, Finset.mem_union]
    constructor
    · intro h; rcases lt_or_ge z c with h1 | h1
      · exact .inr ⟨h.1, h1⟩
      · exact .inl ⟨⟨h.1, h1⟩, h.2⟩
    · rintro (h | h)
      · exact ⟨h.1.1, h.2⟩
      · exact ⟨h.1, h.2.le.trans hx⟩
  · rw [Finset.disjoint_left]; intro z hz hz'
    simp only [from_, Finset.mem_filter] at hz hz'
    exact absurd hz.1.2 (not_le.mpr hz'.2)

/-- Fewer cuts, a smaller space. -/
theorem pieces_from_le : pieces s (from_ c Z) ≤ pieces s Z := by
  rintro v ⟨p, hp, hv⟩
  refine ⟨fun k => p (k - #{z ∈ Z | z < c}), fun k => hp _, fun x => ?_⟩
  rw [hv x]
  beta_reduce
  rcases lt_or_ge x c with h | h
  · rw [count_from_left h, Nat.sub_eq_zero_of_le (count_left h)]
  · rw [count_from_right (Z := Z) h, Nat.add_sub_cancel]

/-- Replace a member by one polynomial to the left of a cut `c`. The result has no cuts there. -/
theorem replace_left (hc : c ∈ Z) (hu : u ∈ pieces s Z) {q : ℝ[X]} (hq : q ∈ degreeLT ℝ s) :
    (fun x => if x < c then q.eval x else u x) ∈ pieces s (from_ c Z) := by
  obtain ⟨p, hp, hu⟩ := hu
  refine ⟨fun k => if k = 0 then q else p (k + #{z ∈ Z | z < c}), fun k => ?_, fun x => ?_⟩
  · beta_reduce; split_ifs
    exacts [hq, hp _]
  · by_cases h : x < c
    · simp [h, count_from_left h]
    · have h1 : #{z ∈ from_ c Z | z ≤ x} ≠ 0 := Finset.card_ne_zero_of_mem
        (a := c) (by simp [from_, hc, not_lt.mp h])
      beta_reduce
      rw [ite_eq_right h, ite_eq_right h1, hu x, count_from_right (not_lt.mp h)]

/-- **Merging costs nothing where `d` is zero.** The criterion falls by the squared change of the fit. -/
theorem merge_crit (hs : 1 ≤ s) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hc : c ∈ Z) (hc0 : c ∈ Icc (0:ℝ) 1)
    (hd : ∀ x ∈ Ico 0 c, d x = 0) : crit s X d (fit (pieces s Z) X) =
      crit s X d (fit (pieces s (from_ c Z)) X) +
        loss (fit (pieces s Z) X) (fit (pieces s (from_ c Z)) X) := by
  have hV := FitSpace.pieces s Z
  have hV' := FitSpace.pieces s (from_ c Z)
  have h1 := isFit_fit hV hX
  have h2 := isFit_fit hV' hX
  set h := fit (pieces s Z) X
  set h' := fit (pieces s (from_ c Z)) X
  have hle : pieces s (from_ c Z) ≤ pieces s Z := pieces_from_le
  have hsq := hV.square _ h1.mem
  have hsq' := hV'.square _ h2.mem
  have hum : h - h' ∈ pieces s Z := sub_mem h1.mem (hle h2.mem)
  -- the change of the fit is orthogonal to the smaller space
  have horth (v) (hv : v ∈ pieces s (from_ c Z)) : pair (h - h') v = 0 := by
    rw [pair_sub_left hsq hsq' (hV'.square _ hv), h1.eq v (hle hv), h2.eq v hv, sub_self]
  -- so it is zero from c on
  have hzero : ∀ x ∈ Ico c 1, h x - h' x = 0 := by
    set v : Fun := fun x => if x < c then (0:ℝ[X]).eval x else (h - h') x with hv
    have hvm : v ∈ pieces s (from_ c Z) := replace_left hc hum (zero_mem _)
    have h3 : pair v v = 0 := by
      rw [← horth v hvm]
      simp only [pair]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hv]; split_ifs <;> simp
    have hvs := hV'.square _ hvm
    rw [← inner_toLp hvs hvs, inner_self_eq_zero] at h3
    intro x hx
    have h4 := hV'.definite v hvm (toLp_zero hvs h3) x ⟨hc0.1.trans hx.1, hx.2⟩
    simpa [hv, not_lt.mpr hx.1] using h4
  -- so the integral of the gap against d does not change
  have hgap : pair (gap s X h) d = pair (gap s X h') d := by
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx => ?_
    rcases lt_or_ge x c with hxc | hxc
    · simp [hd x ⟨hx.1.le, hxc⟩]
    · have h3 : pair (h - h') (fun y => ramp (s - 1) (x - y)) = 0 := by
        have hp : ((s - 1)! : ℝ)⁻¹ • (C x - Polynomial.X) ^ (s - 1) ∈ degreeLT ℝ s := by
          refine Submodule.smul_mem _ _ (mem_degreeLT.mpr ((degree_pow_le _ _).trans_lt ?_))
          rw [← neg_sub, degree_neg, degree_X_sub_C, nsmul_one]
          exact_mod_cast Nat.sub_lt hs one_pos
        rw [← horth _ ((IsSplineSpace.pieces hs (from_ c Z)).poly _ hp)]
        refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun y hy => ?_
        rcases lt_or_ge y c with hyc | hyc
        · simp [ramp, hyc.trans_le hxc]; left; ring
        · simp [hzero y ⟨hyc, hy.2⟩]
      rw [pair_sub_left hsq hsq' (ramp_square (s - 1) hx.2.le)] at h3
      congr 1
      simp only [gap, rest]; linarith
  have h5 : pair h h' = pair h' h' := by rw [h1.eq _ (hle h2.mem), h2.eq _ h2.mem]
  rw [crit, crit, hgap, loss_expand hsq hsq', pair_comm h' h, h5]
  ring

/-! ## Every near minimizer is bad -/

theorem square_part {e : Fun} (he : Square e) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    ∫ x in l..r, e x ^ 2 ≤ ∫ x in (0:ℝ)..1, e x ^ 2 := by
  have h1 : IntervalIntegrable (fun x => e x ^ 2) volume 0 1 := by simpa only [sq] using he.mul he
  exact intervalIntegral.integral_mono_interval hl hlr hr (.of_forall fun _ => sq_nonneg _) h1

/-- **Every near minimizer has a long cell, or is close to a fit with one.** -/
theorem flat_far (hs : 1 ≤ s) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hf : Square f) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hd : ∀ x ∈ Ico 0 η, d x = 0) (hV : Near s d X V τ) :
    ∃ l r, 0 ≤ l ∧ r ≤ η ∧ η / 2 ≤ r - l ∧ ∃ q ∈ degreeLT ℝ s,
      (∫ x in l..r, (q.eval x - f x) ^ 2) / 2 - τ ≤ loss f (fit V X) := by
  obtain ⟨⟨Z, hZ, rfl⟩, hmin⟩ := hV
  have hτ : 0 ≤ τ := by linarith [hmin _ ⟨Z, hZ, rfl⟩]
  -- a long stretch without cuts
  have hlong (Y : Finset ℝ) (k : ℕ) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
      (hk : ∀ x ∈ Ioo l r, #{z ∈ Y | z ≤ x} = k) : ∃ q ∈ degreeLT ℝ s,
        ∫ x in l..r, (q.eval x - f x) ^ 2 ≤ loss f (fit (pieces s Y) X) := by
    obtain ⟨p, hp, hv⟩ := fit_mem (pieces s Y) X
    refine ⟨p k, hp k, ?_⟩
    have h1 := square_part (((FitSpace.pieces s Y).square _ (fit_mem (pieces s Y) X)).sub hf) hl hlr hr
    refine le_trans (le_of_eq ?_) h1
    refine intervalIntegral.integral_congr_Ioo_of_le hlr fun x hx => ?_
    simp only [Pi.sub_apply]; rw [hv x, hk x hx]
  rcases Finset.eq_empty_or_nonempty {z ∈ Z | z ≤ η} with h0 | h0
  · obtain ⟨q, hq, h1⟩ := hlong Z 0 le_rfl hη hη1 fun x hx => by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun z hz h => Finset.filter_eq_empty_iff.mp h0 hz (h.trans hx.2.le)
    refine ⟨0, η, le_rfl, le_rfl, by linarith, q, hq, ?_⟩
    have := loss_nonneg f (fit (pieces s Z) X); linarith
  · set c := Finset.max' _ h0
    obtain ⟨hcZ, hcη⟩ := Finset.mem_filter.mp (Finset.max'_mem _ h0)
    have hmax (z) (hz : z ∈ Z) (h : z ≤ η) : z ≤ c := Finset.le_max' _ z (by simp [hz, h])
    have hc0 := hZ c hcZ
    set h := fit (pieces s Z) X
    set h' := fit (pieces s (from_ c Z)) X
    have h1 := hmin _ ⟨from_ c Z, fun z hz => hZ z (Finset.mem_filter.mp hz).1, rfl⟩
    rw [merge_crit hs hX hcZ ⟨hc0.1.le, hc0.2.le⟩ fun x hx => hd x ⟨hx.1, hx.2.trans_le hcη⟩] at h1
    have hsq := (FitSpace.pieces s Z).square _ (fit_mem (pieces s Z) X)
    have hsq' := (FitSpace.pieces s (from_ c Z)).square _ (fit_mem (pieces s (from_ c Z)) X)
    have h2 : loss f h' ≤ 2 * loss f h + 2 * loss h h' := by
      have i1 : IntervalIntegrable (fun x => (h' x - f x) ^ 2) volume 0 1 := by
        simpa only [sq, Pi.sub_apply] using Square.mul (hsq'.sub hf) (hsq'.sub hf)
      have i2 : IntervalIntegrable (fun x => (h x - f x) ^ 2) volume 0 1 := by
        simpa only [sq, Pi.sub_apply] using Square.mul (hsq.sub hf) (hsq.sub hf)
      have i3 : IntervalIntegrable (fun x => (h' x - h x) ^ 2) volume 0 1 := by
        simpa only [sq, Pi.sub_apply] using Square.mul (hsq'.sub hsq) (hsq'.sub hsq)
      simp only [loss]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (i2.const_mul 2) (i3.const_mul 2)]
      refine intervalIntegral.integral_mono_on zero_le_one i1
        ((i2.const_mul 2).add (i3.const_mul 2)) fun x _ => ?_
      nlinarith [sq_nonneg ((h x - f x) - (h' x - h x))]
    rcases le_total (η / 2) c with h3 | h3
    · obtain ⟨q, hq, h4⟩ := hlong (from_ c Z) 0 le_rfl hc0.1.le hc0.2.le fun x hx => count_from_left hx.2
      exact ⟨0, c, le_rfl, hcη, by linarith, q, hq, by linarith⟩
    · obtain ⟨q, hq, h4⟩ := hlong (from_ c Z) 1 hc0.1.le hcη hη1 fun x hx => by
        rw [Finset.card_eq_one]
        refine ⟨c, Finset.ext fun z => ?_⟩
        simp only [from_, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨k1, k2⟩, k3⟩; exact le_antisymm (hmax z k1 (k3.trans hx.2.le)) k2
        · rintro rfl; exact ⟨⟨hcZ, le_rfl⟩, hx.1.le⟩
      exact ⟨c, η, hc0.1.le, le_rfl, by linarith, q, hq, by linarith⟩

/-- **Every near minimizer is bad** for a polynomial of degree `s`, at every sample. Here `s! P_s` is the
derivative of order `s` of `P`. -/
theorem flat_loss (hs : 1 ≤ s) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) {P : ℝ[X]} (hP : P.natDegree ≤ s) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hd : ∀ x ∈ Ico 0 η, d x = 0) (hV : Near s d X V τ) :
    polyConst s * ((s ! : ℝ) * P.coeff s) ^ 2 * (η / 2) ^ (2 * s + 1) / 2 - τ ≤
      loss (fun x => P.eval x) (fit V X) := by
  obtain ⟨l, r, h0, h1, h2, q, hq, h3⟩ := flat_far hs hX P.continuous.continuousOn.square hη hη1 hd hV
  have hq' : q.coeff s = 0 := coeff_eq_zero_of_degree_lt (mem_degreeLT.mp hq)
  have hqd : q.natDegree ≤ s := by
    have := mem_degreeLT.mp hq
    exact natDegree_le_of_degree_le this.le
  have h4 := poly_far (s := s) (q := q - P) ((natDegree_sub_le _ _).trans (max_le hqd hP))
    (show l ≤ r by linarith)
  simp only [coeff_sub, hq', zero_sub, mul_neg, neg_sq, eval_sub] at h4
  have h5 : polyConst s * ((s ! : ℝ) * P.coeff s) ^ 2 * (η / 2) ^ (2 * s + 1) ≤
      polyConst s * ((s ! : ℝ) * P.coeff s) ^ 2 * (r - l) ^ (2 * s + 1) := by
    have := (polyConst_pos s).le
    gcongr
  linarith

/-! ## The limit is needed -/

/-- The function `a`, but 0 up to `η`. -/
def flat (a η x : ℝ) : ℝ := if x < η then 0 else a

/-- (s+1) x^s is a density on [0,1], and its derivative of order `s` is (s+1)!. -/
theorem power_density (s : ℕ) : (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ (s + 1 : ℝ) * x ^ s) ∧
    (∫ x in (0:ℝ)..1, (s + 1 : ℝ) * x ^ s) = 1 ∧
      iteratedDeriv s (fun x : ℝ => (s + 1 : ℝ) * x ^ s) = fun _ => ((s + 1)! : ℝ) := by
  refine ⟨fun x hx => by have := hx.1; positivity, ?_, ?_⟩
  · rw [intervalIntegral.integral_const_mul, integral_pow]; field_simp; simp
  · funext x
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, iter_deriv_pow]
    have h1 : ∏ i ∈ Finset.range s, ((s:ℝ) - i) = s ! := by
      rw [← Nat.descFactorial_self s, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      exact Finset.prod_congr rfl fun i hi => (Nat.cast_sub (Finset.mem_range.mp hi).le).symm
    simp [h1, Nat.factorial_succ]

theorem flat_square (a η : ℝ) : Square (flat a η) :=
  MemLp.of_bound (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable |a|
    (.of_forall fun x => by rw [flat]; split_ifs <;> simp)

theorem flat_error (a : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1) : loss (fun _ => a) (flat a η) = a ^ 2 * η := by
  have h1 : loss (fun _ => a) (flat a η) = ∫ x in (0:ℝ)..1, (Iio η).indicator (fun _ => a ^ 2) x := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    by_cases h : x < η <;> simp [flat, indicator, h]
  rw [h1, intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Iio]
  have h2 : Ioc (0:ℝ) 1 ∩ Iio η = Ioo 0 η := by
    ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨⟨k1, -⟩, k2⟩; exact ⟨k1, k2⟩
    · rintro ⟨k1, k2⟩; exact ⟨⟨k1, k2.le.trans hη1⟩, k2⟩
  rw [h2, setIntegral_const, Real.volume_real_Ioo, smul_eq_mul, sub_zero, max_eq_left hη, mul_comm]

/-- **Some limit on the cells is needed, for separate pieces of every order.** For the density (s+1)x^s there are
functions `d n`, not even random, that converge to its derivative of order `s` in L². Without a limit on the cells,
the loss of all near minimizers, times n^(2s/(2s+1)), tends to infinity, uniformly over the samples. -/
theorem limit_needed (hs : 1 ≤ s) : ∃ d : ℕ → Fun, (∀ n, Square (d n)) ∧
    Tendsto (fun n => loss (iteratedDeriv s fun x : ℝ => (s + 1 : ℝ) * x ^ s) (d n)) atTop (𝓝 0) ∧
    ∀ (τ : ℕ → ℝ) (A : ℝ), (∀ n : ℕ, (n:ℝ) ^ (2 * s / (2 * s + 1) : ℝ) * τ n ≤ A) → ∀ M : ℝ,
      ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, (∀ i, X i ∈ Ico (0:ℝ) 1) → ∀ V, Near s (d n) X V (τ n) →
        M ≤ (n:ℝ) ^ (2 * s / (2 * s + 1) : ℝ) * loss (fun x => (s + 1 : ℝ) * x ^ s) (fit V X) := by
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  set θ : ℝ := s / (2 * s + 1) ^ 2
  have hθ : 0 < θ := by positivity
  let η (n : ℕ) : ℝ := (n:ℝ) ^ (-θ)
  have hη : Tendsto η atTop (𝓝 0) := (tendsto_rpow_neg_atTop hθ).comp tendsto_natCast_atTop_atTop
  set a : ℝ := ((s + 1)! : ℝ)
  have ha : 0 < a := by positivity
  have h01 : ∀ n : ℕ, 0 < n → 0 < η n ∧ η n ≤ 1 := fun n hn => by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos this (by linarith)⟩
  refine ⟨fun n => flat a (η n), fun n => flat_square _ _, ?_, fun τ A hτ M => ?_⟩
  · rw [(power_density s).2.2]
    have : Tendsto (fun n => a ^ 2 * η n) atTop (𝓝 0) := by simpa using hη.const_mul (a ^ 2)
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn using (flat_error a (h01 n hn).1.le (h01 n hn).2).symm
  · set K := polyConst s * a ^ 2 * (1 / 2) ^ (2 * s + 1) / 2
    have hK : 0 < K := by have := polyConst_pos s; positivity
    have hg : Tendsto (fun n : ℕ => K * (n:ℝ) ^ (s / (2 * s + 1) : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by positivity : (0:ℝ) < s / (2 * s + 1))).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hK
    filter_upwards [eventually_gt_atTop 0, hg.eventually_ge_atTop (M + A)] with n hn h1 X hX V hV
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    set P : ℝ[X] := C (s + 1 : ℝ) * Polynomial.X ^ s
    have h2 := flat_loss hs hX (P := P) (natDegree_C_mul_X_pow_le _ _) (h01 n hn).1.le (h01 n hn).2
      (fun x hx => by simp [flat, hx.2]) hV
    have h3 : (s ! : ℝ) * P.coeff s = a := by
      rw [coeff_C_mul, coeff_X_pow_self, mul_one]; simp only [a]; rw [Nat.factorial_succ]; push_cast; ring
    have h4 : (fun x => P.eval x) = fun x : ℝ => (s + 1 : ℝ) * x ^ s := by funext x; simp [P]
    rw [h3, h4] at h2
    have h5 : (n:ℝ) ^ (2 * s / (2 * s + 1) : ℝ) *
        (polyConst s * a ^ 2 * (η n / 2) ^ (2 * s + 1) / 2) = K * (n:ℝ) ^ (s / (2 * s + 1) : ℝ) := by
      have h6 : (n:ℝ) ^ (2 * s / (2 * s + 1) : ℝ) * η n ^ (2 * s + 1) = (n:ℝ) ^ (s / (2 * s + 1) : ℝ) := by
        simp only [η]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, ← Real.rpow_add hn']
        congr 1; simp only [θ]; push_cast; field_simp; ring
      rw [← h6, div_eq_mul_one_div (η n), mul_pow]; ring
    have h7 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ (n:ℝ) ^ (2 * s / (2 * s + 1) : ℝ))
    rw [mul_sub, h5] at h7
    linarith [hτ n]

end SplineRule
