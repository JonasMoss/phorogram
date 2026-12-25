module

public import TameBins.ExampleSmooth

/-!
# The heaviest tails: `c/(x log² x)` and `c/(x log x (log log x)²)`

Both densities are in the class. The order tends to 1 at infinity, and the logarithmic limit of
`LogShape` is 2 for the first one and 1 for the second one.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins

variable {φ φ₁ φ₂ : ℝ → ℝ} {a b x L : ℝ}

theorem logTail_deriv (hx : 0 < x) (h : HasDerivAt φ (φ₁ (Real.log x)) (Real.log x)) (n : ℕ) :
    HasDerivAt (fun x => φ (Real.log x) / x ^ (n + 1))
      ((φ₁ (Real.log x) - (n + 1) * φ (Real.log x)) / x ^ (n + 2)) x := by
  refine ((h.comp x (Real.hasDerivAt_log hx.ne')).div (hasDerivAt_pow (n + 1) x)
    (pow_ne_zero _ hx.ne')).congr_deriv ?_
  simp only [Function.comp, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- A density `φ (log x) / x` on `[a, ∞)`, with `φ' ≤ 0 ≤ φ''`, is in the class if
`-u φ'(u)/φ(u)` has a limit and `φ''/φ → 0`. This limit is the logarithmic limit of `LogShape`. -/
theorem inClass_of_logTail (ha : 0 < a) (hb : b < Real.log a)
    (hf : Density ((Ici a).indicator fun x => φ (Real.log x) / x))
    (h1 : ∀ u > b, HasDerivAt φ (φ₁ u) u) (h2 : ∀ u > b, HasDerivAt φ₁ (φ₂ u) u)
    (h0 : ∀ u > b, 0 < φ u) (s1 : ∀ u > b, φ₁ u ≤ 0) (s2 : ∀ u > b, 0 ≤ φ₂ u)
    (an : ∀ u > b, AnalyticAt ℝ φ u)
    (l1 : Tendsto (fun u => -φ₁ u * u / φ u) atTop (𝓝 L))
    (l2 : Tendsto (fun u => φ₂ u / φ u) atTop (𝓝 0)) :
    Shape ((Ici a).indicator fun x => φ (Real.log x) / x) ∧
    LogShape ((Ici a).indicator fun x => φ (Real.log x) / x) ∧
    GapEnds ((Ici a).indicator fun x => φ (Real.log x) / x) ∧
    IsDomain ((Ici a).indicator fun x => φ (Real.log x) / x) (Ici a) ∧
    Tendsto (fun x => (order ((Ici a).indicator fun x => φ (Real.log x) / x) (fun x => |x|) x - 1) *
      |Real.log (|x|)|) atTop (𝓝 L) := by
  set f := (Ici a).indicator fun x => φ (Real.log x) / x with hfdef
  have far := eventually_gt_atTop b
  have big : ∀ y, a ≤ y → 0 < y ∧ b < Real.log y := fun y hy =>
    ⟨ha.trans_le hy, hb.trans_le (Real.log_le_log ha hy)⟩
  have eqOn : EqOn f (fun x => φ (Real.log x) / x) (Ioi a) :=
    fun y hy => indicator_of_mem (Ioi_subset_Ici_self hy) _
  have out : ∀ y, y < a → f y = 0 := fun y hy => indicator_of_notMem (not_le.2 hy) _
  have smooth : ∀ y, a ≤ y → ContDiffAt ℝ 2 (fun x => φ (Real.log x) / x) y := fun y hy => by
    obtain ⟨p, q⟩ := big y hy
    exact (((an _ q).contDiffAt.comp y (Real.contDiffAt_log.2 p.ne'))).div contDiffAt_id p.ne'
  have d1 : ∀ y ∈ Ioi a, HasDerivAt (fun x => φ (Real.log x) / x)
      ((φ₁ (Real.log y) - φ (Real.log y)) / y ^ 2) y := fun y hy => by
    obtain ⟨p, q⟩ := big y (le_of_lt hy)
    simpa using logTail_deriv p (h1 _ q) 0
  have d2 : ∀ y ∈ Ioi a, HasDerivAt (fun y => (φ₁ (Real.log y) - φ (Real.log y)) / y ^ 2)
      ((φ₂ (Real.log y) - φ₁ (Real.log y) - 2 * (φ₁ (Real.log y) - φ (Real.log y))) / y ^ 3) y := by
    intro y hy
    obtain ⟨p, q⟩ := big y (le_of_lt hy)
    have := logTail_deriv (φ := fun u => φ₁ u - φ u) (φ₁ := fun u => φ₂ u - φ₁ u) p
      ((h2 _ q).sub (h1 _ q)) 1
    refine this.congr_deriv ?_
    norm_num
  suffices key : Shape f ∧ LogShape f ∧ GapEnds f from
    ⟨key.1, key.2.1, key.2.2, isDomain_indicator isClosed_Ici ordConnected_Ici le_rfl,
      (log_tail_limits ((eventually_gt_atTop a).mono fun x hx => eqOn hx) (far.mono h1)
        (far.mono h0) (far.mono s1) l1).2⟩
  refine inClass hf {a} (fun x hx => ?_)
    (.log_tail ((eventually_gt_atTop a).mono fun x hx => eqOn hx) (far.mono h1) (far.mono h2)
      (far.mono h0) (far.mono s1) (far.mono s2) (far.mono an) l1 l2)
    (.of_zero (Or.inr rfl) ((eventually_lt_atBot a).mono out)) (by
      simp only [Finset.mem_singleton, forall_eq]
      obtain ⟨p, q⟩ := big a le_rfl
      exact ⟨.of_eq (Or.inl rfl) (eventually_nhdsWithin_of_forall eqOn)
        ((smooth a le_rfl).of_le (by norm_num)) (div_pos (h0 _ q) p),
        .of_const (Or.inr rfl) (eventually_nhdsWithin_of_forall out)⟩)
  · rcases lt_or_gt_of_ne (Finset.mem_singleton.not.1 hx) with h | h
    · exact Or.inl ⟨0, (eventually_lt_nhds h).mono out⟩
    · obtain ⟨p, q⟩ := big x (le_of_lt h)
      have := h0 _ q; have := s1 _ q; have := s2 _ q
      exact Or.inr (.of_eqOn isOpen_Ioi h eqOn d1 d2 (smooth x (le_of_lt h)) (by positivity)
        (div_ne_zero (by linarith) (by positivity)) (div_ne_zero (by linarith) (by positivity)))

/-! ## The tail `1/(x log² x)` -/

/-- The density `1/(x log² x)` on `[e, ∞)`. -/
def logSq : ℝ → ℝ := (Ici (Real.exp 1)).indicator fun x => 1 / (x * Real.log x ^ 2)

theorem one_le_log (hx : x ∈ Ici (Real.exp 1)) : 1 ≤ Real.log x := by
  rwa [Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hx)]

theorem logSq_density : Density logSq := by
  refine density_of_primitive (G := fun x => -(Real.log x)⁻¹) (m := 0) (by fun_prop)
    (fun x hx => ?_) (fun x hx => ?_) ?_ (by simp)
  · have h0 : 0 < x := (Real.exp_pos 1).trans_le hx
    have h1 : 0 < Real.log x := one_pos.trans_le (one_le_log hx)
    refine ((Real.hasDerivAt_log h0.ne').inv h1.ne').neg.congr_deriv ?_
    field_simp
  · have h0 : 0 < x := (Real.exp_pos 1).trans_le hx
    positivity
  · simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).neg

theorem logSq_eq : logSq = (Ici (Real.exp 1)).indicator fun x => (Real.log x ^ 2)⁻¹ / x := by
  unfold logSq
  congr 1
  ext x
  rw [one_div, mul_inv, div_eq_mul_inv, mul_comm]

theorem logSq_hasDerivAt {u : ℝ} (hu : 0 < u) (n : ℕ) (c : ℝ) :
    HasDerivAt (fun u : ℝ => c * (u ^ (n + 1))⁻¹) (-(c * (n + 1)) * (u ^ (n + 2))⁻¹) u := by
  refine (((hasDerivAt_pow (n + 1) u).inv (pow_ne_zero _ hu.ne')).const_mul c).congr_deriv ?_
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- **The density `1/(x log² x)` on `[e, ∞)` is in the class**, with the logarithmic limit 2. -/
theorem logSq_inClass : Shape logSq ∧ LogShape logSq ∧ GapEnds logSq ∧
    IsDomain logSq (Ici (Real.exp 1)) ∧
    Tendsto (fun x => (order logSq (fun x => |x|) x - 1) * |Real.log (|x|)|) atTop (𝓝 2) := by
  have hf := logSq_density
  rw [logSq_eq] at hf ⊢
  refine inClass_of_logTail (φ := fun u => (u ^ 2)⁻¹) (φ₁ := fun u => -2 * (u ^ 3)⁻¹)
    (φ₂ := fun u => 6 * (u ^ 4)⁻¹) (b := 0) (L := 2) (Real.exp_pos 1) (by simp) hf ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · intro u hu
    have := logSq_hasDerivAt hu 1 1
    norm_num at this
    simpa using this
  · intro u hu
    have := logSq_hasDerivAt hu 2 (-2)
    norm_num at this
    simpa using this
  · intro u hu; have : 0 < u := hu; positivity
  · intro u hu
    have : 0 < u := hu
    have : 0 < (u ^ 3)⁻¹ := by positivity
    linarith
  · intro u hu; have : 0 < u := hu; positivity
  · intro u hu
    exact (analyticAt_id.pow 2).inv (pow_ne_zero 2 (ne_of_gt hu))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    field_simp
  · have : Tendsto (fun u : ℝ => 6 * (u ^ 2)⁻¹) atTop (𝓝 (6 * 0)) :=
      ((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop).const_mul 6
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    field_simp

/-! ## Example 7: the tail `1/(x log x (log log x)²)` -/

/-- The density `1/(x log x (log log x)²)` on `[e^e, ∞)`. -/
def logLog : ℝ → ℝ := (Ici (Real.exp (Real.exp 1))).indicator
  fun x => 1 / (x * Real.log x * Real.log (Real.log x) ^ 2)

theorem logLog_facts (hx : x ∈ Ici (Real.exp (Real.exp 1))) :
    0 < x ∧ Real.exp 1 ≤ Real.log x ∧ 1 ≤ Real.log (Real.log x) := by
  have h0 : 0 < x := (Real.exp_pos _).trans_le hx
  have h1 : Real.exp 1 ≤ Real.log x := by rwa [Real.le_log_iff_exp_le h0]
  exact ⟨h0, h1, one_le_log h1⟩

theorem logLog_density : Density logLog := by
  refine density_of_primitive (G := fun x => -(Real.log (Real.log x))⁻¹) (m := 0) (by fun_prop)
    (fun x hx => ?_) (fun x hx => ?_) ?_ (by simp)
  · obtain ⟨h0, h1, h2⟩ := logLog_facts hx
    have h1' : 0 < Real.log x := (Real.exp_pos 1).trans_le h1
    have h2' : 0 < Real.log (Real.log x) := one_pos.trans_le h2
    refine ((((Real.hasDerivAt_log h1'.ne').comp x (Real.hasDerivAt_log h0.ne')).inv
      h2'.ne').neg).congr_deriv ?_
    simp only [Function.comp]
    field_simp
  · obtain ⟨h0, h1, h2⟩ := logLog_facts hx
    have h1' : 0 < Real.log x := (Real.exp_pos 1).trans_le h1
    positivity
  · simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)).neg

theorem logLog_eq : logLog = (Ici (Real.exp (Real.exp 1))).indicator
    fun x => (Real.log x * Real.log (Real.log x) ^ 2)⁻¹ / x := by
  unfold logLog
  congr 1
  ext x
  rw [one_div, mul_assoc, mul_inv, div_eq_mul_inv, mul_comm]

/-- **Example 7.** The density `1/(x log x (log log x)²)` on `[e^e, ∞)` is in the class, with
the logarithmic limit 1. -/
theorem logLog_inClass : Shape logLog ∧ LogShape logLog ∧ GapEnds logLog ∧
    IsDomain logLog (Ici (Real.exp (Real.exp 1))) ∧
    Tendsto (fun x => (order logLog (fun x => |x|) x - 1) * |Real.log (|x|)|) atTop (𝓝 1) := by
  have hf := logLog_density
  rw [logLog_eq] at hf ⊢
  have pos : ∀ u : ℝ, u > 1 → 0 < u ∧ 0 < Real.log u := fun u hu =>
    ⟨one_pos.trans hu, Real.log_pos hu⟩
  have hl : Tendsto (fun u => (Real.log u)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  refine inClass_of_logTail (φ := fun u => (u * Real.log u ^ 2)⁻¹)
    (φ₁ := fun u => -((Real.log u + 2) / (u ^ 2 * Real.log u ^ 3)))
    (φ₂ := fun u => (2 * Real.log u ^ 2 + 6 * Real.log u + 6) / (u ^ 3 * Real.log u ^ 4))
    (b := 1) (L := 1) (Real.exp_pos _) (by simp) hf ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨p, q⟩ := pos u hu
    refine (((hasDerivAt_id u).mul ((Real.hasDerivAt_log p.ne').pow 2)).inv ?_).congr_deriv ?_
    · simp only [Pi.mul_apply, Pi.pow_apply, id]; positivity
    · simp only [Pi.mul_apply, Pi.pow_apply, id]
      norm_num
      field_simp
      ring
  · intro u hu
    obtain ⟨p, q⟩ := pos u hu
    refine ((((Real.hasDerivAt_log p.ne').add_const 2).div ((hasDerivAt_pow 2 u).mul
      ((Real.hasDerivAt_log p.ne').pow 3)) ?_).neg).congr_deriv ?_
    · simp only [Pi.mul_apply, Pi.pow_apply]; positivity
    · simp only [Pi.mul_apply, Pi.pow_apply]
      norm_num
      field_simp
      ring
  · intro u hu; obtain ⟨p, q⟩ := pos u hu; positivity
  · intro u hu; obtain ⟨p, q⟩ := pos u hu
    exact neg_nonpos.2 (by positivity)
  · intro u hu; obtain ⟨p, q⟩ := pos u hu; positivity
  · intro u hu
    obtain ⟨p, q⟩ := pos u hu
    exact (analyticAt_id.mul ((analyticAt_log p).pow 2)).inv (by
      simp only [Pi.mul_apply, Pi.pow_apply, id]; positivity)
  · have : Tendsto (fun u => 1 + 2 * (Real.log u)⁻¹) atTop (𝓝 (1 + 2 * 0)) :=
      (hl.const_mul 2).const_add 1
    rw [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with u hu
    obtain ⟨p, q⟩ := pos u hu
    field_simp
  · have h3 : Tendsto (fun u : ℝ => (u ^ 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
    have : Tendsto (fun u => (u ^ 2)⁻¹ * (2 + 6 * (Real.log u)⁻¹ + 6 * (Real.log u)⁻¹ ^ 2)) atTop
        (𝓝 (0 * (2 + 6 * 0 + 6 * 0 ^ 2))) :=
      h3.mul (((hl.const_mul 6).const_add 2).add ((hl.pow 2).const_mul 6))
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with u hu
    obtain ⟨p, q⟩ := pos u hu
    field_simp

end TameBins
