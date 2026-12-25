module

public import TameBins.ProfileRhoExample
public import TameBins.LinksExist
import Mathlib.Tactic

/-!
# An example for each index below 3/2

The density `(s - 1) / (x log^s x)` on `[e, ∞)` is in the class (`ex_shape`, `ex_logShape`) and has
the index `s` (`ex_index`). So the contents law for index below 3/2 speaks about it (`ex_law`), and
the laws in that theorem are determined by the theorem (`low_law_unique`).
-/

open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile
open Real (exp log)

variable {s x : ℝ} {f : ℝ → ℝ} {D : Set ℝ}

/-! ## The class -/

theorem ex_eq (s : ℝ) :
    Rho.ex s = (Ici (exp 1)).indicator fun x => (s - 1) * log x ^ (-s) / x := by
  refine indicator_congr fun x hx => ?_
  obtain ⟨h0, -, h2⟩ := Rho.facts hx
  rw [Real.rpow_neg h2.le]
  field_simp

theorem power_deriv {u : ℝ} (hu : 0 < u) (c r : ℝ) :
    HasDerivAt (fun u : ℝ => c * u ^ (-r)) (-(c * r) * u ^ (-(r + 1))) u := by
  refine ((Real.hasDerivAt_rpow_const (p := -r) (.inl hu.ne')).const_mul c).congr_deriv ?_
  rw [show -r - 1 = -(r + 1) by ring]
  ring

/-- **The density `(s - 1) / (x log^s x)` on `[e, ∞)` is in the class**, with the logarithmic
limit `s`. -/
theorem ex_inClass (hs : 1 < s) : Shape (Rho.ex s) ∧ LogShape (Rho.ex s) ∧ GapEnds (Rho.ex s) ∧
    IsDomain (Rho.ex s) (Ici (exp 1)) ∧
    Tendsto (fun x => (order (Rho.ex s) (fun x => |x|) x - 1) * |log (|x|)|) atTop (𝓝 s) := by
  have hf := Rho.density_ex hs
  rw [ex_eq] at hf ⊢
  have h1 : 0 < s - 1 := sub_pos.2 hs
  have h2 : 0 < s := one_pos.trans hs
  refine inClass_of_logTail (φ := fun u => (s - 1) * u ^ (-s))
    (φ₁ := fun u => -((s - 1) * s) * u ^ (-(s + 1)))
    (φ₂ := fun u => -(-((s - 1) * s) * (s + 1)) * u ^ (-(s + 1 + 1)))
    (b := 0) (L := s) (Real.exp_pos 1) (by simp) hf (fun u hu => power_deriv hu _ _)
    (fun u hu => power_deriv hu _ _) ?_ ?_ ?_ ?_ ?_ ?_
  · intro u hu; have : 0 < u := hu; positivity
  · intro u hu
    have : 0 < u := hu
    rw [neg_mul]; exact neg_nonpos.2 (by positivity)
  · intro u hu
    have : 0 < u := hu
    simp only [neg_mul, neg_neg]; positivity
  · intro u hu
    have h3 : AnalyticAt ℝ (fun u => exp (log u * -s)) u :=
      ((analyticAt_log hu).mul analyticAt_const).rexp
    refine analyticAt_const.mul (h3.congr ?_)
    filter_upwards [eventually_gt_nhds hu] with v hv
    rw [Real.rpow_def_of_pos hv]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    have := Real.rpow_pos_of_pos hu (-s)
    rw [show -(s + 1) = -s - 1 by ring, Real.rpow_sub_one hu.ne']
    field_simp
  · have h3 : Tendsto (fun u : ℝ => s * (s + 1) * (u ^ 2)⁻¹) atTop (𝓝 (s * (s + 1) * 0)) :=
      ((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop).const_mul _
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    have := Real.rpow_pos_of_pos hu (-s)
    rw [show -(s + 1 + 1) = -s - 1 - 1 by ring, Real.rpow_sub_one hu.ne',
      Real.rpow_sub_one hu.ne']
    field_simp

theorem ex_shape (hs : 1 < s) : Shape (Rho.ex s) := (ex_inClass hs).1

theorem ex_logShape (hs : 1 < s) : LogShape (Rho.ex s) := (ex_inClass hs).2.1

/-! ## The index -/

theorem ex_le (hs : 1 < s) (x : ℝ) : Rho.ex s x ≤ s - 1 := by
  have h := sub_pos.2 hs
  by_cases hx : exp 1 ≤ x
  · obtain ⟨-, h1, -⟩ := Rho.facts hx
    rw [Rho.ex_of_mem hx]
    exact div_le_self h.le (one_le_mul_of_one_le_of_one_le
      ((Real.one_le_exp zero_le_one).trans hx) (Real.one_le_rpow h1 (by linarith)))
  · rw [Rho.ex, indicator_of_notMem hx]; exact h.le

/-- **The index of `(s - 1) / (x log^s x)` is `s`.** -/
theorem ex_index (hs : 1 < s) : index (Rho.ex s) = ENNReal.ofReal s := by
  have h := sub_pos.2 hs
  have e : ENNReal.ofReal s = 1 + ((s - 1).toNNReal : ℝ≥0) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal, ← ENNReal.ofReal_add one_pos.le h.le,
      add_sub_cancel]
  rw [e]
  refine index_eq _ (fun q hq => ?_) fun q hq =>
    moment_eq_top (Rho.density_ex hs) (ex_le hs) ?_
  · have hq' : (q : ℝ) - s + 1 < 0 := by
      have := NNReal.coe_lt_coe.2 hq
      rw [Real.coe_toNNReal _ h.le] at this
      linarith
    rw [ell_of_bounded (ex_le hs)]
    have h1 : IntegrableOn (fun x => (s - 1) * (log x ^ ((q : ℝ) - s) / x)) (Ioi (exp 1)) := by
      refine Integrable.const_mul ?_ _
      refine integrableOn_Ioi_deriv_of_nonneg' (l := 0)
        (g := fun x => ((q : ℝ) - s + 1)⁻¹ * log x ^ ((q : ℝ) - s + 1)) (fun x hx => ?_)
        (fun x hx => ?_) ?_
      · obtain ⟨h0, -, h1⟩ := Rho.facts hx
        refine (((Real.hasDerivAt_log h0.ne').rpow_const (.inl h1.ne')).const_mul _).congr_deriv ?_
        rw [add_sub_cancel_right]
        field_simp [hq'.ne]
      · obtain ⟨h0, -, h1⟩ := Rho.facts (le_of_lt hx)
        positivity
      · have := (tendsto_rpow_neg_atTop (neg_pos.2 hq')).comp Real.tendsto_log_atTop
        simpa [Function.comp_def] using this.const_mul ((q : ℝ) - s + 1)⁻¹
    have h3 : (fun x => Real.posLog x ^ (q : ℝ) * Rho.ex s x) =
        (Ici (exp 1)).indicator fun x => (s - 1) * (log x ^ ((q : ℝ) - s) / x) := by
      ext x
      by_cases hx : x ∈ Ici (exp 1)
      · obtain ⟨h0, -, h1⟩ := Rho.facts hx
        rw [indicator_of_mem hx, Rho.ex_of_mem hx, Real.posLog_eq_log
          (((Real.one_le_exp zero_le_one).trans hx).trans (le_abs_self x)), Real.rpow_sub h1]
        field_simp
      · rw [indicator_of_notMem hx, Rho.ex, indicator_of_notMem hx, mul_zero]
    have h4 : Integrable fun x => Real.posLog x ^ (q : ℝ) * Rho.ex s x := by
      rw [h3, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
      exact h1
    exact h4.lintegral_lt_top.ne
  · have hq' : s - 1 ≤ q := by
      have := NNReal.coe_lt_coe.2 hq
      rw [Real.coe_toNNReal _ h.le] at this
      exact this.le
    refine IsBigO.of_bound (s - 1)⁻¹ ?_
    filter_upwards [eventually_ge_atTop (exp 1)] with x hx
    obtain ⟨h0, h1, h2⟩ := Rho.facts hx
    rw [Rho.ex_of_mem hx, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc (x * log x)⁻¹ = (s - 1)⁻¹ * (log x ^ (s - 1) * ((s - 1) / (x * log x ^ s))) := by
          rw [Real.rpow_sub_one h2.ne']
          have := Real.rpow_pos_of_pos h2 s
          field_simp
      _ ≤ _ := by gcongr

theorem ex_index_lt (hs : s < 3 / 2) : ENNReal.ofReal s < 3 / 2 := by
  have h : (3 / 2 : ℝ≥0∞) = ENNReal.ofReal (3 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; norm_num
  rw [h]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hs

/-! ## The contents of the best histograms -/

/-- **The contents law for the examples.** For each `s` in `(1, 3/2)` the shares of the bins with
`k` observations converge to `π s`, for a sample from the density `(s - 1) / (x log^s x)`. -/
theorem ex_law (h : LowContentsLaw) : ∃ π : ℝ → ℕ → ℝ,
    (∀ p ∈ Ico (1 : ℝ) (3 / 2), (∀ k, 0 ≤ π p (k + 1)) ∧ HasSum (fun k => π p (k + 1)) 1) ∧
    (∀ k, 1 ≤ k → π 1 k = sparse k) ∧
    (∀ k, 1 ≤ k → ContinuousOn (fun p => π p k) (Ico 1 (3 / 2))) ∧
    ∀ s ∈ Ioo (1 : ℝ) (3 / 2), ∀ ε : ℝ, 0 < ε → Likely (Rho.ex s) univ fun _ c =>
      ∑' k, |share c (k + 1) - π s (k + 1)| ≤ ε := by
  obtain ⟨π, h1, h2, h3, h4⟩ := h
  refine ⟨π, h1, h2, h3, fun s hs ε hε => ?_⟩
  have h5 := h4 (Rho.ex s) univ (ex_shape hs.1) (ex_logShape hs.1) (isDomain_univ _)
    (by rw [ex_index hs.1]; exact ex_index_lt hs.2) ε hε
  rwa [ex_index hs.1, ENNReal.toReal_ofReal (by linarith [hs.1])] at h5

theorem summable_share (c : List ℕ) : Summable fun k => share c (k + 1) := by
  refine summable_of_hasFiniteSupport ((c.toFinset.finite_toSet.preimage
    (add_left_injective 1).injOn).subset fun k hk => ?_)
  by_contra h
  exact hk (by simp [share, List.count_eq_zero.2 fun h' => h (by simpa using h')])

/-- Two events with probability less than one half leave some outcome out. -/
theorem exists_notMem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A B : Set Ω} (hA : P.real A < 1 / 2) (hB : P.real B < 1 / 2) : ∃ X, X ∉ A ∪ B := by
  by_contra! h
  have h1 := measureReal_union_le (μ := P) A B
  rw [eq_univ_of_forall h, probReal_univ] at h1
  linarith

/-- The limits of the shares are unique. -/
theorem limit_unique (hf : Density f) {q q' : ℕ → ℝ}
    (hq : Summable fun k => q (k + 1)) (hq' : Summable fun k => q' (k + 1))
    (h : ∀ ε : ℝ, 0 < ε → Likely f D fun _ c => ∑' k, |share c (k + 1) - q (k + 1)| ≤ ε)
    (h' : ∀ ε : ℝ, 0 < ε → Likely f D fun _ c => ∑' k, |share c (k + 1) - q' (k + 1)| ≤ ε)
    (k : ℕ) : q (k + 1) = q' (k + 1) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hP := hf.prob
  -- a sample that is good for both limits
  obtain ⟨n, h1, h2⟩ := (((h (ε / 2) (half_pos hε)).eventually_lt_const
    (show (0 : ℝ) < 1 / 2 by norm_num)).and ((h' (ε / 2) (half_pos hε)).eventually_lt_const
      (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have : IsProbabilityMeasure (samples f n) := by unfold samples; infer_instance
  obtain ⟨X, h3⟩ := exists_notMem h1 h2
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h3
  obtain ⟨⟨⟨c, hc⟩, h4⟩, -, h5⟩ := h3
  have h6 := (((summable_share c).sub hq).abs.le_tsum k fun _ _ => abs_nonneg _).trans (h4 c hc)
  have h7 := (((summable_share c).sub hq').abs.le_tsum k fun _ _ => abs_nonneg _).trans (h5 c hc)
  rw [Real.dist_eq]
  calc |q (k + 1) - q' (k + 1)| ≤ |q (k + 1) - share c (k + 1)| + |share c (k + 1) - q' (k + 1)| :=
        abs_sub_le _ _ _
    _ ≤ ε := by rw [abs_sub_comm (q _)]; linarith

/-- The first and the last clause of `LowContentsLaw`: probability laws, and the limits of the
shares. Without the first clause the sum in the last one may diverge, and then it says nothing. -/
def IsLowLaw (π : ℝ → ℕ → ℝ) : Prop :=
  (∀ p ∈ Ico (1 : ℝ) (3 / 2), (∀ k, 0 ≤ π p (k + 1)) ∧ HasSum (fun k => π p (k + 1)) 1) ∧
  ∀ f D, Shape f → LogShape f → IsDomain f D → index f < 3 / 2 →
    ∀ ε : ℝ, 0 < ε → Likely f D fun _ c =>
      ∑' k, |share c (k + 1) - π (index f).toReal (k + 1)| ≤ ε

/-- **The laws are determined by the theorem**, because each index has an example. -/
theorem low_law_unique {π π' : ℝ → ℕ → ℝ} (h : IsLowLaw π) (h' : IsLowLaw π') :
    ∀ p ∈ Ico (1 : ℝ) (3 / 2), ∀ k, 1 ≤ k → π p k = π' p k := by
  intro p hp k hk
  obtain ⟨f, h1, h2, h3⟩ : ∃ f, Shape f ∧ LogShape f ∧ index f = ENNReal.ofReal p := by
    rcases hp.1.eq_or_lt with rfl | h1
    · exact ⟨logLog, logLog_inClass.1, logLog_inClass.2.1, by rw [logLog_index, ENNReal.ofReal_one]⟩
    · exact ⟨_, ex_shape h1, ex_logShape h1, ex_index h1⟩
  have h4 : index f < 3 / 2 := h3 ▸ ex_index_lt hp.2
  have h5 : (index f).toReal = p := by rw [h3, ENNReal.toReal_ofReal (by linarith [hp.1])]
  have h6 := h.2 f univ h1 h2 (isDomain_univ f) h4
  have h7 := h'.2 f univ h1 h2 (isDomain_univ f) h4
  rw [h5] at h6 h7
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact limit_unique h1.density (h.1 p hp).2.summable (h'.1 p hp).2.summable
    h6 h7 j

/-- `LowContentsLaw` gives exactly one family of laws on `[1, 3/2)`. -/
theorem low_law_exists_unique (h : LowContentsLaw) : ∃ π, IsLowLaw π ∧
    ∀ π', IsLowLaw π' → ∀ p ∈ Ico (1 : ℝ) (3 / 2), ∀ k, 1 ≤ k → π' p k = π p k := by
  obtain ⟨π, h1, -, -, h4⟩ := h
  exact ⟨π, ⟨h1, h4⟩, fun π' h' => low_law_unique h' ⟨h1, h4⟩⟩

end TameBins.Profile
