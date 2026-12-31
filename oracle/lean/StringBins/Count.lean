import StringBins.EdgeCount
import StringBins.FewBins
import TautString.AnyTube
import Mathlib.Tactic

/-! # The number of bins of the taut string

`string_count`: for every c < 2G ∫(f'²/f)^(1/3) the taut string has at least c n^(1/3) bins with
probability tending to one. `string_beaten`: the best histogram with no more bins than the taut string
has less than 0.82 times the loss of the histogram on the bins of the string, with probability
tending to one. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.StringBins
open TautString GeneralPilot SharpRisk EdgePlaces Budget AlmostSure

variable {f : ℝ → ℝ} {c : ℝ} {lo hi : ℕ → ℝ} {r : (n : ℕ) → (Fin n → ℝ) → ℝ}
  {B : (n : ℕ) → (Fin n → ℝ) → Bins} {v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ}

/-- One measurable rule gives the slopes of all these strings. -/
theorem exists_slope (hf : H1Density f) (hl : Radius lo) (hm : ∀ n, Measurable (r n))
    (hin : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, r n X ∈ Icc (lo n) (hi n))
    (hs : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, IsString X (r n X) (B n X) (v n X)) :
    ∃ S : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ, (∀ n, Measurable (fun p : (Fin n → ℝ) × ℝ => S n p.1 p.2)) ∧
      SlopeOf f lo hi S ∧ ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n,
        FreePartition (B n X) ∧ stepFn (B n X) (v n X) = S n X := by
  obtain ⟨S, H, m1, m2, h⟩ := exists_rule_of (r := fun n X => max (lo n) (r n X))
    (fun n => measurable_const.max (hm n))
    (hl.enough.mono fun n h X => h.trans (by gcongr; exact le_max_left _ _))
  have h1 : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, r n X ∈ Icc (lo n) (hi n) ∧
      IsString X (r n X) (B n X) (v n X) ∧ stepFn (B n X) (v n X) = S n X := by
    filter_upwards [hs, h, hin] with n h2 h3 h4
    filter_upwards [h2, good_ae hf n, h4] with X h5 h6 h7
    have h8 := (h3 X h6).2 (B n X) (v n X)
    rw [max_eq_right h7.1] at h8
    exact ⟨h7, h5, (h8 h5).1⟩
  exact ⟨S, m1, h1.mono fun n h2 => ⟨m1 n, h2.mono fun X ⟨a, b, c⟩ =>
    ⟨r n X, a, _, _, b, fun x => congrFun c x⟩⟩, h1.mono fun n h2 => h2.mono fun X h => ⟨h.2.1.part, h.2.2⟩⟩

/-- An event whose complement is rare. -/
theorem prob_one {P : (n : ℕ) → Measure (Fin n → ℝ)} [∀ n, IsProbabilityMeasure (P n)]
    {A : (n : ℕ) → Set (Fin n → ℝ)} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (P n).real (A n)ᶜ ≤ ε) :
    Tendsto (fun n => (P n).real (A n)) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => .of_forall fun n => measureReal_le_one.trans_lt ha⟩
  filter_upwards [h ((1-a)/2) (by linarith)] with n h1
  have h2 := measureReal_union_le (μ := P n) (A n) (A n)ᶜ
  rw [union_compl_self, probReal_univ] at h2
  linarith

/-- The complement is rare. -/
theorem compl_small {P : (n : ℕ) → Measure (Fin n → ℝ)} [∀ n, IsProbabilityMeasure (P n)]
    {A : (n : ℕ) → Set (Fin n → ℝ)} {F : (n : ℕ) → (Fin n → ℝ) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hF : ∀ᶠ n in atTop, Integrable (F n) (P n)) (hF0 : ∀ n X, 0 ≤ F n X)
    (h : Tendsto (fun n => ∫ X, F n X ∂P n) atTop (𝓝 0))
    (hA : ∀ᶠ n in atTop, ∀ᵐ X ∂P n, X ∉ A n → δ ≤ F n X) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (P n).real (A n)ᶜ ≤ ε := by
  intro ε hε
  filter_upwards [hF, hA, h.eventually_le_const (show 0 < δ*ε by positivity)] with n h1 h2 h3
  have h4 : (P n).real (A n)ᶜ ≤ (P n).real {X | δ ≤ F n X} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h2)
  exact h4.trans (le_of_mul_le_mul_left
    ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hF0 n)) h1 δ).trans h3) hδ)

/-- Few bins are rare. -/
theorem count_small (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo) (hr : Radius hi)
    (hm : ∀ n, Measurable (r n)) (hin : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, r n X ∈ Icc (lo n) (hi n))
    (hs : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, IsString X (r n X) (B n X) (v n X))
    (hc : c < 2*tautG*∫ x in (0:ℝ)..1, theta f x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (sampleLaw f n).real {X | c*(n:ℝ)^(1/3:ℝ) ≤ (B n X).card}ᶜ ≤ ε := by
  have := hf.prob
  obtain ⟨S, m1, hS, hB⟩ := exists_slope hf hl hm hin hs
  obtain ⟨c', h1, h2⟩ := exists_between hc
  obtain ⟨ρ₀, hρ, hmean⟩ := mean_edges hf hp hl hr hS m1 h2
  have hspread := edges_spread hf hp hl hr hS hρ
  let V (n : ℕ) (X : Fin n → ℝ) : ℝ := total (slopeVol f) (fun _ => 1) (edges S ρ₀ n) X
  have hV (n) : Integrable (V n) (sampleLaw f n) :=
    (total_int (edges_meas (m1 n) ρ₀) (integrable_const 1)).integral_prod_left
  refine compl_small (F := fun n X => |V n X - ∫ Y, V n Y ∂sampleLaw f n|)
    (δ := (c'-c)*ρ₀) (mul_pos (sub_pos.2 h1) hρ)
    (.of_forall fun n => ((hV n).sub (integrable_const _)).abs) (fun _ _ => abs_nonneg _) hspread ?_
  filter_upwards [hB, hmean, eventually_gt_atTop 0,
    (unit_tendsto 1).eventually_le_const (show 0 < (c'-c)/2 by linarith)] with n h3 h4 hn h5
  filter_upwards [h3] with X ⟨h6, h7⟩ h8
  have hT := cube_pos hn
  have h9 : ((B n X).card:ℝ) < c*cube n := not_le.1 h8
  have hρ' : 0 < ρ₀/cube n := div_pos hρ hT
  have h10 : V n X ≤ 2*(ρ₀/cube n)*((B n X).card+1) := by
    let s := {x | S n X (x-ρ₀/cube n) ≠ S n X (x+ρ₀/cube n)}
    have hs : MeasurableSet s := measurable_prodMk_left (edges_meas (m1 n) ρ₀)
    have e : V n X = (slopeVol f).real s := by
      have : V n X = ∫ x, s.indicator (fun _ => (1:ℝ)) x ∂slopeVol f :=
        integral_congr_ae (ae_of_all _ fun x => one_mul _)
      rw [this, integral_indicator_const _ hs, smul_eq_mul, mul_one]
    rw [e]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((slopeVol_le _).trans ?_)
    have := length_le (v := v n X) h6 hρ'.le
    rwa [h7] at this
  have h11 : 2*(ρ₀/cube n)*((B n X).card+1) ≤ 2*ρ₀*(c + 1/cube n) := by
    have : 2*(ρ₀/cube n)*(c*cube n+1) = 2*ρ₀*(c + 1/cube n) := by field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h12 := mul_le_mul_of_nonneg_left h5 hρ.le
  refine le_trans ?_ (neg_le_abs _)
  change c'*(2*ρ₀) ≤ ∫ Y, V n Y ∂sampleLaw f n at h4
  linarith

/-- **The number of bins of the taut string.** Let f be a density in H¹[0,1] with finitely many
monotone pieces. Let r(X) be a radius between two sequences of radii that satisfy `Radius`, and let
B(X) be the bins of the taut string of radius r(X). For every c < 2G ∫(f'²/f)^(1/3) the probability
that B(X) has at least c n^(1/3) bins tends to one. -/
theorem string_count (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo) (hr : Radius hi)
    (hm : ∀ n, Measurable (r n)) (hin : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, r n X ∈ Icc (lo n) (hi n))
    (hs : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, IsString X (r n X) (B n X) (v n X))
    (hc : c < 2*tautG*∫ x in (0:ℝ)..1, theta f x) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | c*(n:ℝ)^(1/3:ℝ) ≤ (B n X).card}) atTop (𝓝 1) := by
  have := hf.prob
  exact prob_one (count_small hf hp hl hr hm hin hs hc)

/-- A larger budget is better, if one bin is allowed. -/
theorem budget_anti {n K J : ℕ} (X : Fin n → ℝ) (hK : 0 < K) (h : K ≤ J) :
    budgetLoss f X J ≤ budgetLoss f X K := by
  have := budget_nonempty hK
  exact le_ciInf fun C => budgetLoss_le f X C.2.1 (C.2.2.trans h)

/-- **The best histogram with no more bins than the taut string.** In `string_count` let f be not
uniform. With probability tending to one the best histogram with at most as many bins as the taut
string has less than 0.8195 G ∫(f|f'|)^(2/3) n^(-2/3) loss, and less than 0.82 times the loss of the
histogram on the bins of the string. -/
theorem string_beaten (hf : H1Density f) (hp : PiecewiseMonotone f)
    (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hl : Radius lo) (hr : Radius hi)
    (hm : ∀ n, Measurable (r n)) (hin : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, r n X ∈ Icc (lo n) (hi n))
    (hs : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, IsString X (r n X) (B n X) (v n X)) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X |
      (n:ℝ)^(2/3:ℝ) * budgetLoss f X (B n X).card < 0.8195*(tautG * TautString.roughness f) ∧
      budgetLoss f X (B n X).card < 0.82*TautString.lossOf f (tautHist X (B n X) (v n X))}) atTop (𝓝 1) := by
  have hprob := hf.prob
  have hΘ := theta_int_pos hf hp hne
  have hR := roughness_pos hf hne
  have hG := TautRange.tautG_digits.1
  set l := 1.327 * ∫ x in (0:ℝ)..1, theta f x
  have hl0 : 0 < l := by positivity
  obtain ⟨C, hC⟩ := best_partition hf hp hne (l := l) le_rfl
  have hC0 : Tendsto (fun n : ℕ => C/(n:ℝ)^2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_div_atTop C
  -- the loss of the string
  have h2 := (any_tube hf hp hm (r := r) (fun K => ?_) (fun η hη => ?_) B v ?_
    (show 0 < 0.0001*(tautG * TautString.roughness f) by positivity)).1
  · refine prob_one fun ε hε => ?_
    filter_upwards [hC, hC0.eventually_le_const (show 0 < ε/3 by positivity),
      h2.eventually_le_const (show 0 < ε/3 by positivity),
      count_small hf hp hl hr hm hin hs (c := l) (by simp only [l]; nlinarith) (ε/3) (by positivity),
      ((tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop (1/l), eventually_gt_atTop 0]
      with n ⟨E, _, e1, e2⟩ b1 b2 b3 b4 hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have b4 : 1 ≤ l*(n:ℝ)^(1/3:ℝ) := (div_le_iff₀' hl0).1 b4
    refine (measureReal_mono (s₂ := Eᶜ ∪ ({X : Fin n → ℝ | l*(n:ℝ)^(1/3:ℝ) ≤ (B n X).card}ᶜ ∪
      {X | 0.0001*(tautG * TautString.roughness f) ≤ |(n:ℝ)^(2/3:ℝ) *
        TautString.lossOf f (tautHist X (B n X) (v n X)) - tautG * TautString.roughness f|})) fun X hX => ?_).trans ?_
    · by_contra h
      simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not, not_le] at h
      obtain ⟨a1, a2, a3⟩ := h
      have a4 : budgetLoss f X (B n X).card ≤ budgetLoss f X ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊ :=
        budget_anti X (Nat.floor_pos.2 b4) (Nat.floor_le_of_le (not_lt.1 a2))
      have hT : 0 < (n:ℝ)^(2/3:ℝ) := by positivity
      have a5 := (mul_le_mul_of_nonneg_left a4 hT.le).trans_lt (e2 X a1)
      refine hX ⟨a5, lt_of_mul_lt_mul_left ?_ hT.le⟩
      have := (abs_lt.1 a3).1
      nlinarith [mul_pos (show 0 < tautG by linarith) hR]
    · refine (measureReal_union_le _ _).trans ((add_le_add_right (measureReal_union_le _ _) _).trans ?_)
      linarith
  · -- the radius is large enough
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hin, hl.large.eventually_gt_atTop K] with n a1 a2
    refine ((measureReal_eq_zero_iff).2 (measure_eq_zero_iff_ae_notMem.2 ?_)).symm
    filter_upwards [a1] with X a3 a4
    exact (a2.trans_le (mul_le_mul_of_nonneg_left a3.1 (by positivity))).not_ge a4
  · obtain ⟨K, hK⟩ := hr.small
    refine ⟨K, ?_⟩
    filter_upwards [hin, hK] with n a1 a2
    refine le_of_eq_of_le ((measureReal_eq_zero_iff).2 (measure_eq_zero_iff_ae_notMem.2 ?_)) hη.le
    filter_upwards [a1] with X a3 a4
    exact (a3.2.trans a2).not_gt a4
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs] with n a1
    exact ((measureReal_eq_zero_iff).2 (ae_iff.1 a1)).symm

end OracleCount.StringBins
