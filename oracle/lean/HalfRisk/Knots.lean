module

public import HalfRisk.Risk
public import LineRisk.Knots

/-! # Fits to a pilot on the half-line

`half_any_knots`: one error bounds the excess loss of all fits to an accurate pilot, for all fine
knot sets at once. So the set and the fit may depend on the sample in any way.
`half_pilot_risk`: measurable fits to such a pilot have the sharp risk. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HalfRisk
open GeneralPilot LineRisk SharpRisk
variable {f : ℝ → ℝ}

/-- **One error.** Let P n U say that U is an upper bound for some losses, and let O be a lower
bound of all such U with scaled mean tending to ℓ. If for each δ there are such U with scaled mean
at most ℓ + δ, then some R of scaled mean tending to 0 makes O + R such a bound. -/
theorem one_error {μ : ∀ n : ℕ, Measure (Fin n → ℝ)} {O : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {c : ℕ → ℝ}
    {ℓ : ℝ} (hc : ∀ n, 0 ≤ c n) (hO : ∀ n, Integrable (O n) (μ n))
    (hl : Tendsto (fun n => c n * ∫ X, O n X ∂μ n) atTop (𝓝 ℓ))
    {P : ∀ n : ℕ, ((Fin n → ℝ) → ℝ) → Prop}
    (hP : ∀ n U, P n U → Integrable U (μ n) ∧ O n ≤ᵐ[μ n] U)
    (hU : ∀ δ > 0, ∀ᶠ n in atTop, ∃ U, P n U ∧ c n * ∫ X, U X ∂μ n ≤ ℓ + δ) :
    ∃ R : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ R n X) ∧
      (∀ᶠ n in atTop, Integrable (R n) (μ n)) ∧
      Tendsto (fun n => c n * ∫ X, R n X ∂μ n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ U, P n U ∧ ∀ᵐ X ∂μ n, U X = O n X + R n X := by
  classical
  let b (n : ℕ) (U : {U // P n U}) : ℝ := c n * ∫ X, U.1 X ∂μ n
  have hlow (n : ℕ) {U : (Fin n → ℝ) → ℝ} (h : P n U) :
      c n * ∫ X, O n X ∂μ n ≤ c n * ∫ X, U X ∂μ n :=
    mul_le_mul_of_nonneg_left (integral_mono_ae (hO n) (hP n U h).1 (hP n U h).2) (hc n)
  have hex (n : ℕ) : ∃ U : (Fin n → ℝ) → ℝ, (∃ V, P n V) →
      P n U ∧ ∀ V, P n V → c n * ∫ X, U X ∂μ n ≤ c n * (∫ X, V X ∂μ n) + 1/((n:ℝ)+1) := by
    by_cases h : ∃ V, P n V
    · have : Nonempty {U // P n U} := let ⟨V, hV⟩ := h; ⟨⟨V, hV⟩⟩
      have hb : BddBelow (range (b n)) := ⟨_, by rintro _ ⟨U, rfl⟩; exact hlow n U.2⟩
      obtain ⟨U, hU⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ U, b n U)
        (show (0:ℝ) < 1/((n:ℝ)+1) by positivity))
      exact ⟨U.1, fun _ => ⟨U.2, fun V hV => hU.le.trans
        (add_le_add (ciInf_le hb ⟨V, hV⟩) le_rfl)⟩⟩
    · exact ⟨0, fun h1 => absurd h1 h⟩
  choose U hU' using hex
  have hne : ∀ᶠ n in atTop, ∃ V, P n V := (hU 1 one_pos).mono fun n ⟨V, h, _⟩ => ⟨V, h⟩
  have hlim : Tendsto (fun n => c n * ∫ X, U n X ∂μ n) atTop (𝓝 ℓ) := by
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [hl.eventually_const_lt ha, hne] with n h1 h2
      exact h1.trans_le (hlow n (hU' n h2).1)
    · have hδ : 0 < (a-ℓ)/2 := by linarith
      filter_upwards [hU _ hδ, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ]
        with n ⟨V, h1, h2⟩ h3
      linarith [(hU' n ⟨V, h1⟩).2 V h1]
  have hR (n : ℕ) (h : ∃ V, P n V) :
      (fun X => max (U n X - O n X) 0) =ᵐ[μ n] fun X => U n X - O n X :=
    (hP n _ (hU' n h).1).2.mono fun X hX => max_eq_left (sub_nonneg.mpr hX)
  refine ⟨fun n X => max (U n X - O n X) 0, fun n X => le_max_right _ _, ?_, ?_, ?_⟩
  · filter_upwards [hne] with n h
    exact ((hP n _ (hU' n h).1).1.sub (hO n)).congr (hR n h).symm
  · have h1 := hlim.sub hl
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [hne] with n h
    rw [integral_congr_ae (hR n h), integral_sub (hP n _ (hU' n h).1).1 (hO n), mul_sub]
  · filter_upwards [hne] with n h
    refine ⟨U n, (hU' n h).1, (hR n h).mono fun X hX => ?_⟩
    simp only at hX ⊢
    rw [hX]; ring

theorem cut_memLp {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ici 0))) :
    MemLp (cut g) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet).mpr hg

theorem cut_dist (g f : ℝ → ℝ) : lineDist (cut g) (cut f) = ∫ x in Ici 0, (g x - f x)^2 := by
  rw [lineDist, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  rcases le_or_gt 0 x with hx | hx
  · simp only [cut_eq hx]; rw [indicator_of_mem (mem_Ici.mpr hx)]
  · simp only [cut_neg hx]; rw [indicator_of_notMem (notMem_Ici.mpr hx)]; ring

theorem HalfKnotFit.line {g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {S : Set ℝ} {τ : ℝ} {B : Bins}
    (h : HalfKnotFit g X S τ B) : LineKnotFit (cut g) X (S ∩ Ici 0) τ B := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := (halfFit_iff.mp h1).2
  refine ⟨h1.1, fun e he => ⟨⟨(h2 e he).1, (h4 e he).1⟩, (h2 e he).2, (h4 e he).2⟩,
    fun C hC hCS => ?_⟩
  have h5 : HalfFit X C := ⟨hC, fun e he => (hCS e he).1.2⟩
  rw [← halfLoss_eq g h1, ← halfLoss_eq g h5]
  exact h3 C h5 fun e he => ⟨(hCS e he).1.1, (hCS e he).2.1⟩

/-- **Any fine knots, any fit, on the half-line.** -/
theorem half_any_knots (h : HalfH1 f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : HalfPilotRisk f g)
    {A : ℝ} (hA : 0 < A) {d K τ : ℕ → ℝ} (hd0 : ∀ n, 0 ≤ d n) (hτ0 : ∀ n, 0 ≤ τ n)
    (hK : Tendsto K atTop atTop)
    (hd : Tendsto (fun n : ℕ => d n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0))
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ R : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n X, 0 ≤ R n X) ∧
      (∀ᶠ n in atTop, Integrable (R n) (sampleLaw n (halfLaw f))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, R n X ∂sampleLaw n (halfLaw f)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (halfLaw f), ∀ (S : Set ℝ) (B : Bins),
        HalfFine S (d n) (K n) (A * (n:ℝ)^(-(1/3):ℝ)) → HalfKnotFit (g n X) X S (τ n) B →
          halfLoss f X B ≤ halfOracle f X + R n X := by
  obtain ⟨-, hpos, hOi, hOl⟩ := half_sharp_risk h
  have hp0 := half_prob h
  rw [← halfLaw_eq] at hp0
  have hp (n : ℕ) : IsProbabilityMeasure (sampleLaw n (halfLaw f)) := by
    unfold sampleLaw; infer_instance
  let E (n : ℕ) (X : Fin n → ℝ) : ℝ := 2 * (∫ x in Ici 0, (g n X x - f x)^2) + τ n
  have hE0 (n X) : 0 ≤ E n X := add_nonneg (mul_nonneg zero_le_two
    (integral_nonneg fun _ => sq_nonneg _)) (hτ0 n)
  have hEi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw n (halfLaw f)) :=
    hg.int.mono fun n h1 => (h1.const_mul 2).add (integrable_const _)
  have hEl : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, E n X ∂sampleLaw n (halfLaw f)) atTop
      (𝓝 0) := by
    have h1 := (hg.lim.const_mul 2).add hτ
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hg.int] with n h1
    have h3 := integral_add (h1.const_mul 2)
      (integrable_const (μ := sampleLaw n (halfLaw f)) (τ n))
    rw [integral_const, probReal_univ, one_smul, integral_const_mul] at h3
    simp only [E]
    rw [h3]; ring
  let P (n : ℕ) (U : (Fin n → ℝ) → ℝ) : Prop := Integrable U (sampleLaw n (halfLaw f)) ∧
    ∀ᵐ X ∂sampleLaw n (halfLaw f), halfOracle f X ≤ U X ∧ ∀ (S : Set ℝ) (B : Bins),
      HalfFine S (d n) (K n) (A * (n:ℝ)^(-(1/3):ℝ)) → HalfKnotFit (g n X) X S (τ n) B →
        halfLoss f X B ≤ U X
  have key : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∃ U, P n U ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, U X ∂sampleLaw n (halfLaw f) ≤ halfLimit f + δ := fun δ hδ => by
    set ℓ := halfLimit f
    set η := δ/(4*(ℓ+1))
    have hη : 0 < η := by positivity
    have hηe : η*(ℓ+1) = δ/4 := by simp only [η]; field_simp
    have hδ1 : 0 < min (δ/4) 1 := by positivity
    have h5 := hEl.const_mul (4*(1+1/η))
    rw [mul_zero] at h5
    filter_upwards [half_upper h hA hd0 hK hd hδ1, hEi,
      h5.eventually_lt_const (show 0 < δ/4 by positivity)] with n ⟨U, hUi, hUe, hU⟩ hEn hEs
    rw [← halfLaw_eq] at hUi hUe hU
    refine ⟨fun X => (1+η)*U X + 4*(1+1/η)*E n X, ⟨(hUi.const_mul _).add (hEn.const_mul _), ?_⟩, ?_⟩
    · filter_upwards [hU] with X hX
      have hO : halfOracle f X ≤ U X := by
        have h2 := hX univ (fine_univ_half (hd0 n) (by positivity))
        rwa [univ_inter, ← halfOracle_eq] at h2
      have hU0 : 0 ≤ U X := (halfOracle_nonneg f X).trans hO
      have hE := hE0 n X
      refine ⟨?_, fun S B hS hB => ?_⟩
      · have h6 : 0 ≤ η*U X := by positivity
        have h7 : 0 ≤ 4*(1+1/η)*E n X := by positivity
        linarith
      · have h6 := hB.line.attain (hτ0 n) h.density.memLp (cut_memLp (hg.l2 n X)) (hX S hS)
        rw [cut_dist, ← halfLoss_eq f hB.1] at h6
        change _ ≤ √(U X) + 2 * √(E n X) at h6
        have h7 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h6 2
        rw [Real.sq_sqrt (halfLoss_nonneg _ _ _)] at h7
        have h8 := Real.sq_sqrt hU0
        have h9 := Real.sq_sqrt hE
        have h10 : 0 ≤ 1/η * (η * √(U X) - 2*√(E n X))^2 := by positivity
        have h11 : 1/η * (η * √(U X) - 2*√(E n X))^2 =
            η * √(U X)^2 + 4*(1/η) * √(E n X)^2 - 4 * (√(U X) * √(E n X)) := by
          field_simp; ring
        rw [h11, h8, h9] at h10
        nlinarith
    · rw [integral_add (hUi.const_mul _) (hEn.const_mul _), integral_const_mul,
        integral_const_mul]
      have h6 := mul_le_mul_of_nonneg_left hUe (show 0 ≤ 1+η by positivity)
      have h7 := min_le_left (δ/4) 1
      have h8 := mul_le_mul_of_nonneg_left (min_le_right (δ/4) 1) hη.le
      calc _ = (1+η)*((n:ℝ)^(2/3:ℝ) * ∫ X, U X ∂sampleLaw n (halfLaw f)) +
            4*(1+1/η)*((n:ℝ)^(2/3:ℝ) * ∫ X, E n X ∂sampleLaw n (halfLaw f)) := by ring
        _ ≤ ℓ + δ := by linarith
  obtain ⟨R, h1, h2, h3, h4⟩ := one_error (P := P) (O := fun n => halfOracle f)
    (c := fun n => (n:ℝ)^(2/3:ℝ)) (fun n => by positivity) hOi hOl
    (fun n U hU => ⟨hU.1, hU.2.mono fun X hX => hX.1⟩) key
  refine ⟨R, h1, h2, h3, h4.mono fun n ⟨U, hU, hUR⟩ => ?_⟩
  filter_upwards [hU.2, hUR] with X h5 h6 S B hS hB
  exact (h5.2 S B hS hB).trans_eq h6

/-- **From a pilot to a histogram.** Measurable near fits to a pilot with risk o(n^{-2/3}) have the
sharp risk, and their mean excess over the oracle is o(n^{-2/3}). -/
theorem half_pilot_risk (h : HalfH1 f) {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : HalfPilotRisk f g)
    {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ n, ∀ᵐ X ∂sampleLaw n (halfLaw f), HalfKnotFit (g n X) X univ (τ n) (B n X))
    (hm : ∀ n, AEStronglyMeasurable (fun X => halfLoss f X (B n X)) (sampleLaw n (halfLaw f))) :
    (∀ᶠ n in atTop, Integrable (fun X => halfLoss f X (B n X)) (sampleLaw n (halfLaw f))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, halfLoss f X (B n X) ∂sampleLaw n (halfLaw f))
      atTop (𝓝 (halfLimit f)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, (halfLoss f X (B n X) - halfOracle f X) ∂sampleLaw n (halfLaw f)) atTop (𝓝 0) := by
  obtain ⟨-, -, hO, hlim⟩ := half_sharp_risk h
  obtain ⟨R, -, h1, h2, h3⟩ := half_any_knots h hg one_pos (d := fun _ => 0)
    (K := fun n => n) (fun _ => le_rfl) hτ0 tendsto_natCast_atTop_atTop (by simp) hτ
  have h3' : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (halfLaw f),
      halfLoss f X (B n X) ≤ halfOracle f X + R n X := h3.mono fun n h4 => by
    filter_upwards [h4, hB n] with X h5 h6
    exact h5 univ _ (fine_univ_half le_rfl (by positivity)) h6
  have hi : ∀ᶠ n in atTop,
      Integrable (fun X => halfLoss f X (B n X)) (sampleLaw n (halfLaw f)) := by
    filter_upwards [h1, h3'] with n h4 h5
    refine ((hO n).add h4).mono' (hm n) (h5.mono fun X hX => ?_)
    rw [Real.norm_of_nonneg (halfLoss_nonneg _ _ _)]
    exact hX
  have he : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      ∫ X, (halfLoss f X (B n X) - halfOracle f X) ∂sampleLaw n (halfLaw f)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity)
      (integral_nonneg_of_ae ((hB n).mono fun X hX =>
        sub_nonneg.mpr (halfOracle_le f hX.1)))) ?_ h2
    filter_upwards [h1, h3', hi] with n h4 h5 h6
    exact mul_le_mul_of_nonneg_left (integral_mono_ae (h6.sub (hO n)) h4
      (h5.mono fun X hX => sub_le_iff_le_add'.mpr hX)) (by positivity)
  refine ⟨hi, ?_, he⟩
  have h7 := hlim.add he
  rw [add_zero] at h7
  refine h7.congr' ?_
  filter_upwards [hi] with n h4
  rw [integral_sub h4 (hO n)]; ring

end OracleCount.HalfRisk
