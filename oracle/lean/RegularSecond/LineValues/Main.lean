module

public import RegularSecond.LineValues.Scales
public import RegularSecond.Values.Main

/-! # Goal 9: every value in $[0,2/\sqrt3]$ is a limit point, on ℝ and on [0,∞)

$\Phi_n\leε$ for some large n and $\Phi_n\ge2/\sqrt3-ε$ for others. As Φ changes slowly, it comes close
to everything in between infinitely often. The step from Φ to the gain is `GainValue`. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace LineValues
open LineFormula
open Formula (lev lev_nonneg)

variable {f f' F : ℝ → ℝ} {Ω : Set ℝ} {𝒢 : Set (ℝ × ℝ)}

/-- $\Phi_n\leε$ infinitely often. -/
theorem often_low (S : Swings F f' Low) (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
    (hF : ∀ h a, Fits Ω h a → bias f h a = bias F h a) (h𝒢 : 𝒢 ∈ lineFamilies Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n in atTop, lineValue 𝒢 f f' n ≤ 0 + ε := by
  rw [zero_add, frequently_iff]
  intro U hU'
  have hU : ∀ᶠ n in atTop, n ∈ U := hU'
  have hA := hf.slope_pos hΩ
  set K := (∫ x, f' x ^ 2) * √(∫ x, f x ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨N, n, ⟨p1, p2, p3⟩, A, δ, d0, d1, T, hT, L⟩ := S.pick hΩ hf hF
    (show 0 < min (3 / 8 * ε ^ 2) (min 1 (1 / (2 * K + 3))) by positivity)
    (hU.and ((hf.level_window hΩ h𝒢 (show (0:ℝ) < 1 / 20 by norm_num) 2 two_pos.le).and
      (hf.level_le hΩ h𝒢 one_pos)))
  refine ⟨n, p1, ?_⟩
  have d2 : δ ≤ 3 / 8 * ε ^ 2 := d1.trans (min_le_left _ _)
  have d3 : δ ≤ 1 / (2 * K + 3) := d1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hN : 10 ≤ N := A.ten
  have hs := scale_pos (by omega : 2 ≤ N)
  have hN0 : (10:ℝ) ≤ N := by exact_mod_cast hN
  have hlN : 0 < log (N:ℝ) := log_pos (by linarith)
  have hlb := A.log_lower
  have hup := A.upper
  have hrisk (h a) (H : Fits Ω h a) :
      |risk f n h a + (∫ x, f x ^ 2) / n - rough F n h a| ≤ 1 * scale N :=
    (A.risk h a H).trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
  have : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0, le_rfl⟩⟩
  refine ciSup_le fun ⟨t, ht⟩ => ?_
  change lev (lineCount f' n) (lineLevel 𝒢 f f' n t) - t ≤ _
  rcases le_or_gt 2 t with h2 | h2
  · linarith [(p3 t ht).2 h2]
  obtain ⟨T', hT', hc⟩ := hf.level_set hΩ h𝒢 A.pos t
  have hγ0 : 0 ≤ lineScale f f' n := le_trans (by positivity) A.lower
  have hsub : T' ⊆ T := by
    intro m hm
    obtain ⟨G, hG, m0, m1, h3⟩ := (hT' m).mp hm
    have hfit := fits_of_mem h𝒢 hG
    have hγ : t * lineScale f f' n ≤ 2 * lineScale f f' n := by gcongr
    have hw := A.win hfit.1 (p2 _ _ hfit (h3.trans (by linarith)))
    by_contra hne
    have k1 := L _ G.2 hw fun m' hm' ⟨q1, q2⟩ => hne (by
      have e1 : m < m' + 1 := by exact_mod_cast m0.trans_lt q2
      have e2 : m' < m + 1 := by exact_mod_cast q1.trans_lt m1
      rwa [show m = m' by omega])
    have hmem := nat_mem h𝒢 (by omega : 0 < N)
    have k2 := (abs_le.mp (hrisk _ _ hfit)).1
    have k3 := (abs_le.mp (hrisk _ _ (fits_of_mem h𝒢 hmem))).2
    have k4 := bestRisk_le f n hmem
    have k5 : (2 * K + 3) * scale N ≤ scale N / δ := by
      rw [le_div_iff₀ (by positivity)] at d3
      rw [le_div_iff₀ d0]; nlinarith
    dsimp only at k2 k3 k4
    linarith
  have h3 := Finset.card_le_card hsub
  rw [hc] at h3
  suffices lev (lineCount f' n) (lineLevel 𝒢 f f' n t) ≤ ε by linarith
  refine Formula.lev_le (by linarith) hε.le ?_
  rcases Nat.eq_zero_or_pos (lineLevel 𝒢 f f' n t) with h0 | h0
  · rw [h0, Nat.cast_zero, log_zero, mul_zero]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have h4 : log (lineLevel 𝒢 f f' n t : ℝ) ≤ δ * log N :=
    (log_le_log (by exact_mod_cast h0) (by exact_mod_cast h3)).trans hT
  calc _ ≤ 4 / 3 * (3 / 8 * ε ^ 2 * (2 * log (lineCount f' n))) := by
        gcongr
        refine h4.trans ?_
        gcongr; linarith
    _ = _ := by ring

/-- $\Phi_n\ge2/\sqrt3-η$ infinitely often. -/
theorem often_high (S : Swings F f' High) (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
    (hF : ∀ h a, Fits Ω h a → bias f h a = bias F h a) (h𝒢 : 𝒢 ∈ lineFamilies Ω) {η : ℝ} (hη : 0 < η) :
    ∃ᶠ n in atTop, 2 / √3 - η ≤ lineValue 𝒢 f f' n := by
  have hA := hf.slope_pos hΩ
  have hQ := hf.sq_pos
  set K := (∫ x, f' x ^ 2) * √(∫ x, f x ^ 2) with hK
  have hK0 : 0 < K := by positivity
  rw [frequently_iff]
  intro U hU'
  have hU : ∀ᶠ n in atTop, n ∈ U := hU'
  -- the tolerance
  set r := 96 / K with hr
  have hr0 : 0 < r := by positivity
  set ε := min (1 / 2) (min (η / (4 * r)) (min (η / 16) (exp (-(16 / η))))) with hεd
  have hε : 0 < ε := by positivity
  obtain ⟨N, n, ⟨p1, p2, p3⟩, A, δ, d0, d1, L⟩ := S.pick hΩ hf hF hε
    (hU.and ((hf.level_window hΩ h𝒢 (show (0:ℝ) < 1 / 20 by norm_num) 2 two_pos.le).and
      (hf.value_facts hΩ h𝒢 one_pos)))
  refine ⟨n, p1, ?_⟩
  have e2 : ε ≤ η / (4 * r) := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε ≤ η / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ε ≤ exp (-(16 / η)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e1 : ε ≤ 1 / 2 := min_le_left _ _
  have hN : 10 ≤ N := A.ten
  have hs := scale_pos (by omega : 2 ≤ N)
  have hN0 : (10:ℝ) ≤ N := by exact_mod_cast hN
  have hl : 16 / η ≤ log N := by
    rw [le_log_iff_exp_le (by linarith)]
    refine le_trans ?_ A.large
    rw [le_div_iff₀ hε]
    calc _ ≤ exp (16 / η) * exp (-(16 / η)) := by gcongr
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  obtain ⟨l, h1, T, hT, h2⟩ := L
  have hlow := A.lower
  have l2 := A.log_upper
  have hlN : 0 < log (N:ℝ) := lt_of_lt_of_le (by positivity) hl
  have l1 : 0 < log (lineCount f' n) := by linarith [A.log_lower]
  have hrisk := A.risk
  have hwin (h : ℝ) (hh : 0 < h) := A.win hh
  have hpos := A.pos
  set γ := lineScale f f' n
  have hγ : 0 < γ := lt_of_lt_of_le (by positivity) hlow
  set q := (∫ x, f x ^ 2) / (n:ℝ)
  have hδs : δ * scale N ≤ ε * scale N := by gcongr
  -- the least risk
  have hU2 : l - q - 2 * ε * scale N ≤ bestRisk 𝒢 f n := by
    refine le_of_forall_pos_le_add fun x hx => ?_
    obtain ⟨G, hG, h3⟩ := LineH1.exists_risk h𝒢 f n (show 0 < min x (2 * γ) by positivity)
    have hfit := fits_of_mem h𝒢 hG
    have hw := hwin _ hfit.1 (p2 _ _ hfit (h3.trans (by linarith [min_le_right x (2 * γ)])))
    have k1 := h1 _ G.2 hw
    have k2 := (abs_le.mp (hrisk _ _ hfit)).1
    linarith [min_le_left x (2 * γ)]
  set t := r * ε with htd
  have ht : 0 ≤ t := by positivity
  have hrγ : 4 * (ε * scale N) ≤ t * γ := by
    calc _ = r * ε * (K / 24 * scale N) := by rw [hr]; field_simp; norm_num
      _ ≤ _ := by gcongr
  have hcount : (N:ℝ) ^ (1 - δ) ≤ lineLevel 𝒢 f f' n t := by
    obtain ⟨T', hT', hc⟩ := hf.level_set hΩ h𝒢 hpos t
    rw [← hc]
    refine hT.trans ?_
    exact_mod_cast Finset.card_le_card fun m hm => by
      obtain ⟨hw, h3⟩ := h2 m hm
      have hm0 : 0 < m := by
        have := hw.1
        rw [one_div_pos] at this; exact_mod_cast this
      have hmem := nat_mem h𝒢 hm0
      refine (hT' m).mpr ⟨_, hmem, ?_, ?_, ?_⟩
      · dsimp only; rw [one_div_one_div]
      · dsimp only; rw [one_div_one_div]; linarith
      · have k2 := (abs_le.mp (hrisk _ _ (fits_of_mem h𝒢 hmem))).2
        change _ ≤ _ + t * γ
        dsimp only at k2 ⊢
        linarith
  have h5 := p3.2.1 t ht
  refine le_trans ?_ h5
  set b := lineCount f' n
  have hy : 1 - η / 4 ≤ log (lineLevel 𝒢 f f' n t : ℝ) / log b := by
    have k1 : (1 - δ) * log N ≤ log (lineLevel 𝒢 f f' n t : ℝ) := by
      rw [← log_rpow (by linarith)]
      exact log_le_log (by positivity) hcount
    rw [le_div_iff₀ l1]
    refine le_trans ?_ k1
    rw [div_le_iff₀ hη] at hl
    rcases le_or_gt (1 - η / 4) 0 with h0 | h0
    · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - δ) hlN.le]
    · calc _ ≤ (1 - η / 4) * (log N + 1) := by gcongr
        _ ≤ _ := by nlinarith
  have hsq3 : (2 / √3 : ℝ) ^ 2 = 4 / 3 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  have h32 : (2 / √3 : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ √(3:ℝ) := one_le_sqrt.mpr (by norm_num)
    linarith
  have hlev : 2 / √3 * (1 - η / 4) ≤ lev b (lineLevel 𝒢 f f' n t) := by
    rcases le_or_gt (1 - η / 4) 0 with h0 | h0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0).trans (lev_nonneg _ _)
    · apply le_sqrt_of_sq_le
      rw [mul_pow, hsq3]
      have : (1 - η / 4) ^ 2 ≤ 1 - η / 4 := by nlinarith
      linarith
  have ht2 : t ≤ η / 4 := by
    calc t ≤ r * (η / (4 * r)) := by rw [htd]; gcongr
      _ = _ := by field_simp
  have : 2 / √3 * (η / 4) ≤ 2 * (η / 4) := by gcongr
  linarith

/-- One density on Ω for which $\Phi_n$ has all limit points in $[0,2/\sqrt3]$, for every family of
grids at once. -/
theorem exists_values (hΩ : Ω ∈ lineDomains) : ∃ f f' : ℝ → ℝ, LineH1 Ω f f' ∧ HasCompactSupport f ∧
    0 < f 0 ∧ ∀ 𝒢 ∈ lineFamilies Ω, ∀ c ∈ Icc 0 (2 / √3),
      MapClusterPt c atTop fun n => lineValue 𝒢 f f' n := by
  obtain ⟨f, f', F, hf, h1, h2, hF, S1, S2⟩ := exists_density hΩ
  refine ⟨f, f', hf, h1, h2, fun 𝒢 h𝒢 c hc => ?_⟩
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hs
  have := Values.often_between (half_pos hε) hc.1 hc.2 (value_slow hΩ hf h𝒢 (half_pos hε))
    (often_low S1 hΩ hf hF h𝒢 (half_pos hε)) (often_high S2 hΩ hf hF h𝒢 (half_pos hε))
  refine this.mono fun n hn => hsub ?_
  rw [Metric.mem_ball, Real.dist_eq]
  linarith

/-- Compact support gives every log-moment. -/
theorem logMoment_of_compact (hf : Integrable f) (h : HasCompactSupport f) {θ : ℝ} (hθ : 0 ≤ θ) :
    LogMoment f θ := by
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.subset_closedBall 0
  have hm : Measurable fun x : ℝ => posLog |x| ^ θ := by
    unfold posLog
    fun_prop
  refine (hf.norm.const_mul (posLog R ^ θ)).mono' (hm.aestronglyMeasurable.mul hf.1)
    (.of_forall fun x => ?_)
  have h0 : 0 ≤ posLog |x| := posLog_nonneg
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  by_cases hx : f x = 0
  · simp [hx]
  have hx1 : |x| ≤ R := by simpa using hR (subset_tsupport f hx)
  have hx0 := abs_nonneg x
  have h2 : posLog |x| ≤ posLog R :=
    monotoneOn_posLog (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hx1
  gcongr

end LineValues
open LineFormula LineValues

/-- The limit points of the gain lie in $[0,2/\sqrt3]$. -/
theorem LineValues.limit_points_mem (H : GainValue) {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) {f f' : ℝ → ℝ}
    (hf : LineH1 Ω f f') {𝒢 : Set (ℝ × ℝ)} (h𝒢 : 𝒢 ∈ lineFamilies Ω)
    (h : LogMoment f (1/4) ∨ 𝒢 = integerGrids) {c : ℝ}
    (hc : MapClusterPt c atTop fun n => gain 𝒢 f n / lineScale f f' n) : c ∈ Icc 0 (2 / √3) := by
  have h1 := H Ω hΩ f f' hf 𝒢 h𝒢 h
  have key (ε : ℝ) (hε : 0 < ε) : c ∈ Icc (-ε) (2 / √3 + ε) := by
    refine isClosed_Icc.mem_of_mapClusterPt hc ?_
    filter_upwards [hf.value_facts hΩ h𝒢 (half_pos hε), Metric.tendsto_nhds.mp h1 (ε / 2) (half_pos hε)]
      with n ⟨_, _, a1, a2⟩ a3
    rw [Real.dist_eq, sub_zero] at a3
    obtain ⟨a4, a5⟩ := abs_lt.mp a3
    constructor <;> linarith
  exact ⟨le_of_forall_pos_le_add fun ε hε => by linarith [(key ε hε).1],
    le_of_forall_pos_le_add fun ε hε => (key ε hε).2⟩

/-- **Goal 9**, given the last part of `FormulaLine`. -/
theorem limit_points_line_of_gain (H : GainValue) : LimitPointsLine := by
  refine ⟨fun Ω hΩ f f' hf 𝒢 h𝒢 h c hc => limit_points_mem H hΩ hf h𝒢 h hc, ?_, ?_⟩
  · have hΩ : (univ : Set ℝ) ∈ lineDomains := .inl rfl
    obtain ⟨f, f', hf, h1, -, h2⟩ := exists_values hΩ
    refine ⟨f, f', hf, h1, fun 𝒢 h𝒢 c hc => ?_⟩
    have h𝒢' : 𝒢 ∈ lineFamilies univ := by
      rcases h𝒢 with rfl | rfl
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl rfl)
    exact H.clusterPt hΩ hf h𝒢' (.inl (logMoment_of_compact hf.integrable h1 (by norm_num)))
      (h2 𝒢 h𝒢' c hc)
  · have hΩ : Ici (0:ℝ) ∈ lineDomains := .inr rfl
    obtain ⟨f, f', hf, h1, h0, h2⟩ := exists_values hΩ
    have h𝒢 : fixedGrids ∈ lineFamilies (Ici 0) := .inr (.inl rfl)
    exact ⟨f, f', hf, h1, h0, fun c hc => H.clusterPt hΩ hf h𝒢
      (.inl (logMoment_of_compact hf.integrable h1 (by norm_num))) (h2 _ h𝒢 c hc)⟩

/-- **Goal 9**, given `FormulaLine`. -/
theorem limit_points_line_of_formula (H : FormulaLine) : LimitPointsLine :=
  limit_points_line_of_gain (gainValue_of_formula H)

end OracleCount.RegularSecond
