module

public import RegularSecond.Noise.WinCommon

/-! # The maximum over the window, upper half -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {f f' : ℝ → ℝ} {K : ℕ} {a : ℕ → ℝ} {v : ℝ}

theorem windowUpper (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) :
    WindowUpper f f' K a v := by
  intro ε hε
  have hl := l2_pos hf.toUnitH1
  have hbt := best_tendsto hf.toUnitH1
  set σ := formSize f f' K a v
  have hσ : 0 ≤ σ := sqrt_nonneg _
  set σ' := σ + ε / 4
  have hσ' : 0 < σ' := by positivity
  set x := min 1 (ε / (12 * σ'))
  have hx : 0 < x := by positivity
  have hx1 : x ≤ 1 := min_le_left _ _
  have hx2 : 3 * x * σ' ≤ ε / 4 := by
    have := min_le_right 1 (ε / (12 * σ'))
    rw [le_div_iff₀ (by positivity)] at this
    simp only [x]; linarith
  refine ⟨min (x / 2) (1/8), by positivity, fun η hη => ?_⟩
  have hη0 := hη.1
  have hη1 : η < x / 2 := hη.2.trans_le (min_le_left _ _)
  have hη2 : η < 1/8 := hη.2.trans_le (min_le_right _ _)
  have h14 : η < 1/4 := by linarith
  have h34 : -(3/4) < η := by linarith
  obtain ⟨M, hM, htr⟩ := window_transfer hf.toUnitH1 ha v h14 h34 (half_pos hε)
  have key := htr (fun n => {z | ∃ m ∈ window f' η n, (σ + ε) * unitScale f f' n < z m})
    (fun n => {z | ∃ m ∈ window f' η n, (σ + ε / 2) * unitScale f f' n < z m})
    (fun n => by
      have : {z : ℕ → ℝ | ∃ m ∈ window f' η n, (σ + ε) * unitScale f f' n < z m} =
        ⋃ m ∈ window f' η n, {z | (σ + ε) * unitScale f f' n < z m} := by ext; simp
      rw [this]
      exact Finset.measurableSet_biUnion _ fun m _ =>
        measurableSet_lt measurable_const (measurable_pi_apply m))
    (fun n => by
      have : {z : ℕ → ℝ | ∃ m ∈ window f' η n, (σ + ε / 2) * unitScale f f' n < z m} =
        ⋃ m ∈ window f' η n, {z | (σ + ε / 2) * unitScale f f' n < z m} := by ext; simp
      rw [this]
      exact Finset.measurableSet_biUnion _ fun m _ =>
        measurableSet_lt measurable_const (measurable_pi_apply m))
    (fun n y z h ⟨m, hm, h1⟩ => ⟨m, hm, by linarith [(abs_le.mp (h m hm)).2]⟩) ?_
  · exact key
  -- the Gaussian model
  set τ := √(2/3) * l2 f * σ'
  have hτ : 0 < τ := by positivity
  have hτ2 : tau2 f f' K a v ≤ τ ^ 2 := by
    have : σ ^ 2 ≤ σ' ^ 2 := by gcongr; simp only [σ']; linarith
    calc _ = 2/3 * l2 f ^ 2 * σ ^ 2 := rfl
      _ ≤ 2/3 * l2 f ^ 2 * σ' ^ 2 := by gcongr
      _ = _ := by simp only [τ]; rw [mul_pow, mul_pow, sq_sqrt (by norm_num)]
  obtain ⟨q, hq, hfacts⟩ := cA_facts hf.toUnitH1 ha h14 h34
  let t (n : ℕ) : ℝ := 1 / √(bestCount f' n / (n:ℝ) ^ 2)
  let N (n : ℕ) : ℝ := 3 * bestCount f' n ^ (3/4 + η)
  have hN : Tendsto N atTop atTop :=
    ((tendsto_rpow_atTop (show 0 < 3/4 + η by linarith)).comp hbt).const_mul_atTop (by norm_num)
  have hmax := maxima_upper_tendsto (l := atTop) (κ := fun n => Fin (M n))
    (ι := fun n => {m // m ∈ window f' η n})
    (A := fun n i => t n • cA f' η K a f n (M n) i) (b := fun n i => t n • cB f' η v f n (M n) i)
    (q := fun n => t n * (q / n)) (c := 1/4) (N := N) hτ (by norm_num) hN
    (by
      filter_upwards [window_card hf.toUnitH1 h14 h34] with n h
      rw [Fintype.card_coe]; exact h.2)
    (by
      filter_upwards [hfacts, hM] with n h ⟨h1, _, h3⟩ i
      rw [Matrix.IsSymm, Matrix.transpose_smul, (h (M n) h1 h3 i i.2).1])
    (by
      filter_upwards [hfacts, hM, scale_pos hf.toUnitH1] with n h ⟨h1, _, h3⟩ hV i
      have := Maxima.opBound_smul (h (M n) h1 h3 i i.2).2 (t n)
      rwa [abs_of_pos (show 0 < t n from one_div_pos.mpr (sqrt_pos.mpr hV))] at this)
    (by
      filter_upwards [op_scaled hf.toUnitH1 (q := q) one_pos, hbt.eventually_ge_atTop 1] with n h hb
      refine h.trans (rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num))
      simp only [N]
      gcongr
      calc _ ≤ bestCount f' n ^ (1:ℝ) := rpow_le_rpow_of_exponent_le hb (by linarith)
        _ = _ := rpow_one _)
    (fun δ hδ => by
      obtain ⟨T, hT⟩ := window_cov hf ha v h14 h34 (show 0 < δ * τ ^ 2 by positivity)
      filter_upwards [hT, hM, scale_pos hf.toUnitH1] with n h ⟨h1, h2, h3⟩ hV i
      have h4 := (abs_le.mp (h (M n) h1 h2 h3 i i.2 i i.2 (.inl rfl))).2
      rw [ite_eq_left rfl] at h4
      have h5 : gVar (cA f' η K a f n (M n) i) (cB f' η v f n (M n) i) ≤
          (1 + δ) * τ ^ 2 * (bestCount f' n / (n:ℝ) ^ 2) := by
        have := mul_le_mul_of_nonneg_right hτ2 hV.le
        change gCov _ _ _ _ ≤ _
        unfold cA cB
        linarith
      rw [Maxima.gVar_smul]
      simp only [t]
      rw [div_pow, one_pow, sq_sqrt hV.le, one_div, inv_mul_le_iff₀ hV]
      linarith)
    (ε := x) hx
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hmax
  have hlog := (tendsto_log_atTop.comp hbt).eventually_ge_atTop (log 3 / η)
  filter_upwards [hlog, hbt.eventually_ge_atTop (exp 1), scale_pos hf.toUnitH1, window_half hf.toUnitH1 h14 h34,
    near_menu hf.toUnitH1] with n hlog hbe hV ⟨_, hhalf⟩ hmenu
  refine measureReal_mono fun w hw => ?_
  obtain ⟨m, hm, h1⟩ := hw
  rw [cen_gFam (fun k hk => hmenu k (hhalf k hk)) hm] at h1
  refine ⟨⟨m, hm⟩, ?_⟩
  rw [Maxima.gForm_smul]
  simp only [Function.comp] at hlog
  set b := bestCount f' n
  have hb0 : 0 < b := (exp_pos 1).trans_le hbe
  have hb1 : 1 ≤ log b := by rwa [le_log_iff_exp_le hb0]
  have hs : 0 < √(b / (n:ℝ) ^ 2) := sqrt_pos.mpr hV
  have hlevel : gLevel (N n) ≤ √(3/2) * (1 + x) * √(log b) := by
    rw [gLevel]
    refine (sqrt_le_sqrt (show 2 * log (N n) ≤ 3/2 * (1 + x) ^ 2 * log b from ?_)).trans_eq ?_
    · have e : log (N n) = log 3 + (3/4 + η) * log b := by
        simp only [N]; rw [log_mul (by norm_num) (by positivity), log_rpow hb0]
      rw [div_le_iff₀ hη0] at hlog
      rw [e]
      have : 2 * ((3/4 + 2 * η)) ≤ 3/2 * (1 + x) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this (zero_le_one.trans hb1)]
    · rw [sqrt_mul (by positivity), sqrt_mul (by norm_num), sqrt_sq (by positivity)]
  have hrt : √(2/3 : ℝ) * √(3/2) = 1 := by rw [← sqrt_mul (by norm_num)]; norm_num
  have hfin : (1 + x) * τ * gLevel (N n) ≤ (σ + ε / 2) * (l2 f * √(log b)) := by
    calc _ ≤ (1 + x) * τ * (√(3/2) * (1 + x) * √(log b)) := by gcongr
      _ = (√(2/3) * √(3/2)) * ((1 + x) ^ 2 * σ') * (l2 f * √(log b)) := by simp only [τ]; ring
      _ ≤ (σ + ε / 2) * (l2 f * √(log b)) := by
          rw [hrt, one_mul]
          gcongr
          have : (1 + x) ^ 2 ≤ 1 + 3 * x := by nlinarith
          calc _ ≤ (1 + 3 * x) * σ' := by gcongr
            _ ≤ _ := by simp only [σ'] at hx2 ⊢; linarith
  refine hfin.trans_lt ?_
  simp only [t]
  rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ hs]
  refine lt_of_eq_of_lt ?_ h1
  rw [unitScale_eq hf.toUnitH1]; ring

end OracleCount.RegularSecond.Noise
