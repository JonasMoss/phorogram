module

public import RegularSecond.Noise.Main

/-! # Few grids have little noise

On a list of $m_0^\kappa$ numbers of bins near $m_0$, with κ small, the noise of the loss is at most
$\varepsilon\gamma_n$. The proof is that of `Noise.windowUpper` with the list in place of the
window. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Share
open Noise hiding window_near near_menu

variable {f f' : ℝ → ℝ} {K : ℕ} {a : ℕ → ℝ} {v : ℝ}

theorem few_upper (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) {ε η : ℝ}
    (hε : 0 < ε) (hη0 : 0 < η) (hη : η < 1 / 8) : ∃ κ > (0:ℝ), ∀ S : ℕ → Finset ℕ,
    (∀ᶠ n : ℕ in atTop, S n ⊆ window f' η n ∧ ((S n).card : ℝ) ≤ bestCount f' n ^ κ) →
    Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ m ∈ S n, ε * unitScale f f' n <
      form K a v f m X - windowMean f' η n fun k => form K a v f k X}) atTop (𝓝 0) := by
  have hl := l2_pos hf.toUnitH1
  have hbt := best_tendsto hf.toUnitH1
  have h14 : η < 1/4 := by linarith
  have h34 : -(3/4) < η := by linarith
  set σ := formSize f f' K a v
  have hσ : 0 ≤ σ := sqrt_nonneg _
  set σ' := σ + 1
  have hσ' : 0 < σ' := by positivity
  set τ := √(2/3) * l2 f * σ'
  have hτ : 0 < τ := by positivity
  set κ := min (1 / 2) ((ε * l2 f / (8 * τ)) ^ 2)
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 2 := min_le_left _ _
  have hκ2 : κ ≤ (ε * l2 f / (8 * τ)) ^ 2 := min_le_right _ _
  refine ⟨κ, hκ, fun S hS => ?_⟩
  obtain ⟨M, hM, htr⟩ := window_transfer hf.toUnitH1 ha v h14 h34 (half_pos hε)
  have key := htr (fun n => {z | ∃ m ∈ S n ∩ window f' η n, ε * unitScale f f' n < z m})
    (fun n => {z | ∃ m ∈ S n ∩ window f' η n, (ε / 2) * unitScale f f' n < z m})
    (fun n => by
      have : {z : ℕ → ℝ | ∃ m ∈ S n ∩ window f' η n, ε * unitScale f f' n < z m} =
        ⋃ m ∈ S n ∩ window f' η n, {z | ε * unitScale f f' n < z m} := by ext; simp
      rw [this]
      exact Finset.measurableSet_biUnion _ fun m _ =>
        measurableSet_lt measurable_const (measurable_pi_apply m))
    (fun n => by
      have : {z : ℕ → ℝ | ∃ m ∈ S n ∩ window f' η n, (ε / 2) * unitScale f f' n < z m} =
        ⋃ m ∈ S n ∩ window f' η n, {z | (ε / 2) * unitScale f f' n < z m} := by ext; simp
      rw [this]
      exact Finset.measurableSet_biUnion _ fun m _ =>
        measurableSet_lt measurable_const (measurable_pi_apply m))
    (fun n y z h ⟨m, hm, h1⟩ => ⟨m, hm, by
      linarith [(abs_le.mp (h m (Finset.mem_inter.mp hm).2)).2]⟩) ?_
  · refine key.congr' ?_
    filter_upwards [hS] with n hn
    rw [Finset.inter_eq_left.mpr hn.1]
    rfl
  -- the Gaussian model
  have hτ2 : tau2 f f' K a v ≤ τ ^ 2 := by
    have : σ ^ 2 ≤ σ' ^ 2 := by gcongr; simp only [σ']; linarith
    calc _ = 2/3 * l2 f ^ 2 * σ ^ 2 := rfl
      _ ≤ 2/3 * l2 f ^ 2 * σ' ^ 2 := by gcongr
      _ = _ := by simp only [τ]; rw [mul_pow, mul_pow, sq_sqrt (by norm_num)]
  obtain ⟨q, hq, hfacts⟩ := cA_facts hf.toUnitH1 ha h14 h34
  let t (n : ℕ) : ℝ := 1 / √(bestCount f' n / (n:ℝ) ^ 2)
  let N (n : ℕ) : ℝ := bestCount f' n ^ κ
  have hN : Tendsto N atTop atTop := (tendsto_rpow_atTop hκ).comp hbt
  have hmax := maxima_upper_tendsto (l := atTop) (κ := fun n => Fin (M n))
    (ι := fun n => {m // m ∈ S n ∩ window f' η n})
    (A := fun n i => t n • cA f' η K a f n (M n) i) (b := fun n i => t n • cB f' η v f n (M n) i)
    (q := fun n => t n * (q / n)) (c := 1/4) (N := N) hτ (by norm_num) hN
    (by
      filter_upwards [hS] with n h
      rw [Fintype.card_coe]
      exact (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans h.2)
    (by
      filter_upwards [hfacts, hM] with n h ⟨h1, _, h3⟩ i
      rw [Matrix.IsSymm, Matrix.transpose_smul,
        (h (M n) h1 h3 i (Finset.mem_inter.mp i.2).2).1])
    (by
      filter_upwards [hfacts, hM, scale_pos hf.toUnitH1] with n h ⟨h1, _, h3⟩ hV i
      have := Maxima.opBound_smul (h (M n) h1 h3 i (Finset.mem_inter.mp i.2).2).2 (t n)
      rwa [abs_of_pos (show 0 < t n from one_div_pos.mpr (sqrt_pos.mpr hV))] at this)
    (by
      filter_upwards [op_scaled hf.toUnitH1 (q := q) one_pos, hbt.eventually_ge_atTop 1] with n h hb
      refine h.trans (rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num))
      simp only [N]
      calc _ ≤ bestCount f' n ^ (1:ℝ) := rpow_le_rpow_of_exponent_le hb (by linarith)
        _ = bestCount f' n := rpow_one _
        _ ≤ _ := by linarith)
    (fun δ hδ => by
      obtain ⟨T, hT⟩ := window_cov hf ha v h14 h34 (show 0 < δ * τ ^ 2 by positivity)
      filter_upwards [hT, hM, scale_pos hf.toUnitH1] with n h ⟨h1, h2, h3⟩ hV i
      have hi := (Finset.mem_inter.mp i.2).2
      have h4 := (abs_le.mp (h (M n) h1 h2 h3 i hi i hi (.inl rfl))).2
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
    (ε := 1) one_pos
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hmax
  filter_upwards [hbt.eventually_ge_atTop (exp 1), scale_pos hf.toUnitH1,
    window_half hf.toUnitH1 h14 h34, Noise.near_menu hf.toUnitH1] with n hbe hV ⟨_, hhalf⟩ hmenu
  refine measureReal_mono fun w hw => ?_
  obtain ⟨m, hm, h1⟩ := hw
  have hmw := (Finset.mem_inter.mp hm).2
  rw [cen_gFam (fun k hk => hmenu k (hhalf k hk)) hmw] at h1
  refine ⟨⟨m, hm⟩, ?_⟩
  rw [Maxima.gForm_smul]
  set b := bestCount f' n
  have hb0 : 0 < b := (exp_pos 1).trans_le hbe
  have hb1 : 1 ≤ log b := by rwa [le_log_iff_exp_le hb0]
  have hs : 0 < √(b / (n:ℝ) ^ 2) := sqrt_pos.mpr hV
  have hlevel : gLevel (N n) ≤ 2 * (ε * l2 f / (8 * τ)) * √(log b) := by
    rw [gLevel]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have e : log (N n) = κ * log b := by simp only [N]; rw [log_rpow hb0]
    rw [e, mul_pow, mul_pow, sq_sqrt (by linarith)]
    have := mul_le_mul_of_nonneg_right hκ2 (by linarith : 0 ≤ log b)
    have : 0 ≤ (ε * l2 f / (8 * τ)) ^ 2 * log b := by positivity
    linarith
  have hfin : (1 + 1) * τ * gLevel (N n) ≤ ε / 2 * (l2 f * √(log b)) := by
    calc _ ≤ (1 + 1) * τ * (2 * (ε * l2 f / (8 * τ)) * √(log b)) := by gcongr
      _ = _ := by field_simp; ring
  refine hfin.trans_lt ?_
  simp only [t]
  rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ hs]
  refine lt_of_eq_of_lt ?_ h1
  rw [unitScale_eq hf.toUnitH1]; ring

/-- The noise of the loss on a short list near $m_0$, in both directions. -/
theorem few_loss (hf : UnitDensity f f') {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ > (0:ℝ), ∀ η ∈ Ioo 0 η₀, ∃ κ > (0:ℝ), ∀ S : ℕ → Finset ℕ,
    (∀ᶠ n : ℕ in atTop, S n ⊆ window f' η n ∧ ((S n).card : ℝ) ≤ bestCount f' n ^ κ) →
    Likely f fun n X => ∀ m ∈ S n, |quadPart 0 lossWeights f m X| ≤ ε * unitScale f f' n := by
  have FD := (noise_facts f f' hf).2 0 lossWeights 0 lossWeights_zero
  obtain ⟨η₁, p1, h1⟩ := mean_loss FD.mean (half_pos hε)
  refine ⟨min η₁ (1 / 8), by positivity, fun η hη => ?_⟩
  have q1 : η < η₁ := hη.2.trans_le (min_le_left _ _)
  have q2 : η < 1 / 8 := hη.2.trans_le (min_le_right _ _)
  obtain ⟨κ₁, k1, u1⟩ := few_upper hf (mixWeights_zero lossWeights_zero 1 0) (1 * 0)
    (half_pos hε) hη.1 q2
  obtain ⟨κ₂, k2, u2⟩ := few_upper hf (mixWeights_zero lossWeights_zero (-1) 0) (-1 * 0)
    (half_pos hε) hη.1 q2
  refine ⟨min κ₁ κ₂, by positivity, fun S hS => ?_⟩
  have hb := (best_tendsto hf.toUnitH1).eventually_ge_atTop 1
  have v1 := u1 S (by
    filter_upwards [hS, hb] with n h hb
    exact ⟨h.1, h.2.trans (rpow_le_rpow_of_exponent_le hb (min_le_left _ _))⟩)
  have v2 := u2 S (by
    filter_upwards [hS, hb] with n h hb
    exact ⟨h.1, h.2.trans (rpow_le_rpow_of_exponent_le hb (min_le_right _ _))⟩)
  have w1 : Likely f fun n X => ¬ ∃ m ∈ S n, ε / 2 * unitScale f f' n <
      form 0 (mixWeights 1 0 lossWeights) (1 * 0) f m X - windowMean f' η n fun k =>
        form 0 (mixWeights 1 0 lossWeights) (1 * 0) f k X := by
    simpa only [Likely, not_not] using v1
  have w2 : Likely f fun n X => ¬ ∃ m ∈ S n, ε / 2 * unitScale f f' n <
      form 0 (mixWeights (-1) 0 lossWeights) (-1 * 0) f m X - windowMean f' η n fun k =>
        form 0 (mixWeights (-1) 0 lossWeights) (-1 * 0) f k X := by
    simpa only [Likely, not_not] using v2
  refine ((h1 η ⟨hη.1, q1⟩).and (w1.and w2)).mono (.of_forall fun n X ⟨x1, x2, x3⟩ m hm => ?_)
  simp only [form_mix, windowMean_mix] at x2 x3
  simp only [form, zero_mul, add_zero, one_mul] at x2 x3
  have y1 := not_lt.mp fun h => x2 ⟨m, hm, h⟩
  have y2 := not_lt.mp fun h => x3 ⟨m, hm, h⟩
  have := abs_le.mp x1
  rw [abs_le]
  constructor <;> linarith

end OracleCount.RegularSecond.Share
