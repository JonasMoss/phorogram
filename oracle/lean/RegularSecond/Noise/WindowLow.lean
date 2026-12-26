module

public import RegularSecond.Noise.WinCommon

/-! # The maximum over the smaller window, lower half

A subfamily with growing distances has nearly uncorrelated members. If the limit variance is small,
the single number of bins ⌈m₀⌉ suffices. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {f f' : ℝ → ℝ} {K : ℕ} {a : ℕ → ℝ} {v : ℝ}

/-- Numbers of bins in the smaller window with distances at least $\lfloor m_0^\eta\rfloor$. -/
def spaced (f' : ℝ → ℝ) (η : ℝ) (n i : ℕ) : ℕ :=
  ⌈bestCount f' n - bestCount f' n ^ (3/4 - η)⌉₊ + i * ⌊bestCount f' n ^ η⌋₊
def spacedCard (f' : ℝ → ℝ) (η : ℝ) (n : ℕ) : ℕ := ⌊bestCount f' n ^ (3/4 - 2 * η)⌋₊

theorem spaced_mem (hf : UnitH1 f f') {η : ℝ} (h0 : 0 < η) (h1 : η < 1/8) :
    ∀ᶠ n : ℕ in atTop, ∀ i < spacedCard f' η n,
      spaced f' η n i ∈ window f' (-η) n ∧ spaced f' η n i ∈ window f' η n := by
  filter_upwards [(best_tendsto hf).eventually_ge_atTop 1] with n hb i hi
  unfold spaced spacedCard at *
  set b := bestCount f' n
  have hb0 : 0 < b := by linarith
  set w := b ^ (3/4 - η)
  have hw1 : 1 ≤ w := one_le_rpow hb (by linarith)
  have hwb : w ≤ b := by
    calc w ≤ b ^ (1:ℝ) := rpow_le_rpow_of_exponent_le hb (by linarith)
      _ = b := rpow_one b
  have hww : w ≤ b ^ (3/4 + η) := rpow_le_rpow_of_exponent_le hb (by linarith)
  have c1 := Nat.ceil_lt_add_one (show 0 ≤ b - w by linarith)
  have c2 := Nat.le_ceil (b - w)
  have c3 : (i:ℝ) * ⌊b ^ η⌋₊ ≤ w := by
    have d1 : (i:ℝ) ≤ b ^ (3/4 - 2 * η) :=
      (by exact_mod_cast hi.le : (i:ℝ) ≤ ⌊b ^ (3/4 - 2 * η)⌋₊).trans (Nat.floor_le (by positivity))
    have d2 := Nat.floor_le (show 0 ≤ b ^ η by positivity)
    calc _ ≤ b ^ (3/4 - 2 * η) * b ^ η := by gcongr
      _ = w := by rw [← rpow_add hb0]; congr 1; ring
  have c4 : ((⌈b - w⌉₊ + i * ⌊b ^ η⌋₊ : ℕ) : ℝ) ≤ b + w := by push_cast; linarith
  have c5 : b - w ≤ ((⌈b - w⌉₊ + i * ⌊b ^ η⌋₊ : ℕ) : ℝ) := by
    push_cast; linarith [(by positivity : (0:ℝ) ≤ (i:ℝ) * ⌊b ^ η⌋₊)]
  constructor <;> rw [window, Finset.mem_Icc]
  · rw [← sub_eq_add_neg]
    exact ⟨Nat.ceil_le.mpr c5, Nat.le_floor c4⟩
  · exact ⟨Nat.ceil_le.mpr (by linarith), Nat.le_floor (by linarith)⟩

theorem spaced_dist {η : ℝ} {n i j : ℕ} (hij : i ≠ j) :
    (⌊bestCount f' n ^ η⌋₊ : ℝ) ≤ |(spaced f' η n i : ℝ) - spaced f' η n j| := by
  have e : (spaced f' η n i : ℝ) - spaced f' η n j = ((i:ℝ) - j) * ⌊bestCount f' n ^ η⌋₊ := by
    unfold spaced; push_cast; ring
  rw [e, abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ ⌊bestCount f' n ^ η⌋₊)]
  refine le_mul_of_one_le_left (Nat.cast_nonneg _) ?_
  have : (1:ℤ) ≤ |(i:ℤ) - j| := Int.one_le_abs (by omega)
  exact_mod_cast this

/-- The case of a small limit variance. -/
theorem window_low_small (hf : UnitH1 f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hσ : formSize f f' K a v ≤ ε / 2) {η : ℝ} (hη : η ∈ Ioo (0:ℝ) (1/4)) :
    Tendsto (fun n : ℕ => sampleLaw f n
      {X | ∀ m ∈ window f' (-η) n, form K a v f m X - windowMean f' η n (fun k => form K a v f k X) <
        (formSize f f' K a v - ε) * unitScale f f' n}) atTop (𝓝 0) := by
  have h1 := pointSmall hf ha v (ε / 4) (by positivity)
  have h2 := avg_small hf ha v (window_half hf hη.2 (by linarith [hη.1])) (ε := ε / 4) (by positivity)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [window_near hf (η := -η) (by linarith [hη.1]) (by linarith [hη.2]) 0,
    log_le_scale hf 0 one_pos] with n ⟨_, _, _, hc⟩ hpos
  have hγ : 0 ≤ unitScale f f' n := by
    rw [one_mul, pow_zero] at hpos; exact (by positivity : (0:ℝ) ≤ 1 / n).trans hpos
  refine (measure_mono fun X hX => ?_).trans (measure_union_le _ _)
  have h4 := hX _ hc
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hn
  have h5 := (abs_le.mp hn.1).1
  have h6 := (abs_le.mp hn.2).2
  have h7 : windowMean f' η n (fun k => form K a v f k X) =
    (∑ m ∈ window f' η n, form K a v f m X) / (window f' η n).card := rfl
  have h8 := mul_le_mul_of_nonneg_right hσ hγ
  rw [h7] at h4
  linarith

theorem windowLower (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) :
    WindowLower f f' K a v := by
  intro ε hε
  have hl := l2_pos hf.toUnitH1
  have hbt := best_tendsto hf.toUnitH1
  rcases le_or_gt (formSize f f' K a v) (ε / 2) with hsmall | hσε
  · exact ⟨1/4, by norm_num, fun η hη => window_low_small hf.toUnitH1 ha v hε hsmall hη⟩
  set σ := formSize f f' K a v
  have hσ : 0 < σ := by linarith
  set x := ε / (4 * σ)
  have hx : 0 < x := by positivity
  have hx1 : x < 1/2 := by simp only [x]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hxσ : x * σ = ε / 4 := by simp only [x]; field_simp
  refine ⟨min (x / 4) (1/8), by positivity, fun η hη => ?_⟩
  have hη0 := hη.1
  have hη1 : η < x / 4 := hη.2.trans_le (min_le_left _ _)
  have hη2 : η < 1/8 := hη.2.trans_le (min_le_right _ _)
  have h14 : η < 1/4 := by linarith
  have h34 : -(3/4) < η := by linarith
  -- only the spaced members matter
  let S (n : ℕ) (c : ℝ) : Set (ℕ → ℝ) := {z | ∀ i < spacedCard f' η n,
    spaced f' η n i ∈ window f' η n → z (spaced f' η n i) < c * unitScale f f' n}
  have hSm (n c) : MeasurableSet (S n c) := by
    have : S n c = ⋂ i : ℕ, ⋂ (_ : i < spacedCard f' η n), ⋂ (_ : spaced f' η n i ∈ window f' η n),
        {z | z (spaced f' η n i) < c * unitScale f f' n} := by ext; simp [S]
    rw [this]
    exact .iInter fun i => .iInter fun _ => .iInter fun _ =>
      measurableSet_lt (measurable_pi_apply _) measurable_const
  obtain ⟨M, hM, htr⟩ := window_transfer hf.toUnitH1 ha v h14 h34 (half_pos hε)
  have key := htr (fun n => S n (σ - ε)) (fun n => S n (σ - ε / 2)) (fun n => hSm n _)
    (fun n => hSm n _) (fun n y z h h1 i hi hm => by
      have := h1 i hi hm
      linarith [(abs_le.mp (h _ hm)).1]) ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds key
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [spaced_mem hf.toUnitH1 hη0 hη2] with n hmem
    exact measure_mono fun X hX i hi _ => hX _ (hmem i hi).1
  -- the Gaussian model
  set τ := √(2/3) * l2 f * σ
  have hτ : 0 < τ := by positivity
  have hτ2 : tau2 f f' K a v = τ ^ 2 := by
    simp only [τ]; rw [mul_pow, mul_pow, sq_sqrt (by norm_num)]; rfl
  obtain ⟨q, hq, hfacts⟩ := cA_facts hf.toUnitH1 ha h14 h34
  let t (n : ℕ) : ℝ := τ⁻¹ / √(bestCount f' n / (n:ℝ) ^ 2)
  have ht2 {n : ℕ} (hV : 0 < bestCount f' n / (n:ℝ) ^ 2) (y : ℝ) :
      t n * t n * y = y / (τ ^ 2 * (bestCount f' n / (n:ℝ) ^ 2)) := by
    simp only [t]
    rw [div_mul_div_comm, mul_self_sqrt hV.le]; field_simp
  have hpow := (tendsto_rpow_atTop (show 0 < 3/4 - 3 * η by linarith)).comp hbt
  have hcard : ∀ᶠ n : ℕ in atTop, bestCount f' n ^ (3/4 - 3 * η) ≤ spacedCard f' η n := by
    filter_upwards [hpow.eventually_ge_atTop 1, hbt.eventually_ge_atTop 1,
      ((tendsto_rpow_atTop hη0).comp hbt).eventually_ge_atTop 2] with n h1 hb h2
    simp only [Function.comp] at h1 h2
    have h3 : bestCount f' n ^ (3/4 - 2 * η) =
        bestCount f' n ^ (3/4 - 3 * η) * bestCount f' n ^ η := by
      rw [← rpow_add (by linarith)]; congr 1; ring
    have h4 := Nat.lt_floor_add_one (bestCount f' n ^ (3/4 - 2 * η))
    unfold spacedCard
    nlinarith
  have hcard_top : Tendsto (fun n => (spacedCard f' η n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' _ hcard hpow
  have hmax := maxima_lower_tendsto (l := atTop) (κ := fun n => Fin (M n))
    (ι := fun n => Fin (spacedCard f' η n))
    (A := fun n i => t n • cA f' η K a f n (M n) (spaced f' η n i))
    (b := fun n i => t n • cB f' η v f n (M n) (spaced f' η n i))
    (q := fun n => t n * (q / n)) (c := 1/4) (by norm_num)
    (by simpa only [Fintype.card_fin] using hcard_top)
    (by
      filter_upwards [hfacts, hM, spaced_mem hf.toUnitH1 hη0 hη2] with n h ⟨h1, _, h3⟩ hmem i
      rw [Matrix.IsSymm, Matrix.transpose_smul, (h (M n) h1 h3 _ (hmem i i.2).2).1])
    (by
      filter_upwards [hfacts, hM, spaced_mem hf.toUnitH1 hη0 hη2, scale_pos hf.toUnitH1] with n h ⟨h1, _, h3⟩ hmem hV i
      have := Maxima.opBound_smul (h (M n) h1 h3 _ (hmem i i.2).2).2 (t n)
      rwa [abs_of_pos (show 0 < t n from div_pos (inv_pos.mpr hτ) (sqrt_pos.mpr hV))] at this)
    (by
      filter_upwards [op_scaled hf.toUnitH1 (q := q) (inv_pos.mpr hτ), hbt.eventually_ge_atTop 1,
        hcard_top.eventually_ge_atTop 1] with n h hb hc
      refine h.trans (rpow_le_rpow_of_nonpos ?_ ?_ (by norm_num))
      · rw [Fintype.card_fin]; linarith
      rw [Fintype.card_fin]
      have h1 : (spacedCard f' η n : ℝ) ≤ bestCount f' n ^ (3/4 - 2 * η) :=
        Nat.floor_le (by positivity)
      have h2 : bestCount f' n ^ (3/4 - 2 * η) ≤ bestCount f' n ^ (1:ℝ) :=
        rpow_le_rpow_of_exponent_le hb (by linarith)
      rw [rpow_one] at h2
      linarith)
    (fun δ hδ => by
      obtain ⟨T, hT⟩ := window_cov hf ha v h14 h34 (show 0 < δ * τ ^ 2 by positivity)
      filter_upwards [hT, hM, scale_pos hf.toUnitH1, spaced_mem hf.toUnitH1 hη0 hη2] with n h ⟨h1, h2, h3⟩ hV hmem i
      have h4 := h (M n) h1 h2 h3 _ (hmem i i.2).2 _ (hmem i i.2).2 (.inl rfl)
      rw [ite_eq_left rfl, hτ2] at h4
      have hp : 0 < τ ^ 2 * (bestCount f' n / (n:ℝ) ^ 2) := by positivity
      rw [gVar, Maxima.gCov_smul, ht2 hV, div_sub_one hp.ne', abs_div, abs_of_pos hp,
        div_le_iff₀ hp, ← mul_assoc]
      exact h4)
    (fun δ hδ => by
      obtain ⟨T, hT⟩ := window_cov hf ha v h14 h34 (show 0 < δ * τ ^ 2 by positivity)
      filter_upwards [hT, hM, scale_pos hf.toUnitH1, spaced_mem hf.toUnitH1 hη0 hη2,
        ((tendsto_rpow_atTop hη0).comp hbt).eventually_ge_atTop T,
        ((tendsto_rpow_atTop hη0).comp hbt).eventually_ge_atTop (1:ℕ)]
        with n h ⟨h1, h2, h3⟩ hV hmem hTn hTn1 i j hij
      have hij' : (i:ℕ) ≠ j := fun h => hij (Fin.ext h)
      have hd : (T:ℝ) ≤ |(spaced f' η n i : ℝ) - spaced f' η n j| :=
        (Nat.cast_le.mpr (Nat.le_floor hTn)).trans (spaced_dist hij')
      have hd1 : ((1:ℕ):ℝ) ≤ |(spaced f' η n i : ℝ) - spaced f' η n j| :=
        (Nat.cast_le.mpr (Nat.le_floor hTn1)).trans (spaced_dist hij')
      have hne : spaced f' η n i ≠ spaced f' η n j := fun e => by
        rw [e, sub_self, abs_zero, Nat.cast_one] at hd1
        linarith
      have h4 := h (M n) h1 h2 h3 _ (hmem i i.2).2 _ (hmem j j.2).2 (.inr hd)
      rw [ite_eq_right hne, zero_mul, sub_zero] at h4
      have hp : 0 < τ ^ 2 * (bestCount f' n / (n:ℝ) ^ 2) := by positivity
      rw [Maxima.gCov_smul, ht2 hV, div_le_iff₀ hp, ← mul_assoc]
      exact (le_abs_self _).trans h4)
    (ε := x) hx
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hmax
  filter_upwards [hcard, hbt.eventually_ge_atTop (exp 1), scale_pos hf.toUnitH1, window_half hf.toUnitH1 h14 h34,
    near_menu hf.toUnitH1, spaced_mem hf.toUnitH1 hη0 hη2] with n hc hbe hV ⟨_, hhalf⟩ hmenu hmem
  refine measureReal_mono fun w hw i => ?_
  have h1 := hw i i.2 (hmem i i.2).2
  rw [cen_gFam (fun k hk => hmenu k (hhalf k hk)) (hmem i i.2).2] at h1
  rw [Maxima.gForm_smul, Fintype.card_fin]
  set b := bestCount f' n
  have hb0 : 0 < b := (exp_pos 1).trans_le hbe
  have hb1 : 1 ≤ log b := by rwa [le_log_iff_exp_le hb0]
  have hs : 0 < √(b / (n:ℝ) ^ 2) := sqrt_pos.mpr hV
  have hlevel : √(3/2) * (1 - x) * √(log b) ≤ gLevel (spacedCard f' η n) := by
    rw [gLevel]
    refine le_trans (le_of_eq ?_)
      (sqrt_le_sqrt (show 3/2 * (1 - x) ^ 2 * log b ≤ 2 * log (spacedCard f' η n) from ?_))
    · rw [sqrt_mul (by positivity), sqrt_mul (by norm_num), sqrt_sq (by linarith)]
    · have e := log_le_log (by positivity) hc
      rw [log_rpow hb0] at e
      have : 3/2 * (1 - x) ^ 2 ≤ 2 * (3/4 - 3 * η) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this (zero_le_one.trans hb1)]
  have hrt : √(2/3 : ℝ) * √(3/2) = 1 := by rw [← sqrt_mul (by norm_num)]; norm_num
  have hfin : (σ - ε / 2) * (l2 f * √(log b)) ≤ τ * ((1 - x) * gLevel (spacedCard f' η n)) := by
    calc _ ≤ ((1 - x) ^ 2 * σ) * (l2 f * √(log b)) := by
          gcongr
          nlinarith [mul_nonneg (sq_nonneg x) hσ.le]
      _ = (√(2/3) * √(3/2)) * ((1 - x) ^ 2 * σ) * (l2 f * √(log b)) := by rw [hrt, one_mul]
      _ = τ * ((1 - x) * (√(3/2) * (1 - x) * √(log b))) := by simp only [τ]; ring
      _ ≤ _ := by gcongr; linarith
  simp only [t]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hs, inv_mul_lt_iff₀ hτ, ← mul_assoc]
  refine h1.trans_le ?_
  rw [unitScale_eq hf.toUnitH1]
  calc _ = (σ - ε / 2) * (l2 f * √(log b)) * √(b / (n:ℝ) ^ 2) := by ring
    _ ≤ _ := by gcongr

end OracleCount.RegularSecond.Noise
