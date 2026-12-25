module

public import TameBins.ProfileRhoWindow
public import TameBins.FiniteMain
import Mathlib.Tactic

/-!
# The functions `ρ` as limits

Two functions that obey the law of large numbers on the same windows are close to each other. So the
functions of `ErrorLawGoal` converge as the error tends to zero.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Rho
open Real (exp log)
open OracleCount (Bins)
open TameBins.Exhaust (seg)
open TameBins.Sparse (place Frame)

variable {n : ℕ} {f : ℝ → ℝ} {D : Set ℝ} {A B : (Fin n → ℝ) → Bins → Prop}

/-! ## Events for all near fits -/

/-- The probability that near fits without the property `A` exist for every tolerance. -/
def Fail (D : Set ℝ) (f : ℝ → ℝ) (n : ℕ) (A : (Fin n → ℝ) → Bins → Prop) : ℝ :=
  (samples f n).real {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P → A X P}

theorem samples_prob (hf : Density f) (n : ℕ) : IsProbabilityMeasure (samples f n) := by
  have := hf.tail
  rw [samples_eq_tail]; infer_instance

theorem fail_and (hf : Density f) :
    Fail D f n (fun X P => A X P ∧ B X P) ≤ Fail D f n A + Fail D f n B := by
  have := samples_prob hf n
  refine (measureReal_mono fun X hX => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
  obtain ⟨⟨a, a0, ha⟩, b, b0, hb⟩ := hc
  exact hX ⟨min a b, lt_min a0 b0, fun P hP =>
    ⟨ha P (hP.mono (min_le_left _ _)), hb P (hP.mono (min_le_right _ _))⟩⟩

theorem fail_mono (hf : Density f) (h : ∀ X P, A X P → B X P) : Fail D f n B ≤ Fail D f n A := by
  have := samples_prob hf n
  exact measureReal_mono fun X hX ⟨τ, h1, h2⟩ => hX ⟨τ, h1, fun P hP => h X P (h2 P hP)⟩

/-- An event that is not certain to fail has a sample and a fit. -/
theorem exists_fit (hf : Density f) (hD : IsDomain f D) (h : Fail D f n A < 1)
    {Q : (Fin n → ℝ) → Prop} (hQ : ∀ᵐ X ∂samples f n, Q X) : ∃ X P, A X P ∧ Q X := by
  have := samples_prob hf n
  by_contra! hc
  refine h.not_ge ?_
  have h1 : (univ : Set (Fin n → ℝ)) ≤ᵐ[samples f n]
      {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P → A X P} := by
    filter_upwards [hQ, Finite.ae_links hf hD n] with X h2 h3
    rintro - ⟨τ, h4, h5⟩
    obtain ⟨c, hc'⟩ := h3.1
    obtain ⟨P, hP, -⟩ := h3.2 c hc' τ h4
    exact hc X P (h5 P hP) h2
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h1)
  rwa [measure_univ, ENNReal.toReal_one] at h2

/-! ## Means over short intervals -/

variable {s a b c lam M ε η ε' M' η' : ℝ} {g g' : ℝ → ℝ} {k : ℕ}

theorem mul_int (h0 : 0 < a) (h1 : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun t => g t * t ^ (-(1 / s))) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le h1]
  exact hg.mul (continuousOn_id.rpow_const fun x hx => .inl (h0.trans_le hx.1).ne')

theorem le_avg (h0 : 0 < a) (h1 : a < b) (hg : ContinuousOn g (Icc a b))
    (h : ∀ x ∈ Icc a b, c ≤ g x) : c ≤ avg s a b g := by
  rw [avg, le_div_iff₀ (weight_pos h0 h1), ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on h1.le ((weight_int h0 h1.le).const_mul c)
    (mul_int h0 h1.le hg) fun x hx =>
      mul_le_mul_of_nonneg_right (h x hx) (Real.rpow_nonneg (h0.le.trans hx.1) _)

theorem avg_neg : avg s a b (fun x => -g x) = -avg s a b g := by
  simp only [avg, neg_mul, intervalIntegral.integral_neg, neg_div]

theorem avg_sub (h0 : 0 < a) (h1 : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hg' : ContinuousOn g' (Icc a b)) :
    avg s a b (fun x => g x - g' x) = avg s a b g - avg s a b g' := by
  simp only [avg, sub_mul]
  rw [intervalIntegral.integral_sub (mul_int h0 h1 hg) (mul_int h0 h1 hg'), sub_div]

/-- A bound for all means to the right of `lam` is a bound at `lam`. -/
theorem le_of_avg (h0 : 0 < lam) (h1 : lam < M) (hg : ContinuousOn g (Ico lam M))
    (h : ∀ b ∈ Ioo lam M, avg s lam b g ≤ c) : g lam ≤ c := by
  by_contra! hc
  obtain ⟨c', h2, h3⟩ := exists_between hc
  have h4 : ContinuousWithinAt g (Ici lam) lam :=
    (hg lam ⟨le_rfl, h1⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE h1)
  obtain ⟨u, hu, h5⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (h4 (lt_mem_nhds h3))
  have hu1 : lam < u := hu
  set b := min u ((lam + M) / 2)
  have h6 : lam < b := lt_min hu1 (by linarith)
  have h7 : b < M := (min_le_right _ _).trans_lt (by linarith)
  have h8 := le_avg (s := s) (c := c') h0 h6 (hg.mono fun x hx => ⟨hx.1, hx.2.trans_lt h7⟩)
    fun x hx => (h5 ⟨hx.1, hx.2.trans (min_le_left _ _)⟩ : c' < g x).le
  linarith [h b ⟨h6, h7⟩]

theorem ge_of_avg (h0 : 0 < lam) (h1 : lam < M) (hg : ContinuousOn g (Ico lam M))
    (h : ∀ b ∈ Ioo lam M, c ≤ avg s lam b g) : c ≤ g lam := by
  have := le_of_avg (s := s) (g := fun x => -g x) (c := -c) h0 h1 hg.neg fun b hb => by
    rw [avg_neg]; exact neg_le_neg (h b hb)
  linarith

/-! ## Functions that obey the law of large numbers -/

/-- `g` describes the number of bins with `k` observations up to the error `η`. -/
def Obeys (ε M η : ℝ) (k : ℕ) (g : ℝ → ℝ) : Prop :=
  ∀ f D z r₀ r₁ Y α β, Window f D ε M z r₀ r₁ Y α β → ∀ᶠ n in atTop,
    Fail D f n (fun X P => |(tallyAt f (r₀ n) (r₁ n) (Ioo (α n) (β n)) X P k : ℝ) -
      total g f n z (r₀ n) (r₁ n) (α n) (β n)| ≤ η * (β n - α n)) ≤ η

/-- Both functions are seen in the same windows. -/
theorem Obeys.avg_le (h : Obeys ε M η k g) (h' : Obeys ε' M' η' k g') (hη : η + η' < 1)
    (h0 : 0 < lam) (h1 : ε ≤ lam) (h2 : ε' ≤ lam) (hb : b ∈ Ioo lam (min M M')) :
    avg (5 / 4) lam b g - avg (5 / 4) lam b g' ≤ η + η' := by
  have hs : (1 : ℝ) < 5 / 4 := by norm_num
  have hs' : (5 / 4 : ℝ) < 3 / 2 := by norm_num
  have w1 := h _ _ _ _ _ _ _ _ (window_ex hs hs' h0 hb.1 hb.2 h1 (min_le_left _ _))
  have w2 := h' _ _ _ _ _ _ _ _ (window_ex hs hs' h0 hb.1 hb.2 h2 (min_le_right _ _))
  obtain ⟨n, w1, w2, hn, h3⟩ := (w1.and (w2.and (eventually_reach hs (min M M')))).exists
  have hd := density_ex hs
  obtain ⟨X, P, ⟨a1, a2⟩, -⟩ := exists_fit hd (isDomain_univ _)
    ((fail_and hd).trans_lt ((add_le_add w1 w2).trans_lt hη)) (Q := fun _ => True) (by simp)
  rw [total_avg hs hn h0 hb.1 hb.2 h3] at a1 a2
  have h4 := (far_bounds hs hn h0 hb.1 hb.2).2.1
  rw [abs_le] at a1 a2
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 h4)
  linarith [a1.1, a2.2]

theorem Obeys.close (h : Obeys ε M η k g) (h' : Obeys ε' M' η' k g') (hη : η + η' < 1)
    (hg : ContinuousOn g (Icc ε M)) (hg' : ContinuousOn g' (Icc ε' M'))
    (h0 : 0 < lam) (h1 : ε ≤ lam) (h2 : ε' ≤ lam) (h3 : lam < M) (h4 : lam < M') :
    |g lam - g' lam| ≤ η + η' := by
  have c1 : ContinuousOn g (Ico lam (min M M')) :=
    hg.mono fun x hx => ⟨h1.trans hx.1, (hx.2.trans_le (min_le_left _ _)).le⟩
  have c2 : ContinuousOn g' (Ico lam (min M M')) :=
    hg'.mono fun x hx => ⟨h2.trans hx.1, (hx.2.trans_le (min_le_right _ _)).le⟩
  have h5 : lam < min M M' := lt_min h3 h4
  have cm : ∀ b ∈ Ioo lam (min M M'), Icc lam b ⊆ Ico lam (min M M') := fun b hb x hx =>
    ⟨hx.1, hx.2.trans_lt hb.2⟩
  have k1 : g lam - g' lam ≤ η + η' := le_of_avg (s := 5 / 4) (g := fun x => g x - g' x) h0 h5
    (c1.sub c2) fun b hb => by
      rw [avg_sub h0 hb.1.le (c1.mono (cm b hb)) (c2.mono (cm b hb))]
      exact h.avg_le h' hη h0 h1 h2 hb
  have k2 : g' lam - g lam ≤ η + η' := le_of_avg (s := 5 / 4) (g := fun x => g' x - g x) h0 h5
    (c2.sub c1) fun b hb => by
      rw [avg_sub h0 hb.1.le (c2.mono (cm b hb)) (c1.mono (cm b hb)), add_comm]
      exact h'.avg_le h (by linarith) h0 h2 h1 (by rwa [min_comm])
  exact abs_le.2 ⟨by linarith, k1⟩

/-- Close to `ρ` on each compact set there are functions as in `ErrorLawGoal`, with small error. -/
def Approx (ρ : ℕ → ℝ → ℝ) : Prop := ∀ a b η : ℝ, 0 < a → a ≤ b → 0 < η →
  ∃ e : ℕ → ℝ → ℝ, (∀ k, ContinuousOn (e k) (Icc a b)) ∧
    (∀ k, ∀ lam ∈ Icc a b, 0 ≤ e k lam ∧ e k lam ≤ 1) ∧
    (∀ K : ℕ, ∀ lam ∈ Icc a b, |e 0 lam - ∑ k ∈ Finset.range K, e (k + 1) lam| ≤ 1 / (K + 1)) ∧
    (∀ k, ∀ lam ∈ Icc a b, |e k lam - ρ k lam| ≤ η) ∧ ∀ k, Obeys a b η k (e k)

/-- Windows are monotone in the bounds. -/
theorem window_mono {z : ℝ} {r₀ : ℕ → ℝ} {r₁ : ℕ → EReal} {Y α β : ℕ → ℝ}
    (h : Window f D ε M z r₀ r₁ Y α β) (h1 : ε' ≤ ε) (h2 : M ≤ M') :
    Window f D ε' M' z r₀ r₁ Y α β :=
  { h with
    frame := h.frame.mono fun _ g => { g with small := fun x hx => (g.small x hx).trans h2 }
    low := h.low.mono fun _ g x hx => h1.trans (g x hx) }

/-- **The limit exists.** -/
theorem exists_rho (h : ErrorLawGoal) : ∃ ρ, Approx ρ := by
  have hp : ∀ j : ℕ, (0 : ℝ) < 1 / (j + 1) ∧ (1 : ℝ) / (j + 1) ≤ j + 2 ∧ (0 : ℝ) < 1 / (j + 3) := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : (1 : ℝ) / (j + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    exact ⟨by positivity, by linarith, by positivity⟩
  choose e e1 e2 e3 e4 using fun j : ℕ =>
    h (1 / (j + 1)) (j + 2) (1 / (j + 3)) (hp j).1 (hp j).2.1 (hp j).2.2
  have e4 : ∀ (j k : ℕ), Obeys (1 / (j + 1)) (j + 2) (1 / (j + 3)) k (e j k) :=
    fun j k f D z r₀ r₁ Y α β hw => e4 j f D z r₀ r₁ Y α β hw k
  have key : ∀ (i j k : ℕ) (lam : ℝ), i ≤ j → 1 / (i + 1 : ℝ) ≤ lam → lam < i + 2 →
      |e i k lam - e j k lam| ≤ 1 / (i + 3) + 1 / (j + 3) := by
    intro i j k lam hij h1 h2
    have hij : (i : ℝ) ≤ j := by exact_mod_cast hij
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    refine (e4 i k).close (e4 j k) ?_ (e1 i k) (e1 j k) ((hp i).1.trans_le h1) h1
      ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans h1) h2 (by linarith)
    have a1 : 1 / (i + 3 : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have a2 : 1 / (j + 3 : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have h0 : Tendsto (fun j : ℕ => 1 / (j + 3 : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (3 : ℝ)))
    exact this.inv_tendsto_atTop.congr fun j => by simp
  have late : ∀ a b : ℝ, 0 < a → ∀ᶠ j : ℕ in atTop, 1 / (j + 1 : ℝ) ≤ a ∧ b < j + 2 := by
    intro a b ha
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / a),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop b] with j h1 h2
    refine ⟨?_, by linarith⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ ha] at h1
    nlinarith
  have cau : ∀ k (lam : ℝ), 0 < lam → CauchySeq fun j => e j k lam := by
    intro k lam hl
    refine Metric.cauchySeq_iff'.2 fun δ hδ => ?_
    obtain ⟨N, h1, h2⟩ := ((late lam lam hl).and
      (h0.eventually (gt_mem_nhds (half_pos hδ)))).exists
    refine ⟨N, fun j hj => ?_⟩
    have h3 := key N j k lam hj h1.1 h1.2
    have h4 : 1 / (j + 3 : ℝ) ≤ 1 / (N + 3) :=
      one_div_le_one_div_of_le (by positivity) (by simpa using Nat.cast_le (α := ℝ).2 hj)
    rw [Real.dist_eq, abs_sub_comm]
    linarith
  refine ⟨fun k lam => limUnder atTop fun j => e j k lam, fun a b η ha hab hη => ?_⟩
  obtain ⟨j, h1, h2⟩ := ((late a b ha).and (h0.eventually (gt_mem_nhds hη))).exists
  have hsub : Icc a b ⊆ Icc (1 / (j + 1 : ℝ)) (j + 2) := Icc_subset_Icc h1.1 h1.2.le
  refine ⟨e j, fun k => (e1 j k).mono hsub, fun k lam hl => e2 j k lam (hsub hl),
    fun K lam hl => e3 j K lam (hsub hl), fun k lam hl => ?_, fun k f D z r₀ r₁ Y α β hw => ?_⟩
  · have h3 := (cau k lam (ha.trans_le hl.1)).tendsto_limUnder
    have h4 : Tendsto (fun i : ℕ => |e j k lam - e i k lam|) atTop _ := (h3.const_sub _).abs
    have h5 := h0.const_add (1 / (j + 3 : ℝ))
    rw [add_zero] at h5
    refine (le_of_tendsto_of_tendsto h4 h5 ?_).trans h2.le
    filter_upwards [eventually_ge_atTop j] with i hi
    exact key j i k lam hi (h1.1.trans hl.1) (hl.2.trans_lt h1.2)
  · have hw' := window_mono hw h1.1 h1.2.le
    filter_upwards [e4 j k f D z r₀ r₁ Y α β hw', hw.long.eventually_ge_atTop 0] with n h3 h4
    refine (fail_mono hw'.frame.exists.choose_spec.density fun X P h5 => h5.trans ?_).trans
      (h3.trans h2.le)
    gcongr

end TameBins.Profile.Rho
