module

public import Count.Dyadic
public import Count.Oscillation

/-!
# One oscillation event for every dyadic time window

The per-window estimate bounds the excess over the left endpoint.
Paying 2d in the exponent at depth d leaves a summable geometric series
even after the union over the 2^d cells. No independence is needed.
-/

open MeasureTheory ProbabilityTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.Dyadic

variable {Ω : Type*} [MeasurableSpace Ω]

def WindowTail (P : Measure Ω) (Z : Ω → ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ d k : ℕ, k < 2^d → ∀ x : ℝ, 0 < x →
    P.real {ω | ∃ t ∈ Icc (left d k) (right d k),
      boundary ε (width d) x < |Z ω t - Z ω (left d k)|} ≤ 2 * exp (-x)

def WindowControl (z : ℝ → ℝ) (ε y : ℝ) : Prop :=
  ∀ d k : ℕ, k < 2^d → ∀ t ∈ Icc (left d k) (right d k),
    |z t - z (left d k)| ≤ boundary ε (width d) (y + (d:ℝ)*2)

variable {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ → ℝ}
    {z : ℝ → ℝ} {ε y L R : ℝ} {j d k : ℕ}

/-- A measurable event, including when the original bad events are given
only in terms of their outer probabilities. -/
theorem window_event (h : WindowTail P Z ε) (hy : 1 ≤ y) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 4 * exp (-y) ∧
      ∀ ω ∈ G, WindowControl (Z ω) ε y := by
  let E (d k : ℕ) := {ω | ∃ t ∈ Icc (left d k) (right d k),
    boundary ε (width d) (y + (d:ℝ)*2) < |Z ω t - Z ω (left d k)|}
  let F (d : ℕ) := ⋃ k ∈ Finset.range (2^d), E d k
  have hhalf : exp (-1) ≤ (1/2:ℝ) := by
    rw [exp_neg, ← one_div, one_div_le_one_div (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (1:ℝ)]
  have hq : 2 * exp (-2) ≤ (1/2:ℝ) := by
    rw [show (-2:ℝ) = -1 + -1 by norm_num, exp_add]
    nlinarith [exp_pos (-1)]
  have hd (d : ℕ) : P.real (F d) ≤ 2 * exp (-y) * (1/2:ℝ)^d := by
    apply le_trans (measureReal_biUnion_finset_le _ _)
    have hp : 0 < y := zero_lt_one.trans_le hy
    refine le_trans (Finset.sum_le_sum (fun k hk =>
      h d k (Finset.mem_range.mp hk) (y+(d:ℝ)*2) (by positivity))) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      neg_add, ← mul_neg, exp_add, exp_natCast_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hq d) (show 0 ≤ 2 * exp (-y) by positivity))
    rw [mul_pow]
    exact le_of_eq (by ring)
  refine ⟨(toMeasurable P (⋃ d, F d))ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [compl_compl, measureReal_def, measure_toMeasurable]
    have hs := (hasSum_geometric_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).mul_left (2 * exp (-y))
    have he := hs.tsum_eq
    have ht : ∑' d : ℕ, 2 * exp (-y) * (1/2:ℝ)^d = 4 * exp (-y) := by
      rw [he]
      ring
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    rw [← ht, ENNReal.ofReal_tsum_of_nonneg (fun d => by positivity) hs.summable]
    exact (measure_iUnion_le _).trans (tsum_le_tsum fun d =>
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (by positivity)).mpr (hd d))
  · intro ω hω d k hk t ht
    exact le_of_not_gt fun hgt => hω (subset_toMeasurable _ _ (mem_iUnion.mpr
      ⟨d, mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, t, ht, hgt⟩⟩))

private lemma window_boundary (hy : 1 ≤ y) (hR : 1 ≤ R) (he : ε ≤ R * √(width d)) :
    boundary ε (width d) (y + (d:ℝ)*2) ≤ 4 * R * y * ((d:ℝ)+1) * √(width d) := by
  let p := y*((d:ℝ)+1)
  let x := y+(d:ℝ)*2
  have hw := width_pos d
  have hp : 1 ≤ p := one_le_mul_of_one_le_of_one_le hy
    (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hx : x ≤ 2*p := by
    unfold p x
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hxp : 0 ≤ x := by unfold x; positivity
  have hsq : √(2*width d*x) ≤ 2*p*√(width d) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt hw.le]
    have hs : x ≤ 2 * p^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hs hw.le]
  have h₁ := hsq.trans (le_mul_of_one_le_left (by positivity) hR)
  have h₂ := mul_le_mul he hx hxp (by positivity)
  unfold boundary
  unfold x p at h₁ h₂
  linarith only [h₁, h₂,
    show 0 ≤ R * (2 * (y * ((d:ℝ)+1)) * √(width d)) by positivity]

theorem WindowControl.oscillation (h : WindowControl z ε y) (hy : 1 ≤ y)
    (hR : 1 ≤ R) (he : ε ≤ R * √(width d)) (hk : k < 2^d)
    {s t : ℝ} (hs : s ∈ Icc (left d k) (right d k)) (ht : t ∈ Icc (left d k) (right d k)) :
    |z s - z t| ≤ 8 * R * y * ((d:ℝ)+1) * √(width d) := by
  have h₁ := (h d k hk s hs).trans (window_boundary hy hR he)
  have h₂ := (h d k hk t ht).trans (window_boundary hy hR he)
  rw [abs_sub_comm] at h₂
  linarith only [abs_sub_le (z s) (z (left d k)) (z t), h₁, h₂]

theorem WindowControl.at_scale (h : WindowControl z ε y) (hy : 1 ≤ y)
    (hL : 1 ≤ L) (he : ε ≤ L * width j) (hd : d < 2*j+5) (hk : k < 2^d)
    {s t : ℝ} (hs : s ∈ Icc (left d k) (right d k)) (ht : t ∈ Icc (left d k) (right d k)) :
    |z s - z t| ≤ 240 * L * y * ((j:ℝ)+1) * √(width d) := by
  have hw := width_pos d
  have ha : width j ≤ 6 * √(width d) := by
    have hsq := width_anti hd
    rw [width_depth] at hsq
    have hsq' : width j ^ 2 ≤ (6 * √(width d)) ^ 2 := by
      rw [mul_pow, sq_sqrt hw.le]
      linarith
    nlinarith [sqrt_nonneg (width d)]
  have hε : ε ≤ 6 * L * √(width d) := he.trans
    ((mul_le_mul_of_nonneg_left ha (zero_le_one.trans hL)).trans_eq (by ring))
  apply le_trans (h.oscillation hy (by linarith : 1 ≤ 6*L) hε hk hs ht)
  have hdepth : (d:ℝ) + 1 ≤ 5 * ((j:ℝ) + 1) := by
    exact_mod_cast (show d + 1 ≤ 5 * (j+1) by omega)
  linarith only [mul_le_mul_of_nonneg_left hdepth
    (show 0 ≤ L * y * √(width d) by positivity)]

theorem WindowControl.global (h : WindowControl z ε y) (hy : 1 ≤ y)
    (he : ε ≤ 1) (hz : z 0 = 0) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    |z s| ≤ 8 * y := by
  have he' : ε ≤ 1 * √(width 0) := by simpa [width]
  have h₁ : s ∈ Icc (left 0 0) (right 0 0) := by simpa [left, right, width]
  have h₂ : (0:ℝ) ∈ Icc (left 0 0) (right 0 0) := by simp [left, right, width]
  simpa [hz, width] using h.oscillation hy le_rfl he' (by decide) h₁ h₂

/-- Independent Poisson increments on equal subintervals of one window.
The count process N is parametrized by the fraction of window time elapsed.
The last field identifies the actual path used to define the event. -/
structure WindowLaw (P : Measure Ω) (Z : Ω → ℝ → ℝ) (ε : ℝ) (d k : ℕ)
    (X : ℕ → ℕ → Ω → ℕ) (N : Ω → ℝ → ℝ) : Prop where
  measurable : ∀ n i, i < n → Measurable (X n i)
  law : ∀ n i, i < n → P.map (X n i) = poissonMeasure (windowRate ε (width d) n i)
  indep : ∀ n, iIndepFun (fun i : Fin n => X n i.val) P
  path : ∀ᵐ ω ∂P, N ω 0 = 0 ∧ MonotoneOn (N ω) (Icc (0:ℝ) 1) ∧
    ∀ n i, i < n → (X n i ω : ℝ) = N ω (((i + 1 : ℕ) : ℝ) / n) - N ω ((i:ℝ)/n)
  identifies : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0:ℝ) 1,
    Z ω (left d k + width d * t) - Z ω (left d k) = ε * N ω t - width d * t / ε

/-- A separate realization of the count process is enough on each window.
The window index itself is kept deterministic up to the union bound. -/
theorem WindowTail.of_laws (he : 0 < ε)
    (h : ∀ d k : ℕ, k < 2^d → ∃ X N, WindowLaw P Z ε d k X N) : WindowTail P Z ε := by
  intro d k hk x hx
  obtain ⟨X, N, hN⟩ := h d k hk
  have hw := width_pos d
  have hb := poisson_window_oscillation he hw hx hN.measurable hN.law hN.indep hN.path
  apply le_trans _ hb
  rw [measureReal_def, measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [hN.identifies] with ω hω
  rintro ⟨s, hs, hgt⟩
  let t := (s - left d k) / width d
  have ht : t ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hs.1) hw.le, (div_le_one hw).mpr ?_⟩
    linarith only [hs.2, right_sub_left d k]
  have eq : left d k + width d * t = s := by
    unfold t
    rw [mul_div_cancel₀ _ hw.ne']
    ring
  refine ⟨t, ht, ?_⟩
  rw [← hω t ht, eq]
  exact hgt

end OracleCount.Dyadic
