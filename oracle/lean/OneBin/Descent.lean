import Mathlib

/-! # Errors that are small on short bins stay small on long ones

A bin [a,a+w] of length L = r w is cut once at a random place, and a functional Φ of bins grows by at
most D L^(3/4) in the mean when the two pieces take the place of the bin. If Φ is at most ε L/2 for all
bins with A₀ ≤ L ≤ A₁, it is at most ε L for all bins with L ≥ A₀. Here A₁ does not depend on r.

The proof compares Φ with ε L - K L^(7/8). A cut lowers this by a multiple of L^(7/8) in the mean,
which pays for the error. See oracle/notes/random-candidates-monotone.md, section 7. -/

open MeasureTheory Set Filter
noncomputable section
namespace OracleCount.RandomCuts.OneBin

/-- The law of the place of a cut: no place has density above m+1. -/
structure CutLaw (m : ℕ) (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  inside : ∀ᵐ p ∂μ, p ∈ Ioo (0:ℝ) 1
  le : ∀ S, MeasurableSet S → μ.real S ≤ (m+1) * volume.real (S ∩ Ioo 0 1)

/-- Φ of a bin is at most the mean of Φ over the two pieces, plus E. The mean is stated through upper
bounds ψ, so that Φ need not be measurable. -/
def Falls (Φ : ℝ → ℝ → ℝ) (μ : Measure ℝ) (a w E : ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, Measurable ψ → (∃ B, ∀ p, |ψ p| ≤ B) →
    (∀ p ∈ Ioo (0:ℝ) 1, Φ a (p*w) + Φ (a+p*w) ((1-p)*w) ≤ ψ p) → Φ a w ≤ ∫ p, ψ p ∂μ + E

/-- [a,a+w] is a bin in [0,1]. -/
def Bin (a w : ℝ) : Prop := 0 ≤ a ∧ 0 < w ∧ a + w ≤ 1

theorem Bin.left {a w p : ℝ} (h : Bin a w) (hp : p ∈ Ioo (0:ℝ) 1) : Bin a (p*w) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, mul_pos hp.1 h2, by nlinarith [hp.2]⟩

theorem Bin.right {a w p : ℝ} (h : Bin a w) (hp : p ∈ Ioo (0:ℝ) 1) : Bin (a+p*w) ((1-p)*w) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by nlinarith [hp.1], mul_pos (sub_pos.mpr hp.2) h2, by nlinarith⟩

variable {m : ℕ} {μ : Measure ℝ}

theorem CutLaw.edge (h : CutLaw m μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real (Iio t) ≤ (m+1)*t ∧ μ.real (Ioi (1-t)) ≤ (m+1)*t := by
  constructor
  · refine (h.le _ measurableSet_Iio).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc volume.real (Iio t ∩ Ioo 0 1) ≤ volume.real (Ioo 0 t) := measureReal_mono (fun x hx => ⟨hx.2.1, hx.1⟩) (by simp)
      _ = t := by simp [ht]
  · refine (h.le _ measurableSet_Ioi).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc volume.real (Ioi (1-t) ∩ Ioo 0 1) ≤ volume.real (Ioo (1-t) 1) :=
          measureReal_mono (fun x hx => ⟨hx.1, hx.2.2⟩) (by simp)
      _ = t := by simp [ht]

theorem lin_int [IsProbabilityMeasure μ] {f g h : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (a b c d : ℝ) :
    ∫ p, (a - b*f p + c*g p + d*h p) ∂μ = a - b*(∫ p, f p ∂μ) + c*(∫ p, g p ∂μ) + d*∫ p, h p ∂μ := by
  have i1 : Integrable (fun p => a - b*f p) μ := (integrable_const a).sub (hf.const_mul b)
  have i2 : Integrable (fun p => a - b*f p + c*g p) μ := i1.add (hg.const_mul c)
  rw [integral_add i2 (hh.const_mul d), integral_add i1 (hg.const_mul c),
    integral_sub (integrable_const a) (hf.const_mul b), integral_const_mul, integral_const_mul, integral_const_mul]
  simp

theorem ind_int (h : CutLaw m μ) {S : Set ℝ} (hS : MeasurableSet S) :
    Integrable (S.indicator fun _ => (1:ℝ)) μ ∧ ∫ p, S.indicator (fun _ => (1:ℝ)) p ∂μ = μ.real S := by
  have := h.prob
  exact ⟨(integrable_const _).indicator hS, by rw [integral_indicator_const _ hS]; simp⟩

theorem CutLaw.spread_int (h : CutLaw m μ) : Integrable (fun p : ℝ => p*(1-p)) μ := by
  have := h.prob
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) (h.inside.mono fun p hp => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))]
  nlinarith [hp.1, hp.2]

/-- The cut leaves both pieces long, in the mean. -/
theorem CutLaw.spread (h : CutLaw m μ) : 1/(16*((m:ℝ)+1)) ≤ ∫ p, p*(1-p) ∂μ := by
  have := h.prob
  have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
  set δ : ℝ := 1/(4*((m:ℝ)+1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1/4 := by
    rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
  have e := h.edge hδ0.le
  have i1 := ind_int h (measurableSet_Iio (a := δ))
  have i2 := ind_int h (measurableSet_Ioi (a := 1-δ))
  have hme : ((m:ℝ)+1)*δ = 1/4 := by rw [hδ]; field_simp
  calc 1/(16*((m:ℝ)+1)) = δ/2*(1/2) := by rw [hδ]; field_simp; norm_num
    _ ≤ ∫ p, δ/2*(1 - (Iio δ).indicator (fun _ => (1:ℝ)) p - (Ioi (1-δ)).indicator (fun _ => (1:ℝ)) p) ∂μ := by
        have j := lin_int i1.1 i2.1 i2.1 1 1 (-1) 0
        simp only [one_mul, neg_mul, zero_mul, add_zero, ← sub_eq_add_neg] at j
        rw [integral_const_mul, j, i1.2, i2.2]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [e.1, e.2]
    _ ≤ _ := by
        refine integral_mono_ae ((((integrable_const _).sub i1.1).sub i2.1).const_mul _) h.spread_int
          (h.inside.mono fun p hp => ?_)
        have hp0 : 0 ≤ p*(1-p) := mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)
        dsimp only
        by_cases h1 : p < δ
        · rw [indicator_of_mem (mem_Iio.mpr h1), indicator_of_notMem (by simp; linarith)]
          simpa using hp0
        · by_cases h2 : 1-δ < p
          · rw [indicator_of_notMem (by simpa using h1), indicator_of_mem (mem_Ioi.mpr h2)]
            simpa using hp0
          · rw [indicator_of_notMem (by simpa using h1), indicator_of_notMem (by simpa using h2)]
            push Not at h1 h2
            rcases le_total p (1/2) with h3 | h3 <;> nlinarith

/-- A cut lowers -L^(7/8). -/
theorem split_power {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    1 + p*(1-p)/4 ≤ p^(7/8:ℝ) + (1-p)^(7/8:ℝ) := by
  have key {x : ℝ} (hx : 0 < x) (h1 : x < 1) : x + x*(1-x)/8 ≤ x^(7/8:ℝ) := by
    have h2 : x^(7/8:ℝ) = x * x^(-(1/8):ℝ) := by
      nth_rw 2 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; norm_num
    have h3 : 1 + (1-x)/8 ≤ x^(-(1/8):ℝ) := by
      rw [Real.rpow_def_of_pos hx]
      have := Real.add_one_le_exp (Real.log x * -(1/8))
      have := Real.log_le_sub_one_of_pos hx
      linarith
    rw [h2]; nlinarith
  have h1 := key hp.1 hp.2
  have h2 := key (sub_pos.mpr hp.2) (by linarith [hp.1] : 1-p < 1)
  linarith

/-- One step of the comparison. -/
theorem descent_step (h : CutLaw m μ) {Φ : ℝ → ℝ → ℝ} {a w r D C ε A₀ K v : ℝ} (hb : Bin a w) (hr : 0 < r)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hε : 0 < ε) (hA : 1 ≤ A₀) (hK : 0 < K) (hv : 0 ≤ v)
    (hL : 1 ≤ r*w)
    (big : (D + 2*(K*A₀^(7/8:ℝ) + C*(1+A₀^3))*(m+1)*A₀ + 1) * (64*(m+1)) ≤ K*(r*w)^(1/8:ℝ))
    (crude : ∀ a w, Bin a w → Φ a w ≤ C*(1+(r*w)^3))
    (step : Falls Φ μ a w (D*(r*w)^(3/4:ℝ)))
    (ih : ∀ a w, Bin a w → A₀ ≤ r*w → Φ a w ≤ v*(r*w) + (ε*(r*w) - K*(r*w)^(7/8:ℝ))) :
    Φ a w ≤ v*(r*w) - 1 + (ε*(r*w) - K*(r*w)^(7/8:ℝ)) := by
  have := h.prob
  have A0 : 0 < A₀ := by linarith
  have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
  set L := r*w with hLd
  have L0 : 0 < L := by linarith
  set B := K*A₀^(7/8:ℝ) + C*(1+A₀^3) with hB
  have B0 : 0 ≤ B := by positivity
  set t := A₀/L with ht
  have t0 : 0 ≤ t := by positivity
  set i₁ := (Iio t).indicator fun _ : ℝ => (1:ℝ)
  set i₂ := (Ioi (1-t)).indicator fun _ : ℝ => (1:ℝ)
  have i1 := ind_int h (measurableSet_Iio (a := t))
  have i2 := ind_int h (measurableSet_Ioi (a := 1-t))
  have ib (S : Set ℝ) (p : ℝ) : 0 ≤ S.indicator (fun _ : ℝ => (1:ℝ)) p ∧ S.indicator (fun _ : ℝ => (1:ℝ)) p ≤ 1 := by
    by_cases hp : p ∈ S <;> simp [hp]
  -- one piece
  have piece {b u p : ℝ} (hbu : Bin b (p*w)) (hp : 0 < p) (j : ℝ) (hj0 : 0 ≤ j) (hj : p < t → j = 1) :
      Φ b (p*w) ≤ v*(p*L) + ε*(p*L) - K*(L^(7/8:ℝ)*p^(7/8:ℝ)) + B*j := by
    have e : r*(p*w) = p*L := by rw [hLd]; ring
    have e2 : (p*L)^(7/8:ℝ) = L^(7/8:ℝ)*p^(7/8:ℝ) := by rw [mul_comm, Real.mul_rpow L0.le hp.le]
    by_cases hs : p < t
    · have h1 := crude b _ hbu
      rw [e] at h1
      have h2 : p*L ≤ A₀ := ((lt_div_iff₀ L0).mp hs).le
      have pL : 0 < p*L := by positivity
      have h3 : (p*L)^3 ≤ A₀^3 := by gcongr
      have h4 : (p*L)^(7/8:ℝ) ≤ A₀^(7/8:ℝ) := Real.rpow_le_rpow pL.le h2 (by norm_num)
      rw [hj hs, ← e2, hB]
      have h5 := mul_le_mul_of_nonneg_left h3 hC
      have h6 := mul_le_mul_of_nonneg_left h4 hK.le
      have : 0 ≤ v*(p*L) := by positivity
      have : 0 ≤ ε*(p*L) := by positivity
      nlinarith
    · have h1 := ih b _ hbu (by rw [e]; exact (div_le_iff₀ L0).mp (not_lt.mp hs))
      rw [e, e2] at h1
      have : 0 ≤ B*j := by positivity
      linarith
  let ψ (p : ℝ) : ℝ := (v*L + ε*L - K*L^(7/8:ℝ)) - K*L^(7/8:ℝ)/4*(max 0 (min 1 (p*(1-p)))) + B*i₁ p + B*i₂ p
  have pL : 0 < L^(7/8:ℝ) := by positivity
  have hψ := step ψ (by
      have a1 : Measurable i₁ := measurable_const.indicator measurableSet_Iio
      have a2 : Measurable i₂ := measurable_const.indicator measurableSet_Ioi
      fun_prop) ⟨|v*L + ε*L - K*L^(7/8:ℝ)| + K*L^(7/8:ℝ)/4 + B + B, fun p => by
      have h1 := ib (Iio t) p
      have h2 := ib (Ioi (1-t)) p
      have h3 : 0 ≤ max 0 (min 1 (p*(1-p))) := le_max_left _ _
      have h4 : max 0 (min 1 (p*(1-p))) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have q : 0 ≤ K*L^(7/8:ℝ)/4 := by positivity
      have h5 := mul_le_mul_of_nonneg_left h4 q
      have h6 := mul_nonneg q h3
      have h7 := mul_le_mul_of_nonneg_left h1.2 B0
      have h8 := mul_le_mul_of_nonneg_left h2.2 B0
      have h9 := mul_nonneg B0 h1.1
      have h10 := mul_nonneg B0 h2.1
      have := abs_le.mp (le_refl |v*L + ε*L - K*L^(7/8:ℝ)|)
      simp only [ψ]
      rw [abs_le]
      constructor <;> linarith [this.1, this.2]⟩ fun p hp => by
      have h1 := piece (u := 0) (hb.left hp) hp.1 (i₁ p) (ib _ p).1 fun h => indicator_of_mem (mem_Iio.mpr h) _
      have h2 := piece (u := 0) (hb.right hp) (sub_pos.mpr hp.2) (i₂ p) (ib _ p).1 fun h =>
        indicator_of_mem (mem_Ioi.mpr (by linarith)) _
      have h3 := mul_le_mul_of_nonneg_left (split_power hp) (mul_pos hK pL).le
      have h4 : 0 ≤ p*(1-p) := mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)
      have h5 : max 0 (min 1 (p*(1-p))) = p*(1-p) := by
        rw [min_eq_right (by nlinarith [hp.1, hp.2]), max_eq_right h4]
      simp only [ψ]
      rw [h5]
      linarith
  have hsp := h.spread
  have e1 : ∫ p, max 0 (min 1 (p*(1-p))) ∂μ = ∫ p, p*(1-p) ∂μ :=
    integral_congr_ae (h.inside.mono fun p hp => by
      dsimp only
      rw [min_eq_right (by nlinarith [hp.1, hp.2]), max_eq_right (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))])
  have e0 : Integrable (fun p : ℝ => max 0 (min 1 (p*(1-p)))) μ :=
    h.spread_int.congr (h.inside.mono fun p hp => by
      dsimp only
      rw [min_eq_right (by nlinarith [hp.1, hp.2]), max_eq_right (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))])
  have e2 : ∫ p, ψ p ∂μ = (v*L + ε*L - K*L^(7/8:ℝ)) - K*L^(7/8:ℝ)/4*(∫ p, p*(1-p) ∂μ) +
      B*μ.real (Iio t) + B*μ.real (Ioi (1-t)) := by
    simp only [ψ]
    rw [lin_int e0 i1.1 i2.1, e1, i1.2, i2.2]
  rw [e2] at hψ
  have edge := h.edge t0
  have h1 := mul_le_mul_of_nonneg_left edge.1 B0
  have h2 := mul_le_mul_of_nonneg_left edge.2 B0
  have h3 := mul_le_mul_of_nonneg_left hsp (show 0 ≤ K*L^(7/8:ℝ)/4 by positivity)
  have h34 : 1 ≤ L^(3/4:ℝ) := Real.one_le_rpow hL (by norm_num)
  have ht1 : t ≤ A₀ := div_le_self A0.le hL
  have e3 : L^(7/8:ℝ) = L^(1/8:ℝ)*L^(3/4:ℝ) := by rw [← Real.rpow_add L0]; norm_num
  have h4 : (D + 2*B*(m+1)*A₀ + 1)*L^(3/4:ℝ) ≤ K*L^(7/8:ℝ)/4*(1/(16*((m:ℝ)+1))) := by
    rw [e3]
    have := mul_le_mul_of_nonneg_right big (show 0 ≤ L^(3/4:ℝ) by positivity)
    rw [show K*(L^(1/8:ℝ)*L^(3/4:ℝ))/4*(1/(16*((m:ℝ)+1))) = K*L^(1/8:ℝ)*L^(3/4:ℝ)/(64*((m:ℝ)+1)) by field_simp; norm_num,
      le_div_iff₀ (by positivity)]
    linarith
  have h5 : B*((m+1)*t) ≤ B*((m+1)*A₀) := by gcongr
  have h6 : 0 ≤ 2*B*(m+1)*A₀ := by positivity
  have h7 := mul_le_mul_of_nonneg_left h34 (show 0 ≤ 2*B*(m+1)*A₀ + 1 by positivity)
  linarith

/-- **Errors that are small on short bins stay small on long ones.** -/
theorem descent (m : ℕ) {D C ε A₀ : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (hε : 0 < ε) (hA : 1 ≤ A₀) :
    ∃ A₁, A₀ ≤ A₁ ∧ ∀ (r : ℝ) (Φ : ℝ → ℝ → ℝ) (μ : ℝ → ℝ → Measure ℝ), 0 < r →
      (∀ a w, Bin a w → Φ a w ≤ C*(1+(r*w)^3)) →
      (∀ a w, Bin a w → A₁ ≤ r*w → CutLaw m (μ a w) ∧ Falls Φ (μ a w) a w (D*(r*w)^(3/4:ℝ))) →
      (∀ a w, Bin a w → A₀ ≤ r*w → r*w ≤ A₁ → Φ a w ≤ ε/2*(r*w)) →
      ∀ a w, Bin a w → A₀ ≤ r*w → Φ a w ≤ ε*(r*w) := by
  have A0 : 0 < A₀ := by linarith
  set K := ε/2*A₀^(1/8:ℝ) with hK
  have K0 : 0 < K := by positivity
  set Q := (D + 2*(K*A₀^(7/8:ℝ) + C*(1+A₀^3))*(m+1)*A₀ + 1) * (64*(m+1)) with hQ
  have Q0 : 0 < Q := by positivity
  refine ⟨max A₀ ((Q/K)^8), le_max_left _ _, fun r Φ μ hr crude step base => ?_⟩
  have u0 {L : ℝ} (hL : A₀ ≤ L) : K*L^(7/8:ℝ) ≤ ε/2*L := by
    have L0 : 0 < L := by linarith
    have e : L = L^(1/8:ℝ)*L^(7/8:ℝ) := by rw [← Real.rpow_add L0]; norm_num
    have h1 : A₀^(1/8:ℝ) ≤ L^(1/8:ℝ) := Real.rpow_le_rpow A0.le hL (by norm_num)
    calc K*L^(7/8:ℝ) ≤ ε/2*L^(1/8:ℝ)*L^(7/8:ℝ) := by rw [hK]; gcongr
      _ = ε/2*L := by rw [mul_assoc, ← e]
  have main (k : ℕ) : ∀ a w, Bin a w → A₀ ≤ r*w →
      Φ a w ≤ max 0 (C*(1+r^3) - k/r)*(r*w) + (ε*(r*w) - K*(r*w)^(7/8:ℝ)) := by
    induction k with
    | zero =>
      intro a w hb hL
      have w1 : w ≤ 1 := by linarith [hb.1, hb.2.2]
      have w0 := hb.2.1
      have h1 := crude a w hb
      have h2 : r*w ≤ r := mul_le_of_le_one_right hr.le w1
      have h3 : (r*w)^3 ≤ r^3 := by gcongr
      have h4 : C*(1+(r*w)^3) ≤ C*(1+r^3) := by gcongr
      have h5 : C*(1+r^3) ≤ C*(1+r^3)*(r*w) := le_mul_of_one_le_right (by positivity) (hA.trans hL)
      have h6 := u0 hL
      have h7 : 0 < ε*(r*w) := by positivity
      rw [Nat.cast_zero, zero_div, sub_zero, max_eq_right (by positivity)]
      linarith
    | succ k ih =>
      intro a w hb hL
      have w0 := hb.2.1
      have L0 : 0 < r*w := by positivity
      by_cases h : r*w ≤ max A₀ ((Q/K)^8)
      · have h1 := base a w hb hL h
        have h2 := u0 hL
        have h3 : 0 ≤ max 0 (C*(1+r^3) - (k+1:ℕ)/r)*(r*w) := mul_nonneg (le_max_left _ _) L0.le
        linarith
      · push Not at h
        obtain ⟨h1, h2⟩ := step a w hb h.le
        have big : Q ≤ K*(r*w)^(1/8:ℝ) := by
          have h3 : ((Q/K)^8)^(1/8:ℝ) ≤ (r*w)^(1/8:ℝ) :=
            Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans h.le) (by norm_num)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h3
          norm_num at h3
          rw [div_le_iff₀ K0] at h3
          rw [mul_comm]; simpa using h3
        have h3 := descent_step h1 hb hr hD hC hε hA K0 (le_max_left 0 (C*(1+r^3) - k/r)) (hA.trans hL) big crude h2 ih
        have w1 : w ≤ 1 := by linarith [hb.1, hb.2.2]
        have h4 : max 0 (C*(1+r^3) - k/r)*(r*w) - 1 ≤ max 0 (C*(1+r^3) - (k+1:ℕ)/r)*(r*w) := by
          have e : (1:ℝ)/r*(r*w) ≤ 1 := by rw [← mul_assoc, one_div_mul_cancel hr.ne', one_mul]; exact w1
          have h5 : max 0 (C*(1+r^3) - k/r) - 1/r ≤ max 0 (C*(1+r^3) - (k+1:ℕ)/r) := by
            rw [sub_le_iff_le_add]
            refine max_le (add_nonneg (le_max_left _ _) (by positivity)) ?_
            have := le_max_right 0 (C*(1+r^3) - (k+1:ℕ)/r)
            push_cast at this ⊢
            rw [add_div] at this ⊢
            linarith
          have := mul_le_mul_of_nonneg_right h5 L0.le
          linarith
        linarith
  intro a w hb hL
  obtain ⟨k, hk⟩ := exists_nat_ge (C*(1+r^3)*r)
  have h1 := main k a w hb hL
  have h2 : C*(1+r^3) - k/r ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hr]; exact hk
  rw [max_eq_left h2, zero_mul, zero_add] at h1
  have w0 := hb.2.1
  have : 0 ≤ K*(r*w)^(7/8:ℝ) := by positivity
  linarith

end OracleCount.RandomCuts.OneBin
