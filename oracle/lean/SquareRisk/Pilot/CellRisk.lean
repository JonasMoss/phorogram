module

public import SquareRisk.Pilot.Cell

/-! # The mean error on one interval: the theorem -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Pilot
open JumpRisk
variable {P : Measure ℝ} [IsProbabilityMeasure P] {m : ℕ} {s : Set ℝ} {φ φ' : ℝ → ℝ} {K a : ℝ}

/-- The four terms for a step far from its mean. -/
def fars (P : Measure ℝ) (κ N : ℝ) (φ φ' : ℝ → ℝ) (Y : Fin m → ℝ) : ℝ :=
  2 * (far κ N (1 * dif P φ Y) + far κ N (-1 * dif P φ Y) +
    (far κ N (1 * dif P φ' Y) + far κ N (-1 * dif P φ' Y)))

/-- All terms of a false step. -/
def rest (P : Measure ℝ) (K a κ N : ℝ) (s : Set ℝ) (φ φ' : ℝ → ℝ) (Y : Fin m → ℝ) : ℝ :=
  few K a N (num s Y) + (if K ≤ 2 * N then many K a N (num s Y) else 0) +
    (if κ ≤ 80 * N then fars P κ N φ φ' Y else 0)

/-- **The pointwise bound if the true step is not clear.** -/
theorem stepErr_rest (h : On s φ) (hφ : Measurable φ) (h' : On s φ') (hφ' : Measurable φ')
    (hs : MeasurableSet s) (hK : 1000 ≤ K) (ha : 0 ≤ a) {N κ : ℝ} (hN : 0 < N)
    (hNe : N = m * P.real s) (hκ : κ = K * (1 + Real.log (1 + a * N)))
    (hu : (m * ∫ x, φ x ∂P) ^ 2 + (m * ∫ x, φ' x ∂P) ^ 2 ≤ κ * N / 100) (Y : Fin m → ℝ) :
    stepErr P K a s φ φ' Y ≤
      ((m * ∫ x, φ x ∂P) ^ 2 + (m * ∫ x, φ' x ∂P) ^ 2) + rest P K a κ N s φ φ' Y := by
  have hK0 : 0 < K := by linarith
  have hl := log_nonneg' ha hN.le
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hd := dec_pos ha hN.le
  have b1 : 0 ≤ few K a N (num s Y) := by unfold few; split_ifs <;> positivity
  have b2 : 0 ≤ if K ≤ 2 * N then many K a N (num s Y) else 0 := by
    unfold many; split_ifs <;> positivity
  have b3 : 0 ≤ if κ ≤ 80 * N then fars P κ N φ φ' Y else 0 := by
    have q := fun z => far_nonneg hκ0 hN z
    unfold fars; split_ifs
    · have := q (1 * dif P φ Y); have := q (-1 * dif P φ Y)
      have := q (1 * dif P φ' Y); have := q (-1 * dif P φ' Y)
      linarith
    · exact le_rfl
  have k : ∀ {φ : ℝ → ℝ}, On s φ → Measurable φ → |(m:ℝ) * ∫ x, φ x ∂P| ≤ 2 * N := fun h hφ => by
    rw [abs_mul, Nat.abs_cast, hNe]
    have := mul_le_mul_of_nonneg_left (h.mean_le (P := P) hφ hs) (Nat.cast_nonneg (α := ℝ) m)
    linarith
  have k1 := k h hφ
  have k2 := k h' hφ'
  have h1 := h.tot_le Y
  have h2 := h'.tot_le Y
  have hn := num_nonneg (s := s) Y
  unfold rest
  unfold stepErr
  set ξ := (m:ℝ) * ∫ x, φ x ∂P with hξ
  set ξ' := (m:ℝ) * ∫ x, φ' x ∂P with hξ'
  have hξ0 : 0 ≤ ξ ^ 2 + ξ' ^ 2 := by positivity
  rcases hn.eq_or_lt with h0 | hn
  · rw [← h0, mul_zero, abs_nonpos_iff] at h1 h2
    have : err K a (num s Y) (tot φ Y) (tot φ' Y) ξ ξ' = ξ ^ 2 + ξ' ^ 2 := by
      rw [h1, h2, err]; split_ifs <;> ring
    linarith
  by_cases hA : pr K a (num s Y) ≤ tot φ Y ^ 2 + tot φ' Y ^ 2
  swap
  · rw [err, ite_eq_right hA]; linarith
  rw [err, ite_eq_left hA]
  by_cases c1 : 4 * N ≤ num s Y
  · linarith [few_bound hK ha hN hn c1 h1 h2 k1 k2 hA]
  by_cases c2 : 4 * num s Y ≤ N
  · obtain ⟨d1, d2⟩ := many_bound hK ha hN hn c2 h1 h2 k1 k2 hA
    rw [ite_eq_left d1] at b2 ⊢
    linarith
  obtain ⟨d1, d2⟩ := far_bound hK0 ha hN hn (by linarith) (by linarith) h1 h2 hA hκ hu
  rw [ite_eq_left d1] at b3 ⊢
  have e : fars P κ N φ φ' Y = 2 * (far κ N (tot φ Y - ξ) + far κ N (-(tot φ Y - ξ)) +
      (far κ N (tot φ' Y - ξ') + far κ N (-(tot φ' Y - ξ')))) := by
    simp only [fars, one_mul, neg_one_mul]; rfl
  rw [e] at b3 ⊢
  linarith

theorem rest_mean (h : On s φ) (hφ : Measurable φ) (h' : On s φ') (hφ' : Measurable φ')
    (hs : MeasurableSet s) (hK : 20000 ≤ K) (ha : 0 ≤ a) {N κ : ℝ} (hN : 0 < N)
    (hNe : N = m * P.real s) (hκ : κ = K * (1 + Real.log (1 + a * N))) :
    Integrable (rest P K a κ N s φ φ') (Measure.pi fun _ : Fin m => P) ∧
    ∫ Y : Fin m → ℝ, rest P K a κ N s φ φ' Y ∂Measure.pi (fun _ => P) ≤
      3000000 / K * tiny a N := by
  have hK0 : 0 < K := by linarith
  have ht := tiny_nonneg ha hN.le
  obtain ⟨i1, j1⟩ := few_mean (P := P) (m := m) hs hK0 ha hN hNe
  have h2 : Integrable (fun Y => if K ≤ 2 * N then many K a N (num s Y) else 0)
      (Measure.pi fun _ : Fin m => P) ∧
      ∫ Y : Fin m → ℝ, (if K ≤ 2 * N then many K a N (num s Y) else 0)
        ∂Measure.pi (fun _ => P) ≤ 1000000 / K * tiny a N := by
    by_cases c : K ≤ 2 * N
    · simp only [ite_eq_left c]; exact many_mean hs (by linarith) ha c hNe
    · simp only [ite_eq_right c, integral_zero]; exact ⟨integrable_zero _ _ _, by positivity⟩
  have h3 : Integrable (fun Y => if κ ≤ 80 * N then fars P κ N φ φ' Y else 0)
      (Measure.pi fun _ : Fin m => P) ∧
      ∫ Y : Fin m → ℝ, (if κ ≤ 80 * N then fars P κ N φ φ' Y else 0)
        ∂Measure.pi (fun _ => P) ≤ 1000000 / K * tiny a N := by
    by_cases c : κ ≤ 80 * N
    · simp only [ite_eq_left c]
      obtain ⟨a1, b1⟩ := far_mean h hφ hs hK ha hκ c hN hNe (.inl rfl)
      obtain ⟨a2, b2⟩ := far_mean h hφ hs hK ha hκ c hN hNe (.inr rfl)
      obtain ⟨a3, b3⟩ := far_mean h' hφ' hs hK ha hκ c hN hNe (.inl rfl)
      obtain ⟨a4, b4⟩ := far_mean h' hφ' hs hK ha hκ c hN hNe (.inr rfl)
      have a5 := (a1.add a2).add (a3.add a4)
      refine ⟨a5.const_mul 2, ?_⟩
      have e1 := integral_add (a1.add a2) (a3.add a4)
      have e2 := integral_add a1 a2
      have e3 := integral_add a3 a4
      simp only [Pi.add_apply] at e1
      unfold fars
      rw [integral_const_mul, e1, e2, e3]
      have : 1000000 / K * tiny a N = 8 * (125000 / K * tiny a N) := by ring
      linarith
    · simp only [ite_eq_right c, integral_zero]; exact ⟨integrable_zero _ _ _, by positivity⟩
  obtain ⟨i2, j2⟩ := h2
  obtain ⟨i3, j3⟩ := h3
  refine ⟨(i1.add i2).add i3, ?_⟩
  have e1 := integral_add (i1.add i2) i3
  have e2 := integral_add i1 i2
  simp only [Pi.add_apply] at e1
  unfold rest
  rw [e1, e2]
  have : 3000000 / K * tiny a N = 3 * (1000000 / K * tiny a N) := by ring
  linarith

/-- **Lemma 4.** N is the mean number of observations in s. The right side has the minimum of the
true square and the price. -/
theorem cell_risk (h : On s φ) (hφ : Measurable φ) (h' : On s φ') (hφ' : Measurable φ')
    (hs : MeasurableSet s) (hK : 20000 ≤ K) (ha : 0 ≤ a) :
    ∫ Y : Fin m → ℝ, stepErr P K a s φ φ' Y ∂Measure.pi (fun _ => P) ≤
      600 * min ((m * ∫ x, φ x ∂P) ^ 2 + (m * ∫ x, φ' x ∂P) ^ 2) (pr K a (m * P.real s)) +
        3000000 / K * tiny a (m * P.real s) := by
  have hK0 : 0 < K := by linarith
  have hi := stepErr_int (P := P) (m := m) (K := K) (a := a) h hφ h' hφ' hs
  have v1 := h.dif_sq (P := P) (m := m) hφ hs
  have v2 := h'.dif_sq (P := P) (m := m) hφ' hs
  have w1 := h.dif_sq_int (P := P) (m := m) hφ
  have w2 := h'.dif_sq_int (P := P) (m := m) hφ'
  have m1 := h.mean_le (P := P) hφ hs
  have m2 := h'.mean_le (P := P) hφ' hs
  have hN0 : 0 ≤ m * P.real s := by positivity
  obtain ⟨N, hNe⟩ : ∃ N, N = m * P.real s := ⟨_, rfl⟩
  have k : ∀ {t : ℝ}, |t| ≤ 2 * P.real s → (m * t) ^ 2 ≤ 4 * N ^ 2 := fun {t} ht => by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (m:ℝ))
    rw [hNe]; linarith
  have k1 := k m1
  have k2 := k m2
  rw [← hNe] at v1 v2 hN0 ⊢
  have ht := tiny_nonneg ha hN0
  have vs := integral_add w1 w2
  set S := (m * ∫ x, φ x ∂P) ^ 2 + (m * ∫ x, φ' x ∂P) ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  rcases hN0.eq_or_lt with h0 | hN
  · have h1 := integral_mono hi ((w1.add w2).add (integrable_const S)) fun Y => stepErr_le Y
    have e1 := integral_add (w1.add w2) (integrable_const (μ := Measure.pi fun _ : Fin m => P) S)
    simp only [Pi.add_apply] at e1 h1
    rw [e1, vs] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    have h3 : S ≤ 0 := by rw [← h0] at k1 k2; linarith
    have h4 : pr K a N = 0 := by rw [← h0, pr, mul_zero]
    have h5 : S = 0 := le_antisymm h3 hS0
    rw [h4, h5, min_self]
    have : 0 ≤ 3000000 / K * tiny a N := by positivity
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = K * (1 + Real.log (1 + a * N)) := ⟨_, rfl⟩
  have hl := log_nonneg' ha hN.le
  have hKκ : K ≤ κ := by rw [hκ]; nlinarith
  have hκ0 : 0 < κ := by linarith
  have hp : pr K a N = κ * N := by rw [pr, hκ]
  rw [hp]
  by_cases c : S ≤ κ * N / 100
  · have hc : S ≤ κ * N := c.trans (by linarith [mul_pos hκ0 hN])
    rw [min_eq_left hc]
    obtain ⟨i, j⟩ := rest_mean (P := P) (m := m) h hφ h' hφ' hs hK ha hN hNe hκ
    have h1 := integral_mono hi ((integrable_const S).add i) fun Y =>
      stepErr_rest h hφ h' hφ' hs (by linarith) ha hN hNe hκ c Y
    have e1 := integral_add (integrable_const (μ := Measure.pi fun _ : Fin m => P) S) i
    simp only [Pi.add_apply] at h1 e1
    rw [e1] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    linarith
  · have c := (not_le.mp c).le
    have hc : κ * N / 100 ≤ min S (κ * N) := le_min c (by linarith [mul_pos hκ0 hN])
    obtain ⟨i1, j1⟩ := num_mean (P := P) (m := m) hs
    obtain ⟨i2, j2⟩ := num_sq (P := P) (m := m) hs
    rw [← hNe] at j1 j2
    have i3 := ((w1.add w2).const_mul 3).add (((i1.const_mul κ).add (i2.const_mul (K / N))).const_mul 2)
    have h1 := integral_mono hi i3 fun Y => by
      have := err_clear (x₁ := tot φ Y) (x₂ := tot φ' Y) (ξ₁ := m * ∫ x, φ x ∂P)
        (ξ₂ := m * ∫ x, φ' x ∂P) hK0.le ha hN (num_nonneg (s := s) Y)
      rw [← hκ] at this
      exact this
    have e1 := integral_add ((w1.add w2).const_mul 3)
      (((i1.const_mul κ).add (i2.const_mul (K / N))).const_mul 2)
    have e2 := integral_add (i1.const_mul κ) (i2.const_mul (K / N))
    simp only [Pi.add_apply] at e1 h1
    rw [e1, integral_const_mul, integral_const_mul, e2, vs, integral_const_mul, integral_const_mul,
      j1] at h1
    have h2 : K / N * ∫ Y : Fin m → ℝ, num s Y ^ 2 ∂Measure.pi (fun _ => P) ≤ 4 * K + K * N := by
      calc _ ≤ K / N * (4 * N + N ^ 2) := by gcongr
        _ = _ := by field_simp
    have h3 : κ ≤ 800 * N := by
      have : κ * N ≤ 800 * N * N := by nlinarith
      exact le_of_mul_le_mul_right this hN
    have h4 : 1 ≤ N := by linarith
    have h5 : 0 ≤ 3000000 / K * tiny a N := by positivity
    have h6 : K * N ≤ κ * N := by gcongr
    have h7 : 4 * K ≤ K * N := by nlinarith
    have h8 : N ≤ K * N := by nlinarith
    nlinarith

end OracleCount.SquareRisk.Pilot
