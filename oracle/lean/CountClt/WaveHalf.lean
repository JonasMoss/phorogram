module

public import CountClt.WaveSide
import Mathlib.Tactic

/-! # Few bins in a half wave

On a half cell the law of the sample has density f(1+θ) with |θ| = R¹⁶/T, where T = n^{1/3}, and the
loss has density f. The knots of a fitted curve with little energy lie in a short part of the
half cell, since the path has a steep drift against the curve. So the number of bins is at most
C (T/R)(Θ + energy), where Θ has a bounded mean (`half_wave`).

The proof has two scales. If two knots are far apart, then the drift is larger than the largest
noise. If they are close, then the noise is small, as in all R⁸ short windows. The rest is a sum
over the R³² pieces that meet the short part. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure SharpRisk

variable {f : ℝ → ℝ} {n : ℕ} {T lo hi Λ u v m θ l l' : ℝ}

/-! ### Counting -/

/-- The first and the last element set aside, the other observations lie between two knots. -/
theorem knot_span {s : Finset ℝ} {k : ℝ → ℝ} (hc : 2 < s.card) (hk : ∀ t ∈ s, k t ≤ t)
    (ho : ∀ t ∈ s, ∀ y ∈ s, t < y → t ≤ k y) : ∃ a ∈ s, ∃ b ∈ s, ∃ x1 ∈ s, ∃ x2 ∈ s,
      x1 ≤ k a ∧ k a ≤ k b ∧ ∀ t ∈ s, t = x1 ∨ t = x2 ∨ (k a ≤ t ∧ t ≤ k b) := by
  have h0 : s.Nonempty := Finset.card_pos.mp (by omega)
  have h1 : (s.erase (s.min' h0)).card = s.card - 1 := Finset.card_erase_of_mem (s.min'_mem h0)
  have h2 : (s.erase (s.min' h0)).Nonempty := Finset.card_pos.mp (by omega)
  set x1 := s.min' h0 with hx1
  set a := (s.erase x1).min' h2 with ha
  set b := s.max' h0 with hb
  obtain ⟨ha1, ha2⟩ := Finset.mem_erase.mp ((s.erase x1).min'_mem h2)
  have hx : x1 < a := (s.min'_le _ ha2).lt_of_ne fun h => ha1 h.symm
  have hab : a < b := by
    refine (s.le_max' _ ha2).lt_of_ne fun h => ?_
    have h3 : s.erase x1 ⊆ {a} := fun t ht => Finset.mem_singleton.mpr
      (le_antisymm ((s.le_max' _ (Finset.mem_of_mem_erase ht)).trans h.ge)
        ((s.erase x1).min'_le _ ht))
    have := Finset.card_le_card h3
    rw [Finset.card_singleton] at this
    omega
  have hbs : b ∈ s := s.max'_mem h0
  refine ⟨a, ha2, b, hbs, x1, s.min'_mem h0, b, hbs, ho _ (s.min'_mem h0) _ ha2 hx,
    (hk a ha2).trans (ho _ ha2 _ hbs hab), fun t ht => ?_⟩
  by_cases h3 : t = x1
  · exact .inl h3
  by_cases h4 : t = b
  · exact .inr (.inl h4)
  exact .inr (.inr ⟨(hk a ha2).trans ((s.erase x1).min'_le _ (Finset.mem_erase.mpr ⟨h3, ht⟩)),
    ho t ht b hbs ((s.le_max' _ ht).lt_of_ne h4)⟩)

/-- Number of integers in an interval. -/
theorem card_between (N : Finset ℕ) {A B : ℝ} (hAB : A ≤ B)
    (h : ∀ j ∈ N, A < (j:ℝ)+1 ∧ (j:ℝ) ≤ B) : (N.card:ℝ) ≤ B - A + 2 := by
  rcases N.eq_empty_or_nonempty with rfl | h0
  · simp only [Finset.card_empty, Nat.cast_zero]; linarith
  have h1 : N ⊆ Finset.Icc (N.min' h0) (N.max' h0) := fun j hj =>
    Finset.mem_Icc.mpr ⟨N.min'_le _ hj, N.le_max' _ hj⟩
  have h2 := Finset.card_le_card h1
  rw [Nat.card_Icc] at h2
  have h3 := N.min'_le_max' h0
  have h4 : (N.card:ℝ) + N.min' h0 ≤ N.max' h0 + 1 := by exact_mod_cast (by omega)
  have h5 := (h _ (N.min'_mem h0)).1
  have h6 := (h _ (N.max'_mem h0)).2
  linarith

/-! ### Grids of equal mass -/

/-- The mass from u determines the point. -/
theorem mass_back (h : Bounds f lo hi Λ) (hf : Continuous f) (hu : 0 ≤ u) (hv : v ≤ 1) {y z : ℝ}
    (hy : y ≤ v) (hz : u ≤ z) (hyz : ∫ x in u..y, f x ≤ ∫ x in u..z, f x) : y ≤ z := by
  have hI (a b : ℝ) := hf.intervalIntegrable (μ := volume) a b
  by_contra! hlt
  have h1 := (h.mass hf (hu.trans hz) hlt.le (hy.trans hv)).1
  rw [← intervalIntegral.integral_interval_sub_left (hI u y) (hI u z)] at h1
  have := mul_pos h.lo_pos (sub_pos.mpr hlt)
  linarith

/-- A grid of J cells with the same mass in [u,v]. After the last cell it stays at v. -/
theorem mass_grid (h : Bounds f lo hi Λ) (hf : Continuous f) (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) (hm : ∫ x in u..v, f x = m) {J : ℕ} (hJ : 0 < J) :
    ∃ p : ℕ → ℝ, Monotone p ∧ p 0 = u ∧ (∀ j, J ≤ j → p j = v) ∧ (∀ j, p j ∈ Icc u v) ∧
      ∀ j ≤ J, ∫ x in u..p j, f x = j/J*m := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hI (a b : ℝ) := hf.intervalIntegrable (μ := volume) a b
  have hc : ContinuousOn (fun y => ∫ x in u..y, f x) (Icc u v) :=
    (intervalIntegral.continuous_primitive hI u).continuousOn
  have h0 : 0 < m := by
    have := (h.mass hf hu huv.le hv).1
    rw [hm] at this
    exact (mul_pos h.lo_pos (sub_pos.mpr huv)).trans_le this
  have hex (j : ℕ) : ∃ y ∈ Icc u v, ∫ x in u..y, f x = min (j/J:ℝ) 1*m := by
    refine intermediate_value_Icc huv.le hc ⟨?_, ?_⟩
    · simp only [intervalIntegral.integral_same]; positivity
    · simp only [hm]; exact mul_le_of_le_one_left h0.le (min_le_right _ _)
  choose p hp hpm using hex
  have back {y z : ℝ} (hy : y ∈ Icc u v) (hz : z ∈ Icc u v)
      (hyz : ∫ x in u..y, f x ≤ ∫ x in u..z, f x) : y ≤ z := mass_back h hf hu hv hy.2 hz.1 hyz
  have eq {y z : ℝ} (hy : y ∈ Icc u v) (hz : z ∈ Icc u v)
      (hyz : ∫ x in u..y, f x = ∫ x in u..z, f x) : y = z :=
    le_antisymm (back hy hz hyz.le) (back hz hy hyz.ge)
  refine ⟨p, fun i j hij => back (hp i) (hp j) ?_, eq (hp 0) (left_mem_Icc.mpr huv.le) ?_,
    fun j hj => eq (hp j) (right_mem_Icc.mpr huv.le) ?_, hp, fun j hj => ?_⟩
  · rw [hpm, hpm]; gcongr
  · rw [hpm]; simp
  · rw [hpm, hm, min_eq_right ((one_le_div hJ').mpr (by exact_mod_cast hj)), one_mul]
  · rw [hpm, min_eq_left ((div_le_one hJ').mpr (by exact_mod_cast hj))]

/-! ### The inequality for two knots -/

/-- The drift between two knots is at most the noise plus the variation of the curve. -/
theorem knot_drift {ν : Measure ℝ} {w : Batch} {g e : ℝ → ℝ} {s : Finset ℝ} {k : ℝ → ℝ} {C N S : ℝ}
    (h : Bounds f lo hi Λ) (hf : Continuous f) (hT : 0 < T) (hn : (n:ℝ) = T^3) (hS : 0 < S)
    (hθ : |θ| = S/T) (hu : 0 ≤ u) (hv : v ≤ 1) (hinj : Function.Injective w.2)
    (hsl : MinSlope (lawTime ν) (lo/2))
    (hν : ∀ l r, u ≤ l → l ≤ r → r ≤ v →
      lawTime ν r - lawTime ν l = (1+θ)*∫ x in l..r, f x)
    (hg : Integrable g) (he : Integrable e) (he2 : Integrable fun x => e x ^ 2)
    (hge : ∀ l r, u ≤ l → l ≤ r → r ≤ v →
      ∫ x in l..r, g x = (∫ x in l..r, e x) - θ*∫ x in l..r, f x)
    (hU : ∀ u, UpSet (lawTime ν) n C w (timeCurve (lawTime ν) g n) u s k)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (h1 : u ≤ k a) (h2 : k a ≤ k b) (h3 : k b ≤ v)
    (hN : |(cnt w (k a) (k b) : ℝ) - n*(lawTime ν (k b) - lawTime ν (k a))| ≤ N) :
    T*S*(T*∫ x in k a..k b, f x) ≤ N + 1 + T*(S*(T*∫ x in k a..k b, f x)/4 +
      n*(∫ x in u..v, e x ^ 2)/(lo*S)) := by
  have hlo := h.lo_pos
  have hka : k a ∈ Icc (0:ℝ) 1 := ⟨hu.trans h1, (h2.trans h3).trans hv⟩
  have hkb : k b ∈ Icc (0:ℝ) 1 := ⟨hu.trans (h1.trans h2), h3.trans hv⟩
  -- the count before an observation and before its knot differ by at most one
  have key {t : ℝ} (ht : t ∈ s) : OracleCount.before w (k t) ≤ OracleCount.before w t ∧
      OracleCount.before w t ≤ OracleCount.before w (k t) + 1 := by
    classical
    have hgap := (hU 0).gap t ht
    have hleft := (hU 0).left t ht
    unfold OracleCount.before
    refine ⟨Finset.sum_le_sum fun i _ => ?_, ?_⟩
    · by_cases h1 : w.2 i < k t
      · rw [ite_eq_left h1, ite_eq_left (h1.trans_le hleft)]
      · rw [ite_eq_right h1]; split_ifs <;> norm_num
    · rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
      have h1 : ((Finset.univ.filter fun i => w.2 i = k t).card : ℝ) ≤ 1 := by
        refine Nat.cast_le_one.mpr (Finset.card_le_one.mpr fun i hi' j hj => hinj ?_)
        exact ((Finset.mem_filter.mp hi').2).trans (Finset.mem_filter.mp hj).2.symm
      refine le_trans ?_ h1
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h2 : w.2 i < k t
      · rw [ite_eq_left h2]; split_ifs <;> norm_num
      · rw [ite_eq_right h2]
        by_cases h4 : w.2 i < t
        · rw [ite_eq_left h4, ite_eq_left (le_antisymm (hgap i h4) (not_lt.mp h2))]; norm_num
        · rw [ite_eq_right h4]; split_ifs <;> norm_num
  have hc : (cnt w (k a) (k b) : ℝ) =
      OracleCount.before w (k b) - OracleCount.before w (k a) := by
    unfold cnt countIn OracleCount.before
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mem_Ico]
    split_ifs <;> first | (norm_num; done) | grind
  have hknot {t : ℝ} (ht : t ∈ s) (hk : k t ∈ Icc (0:ℝ) 1) : n * (∫ x in (0:ℝ)..k t, g x) =
      OracleCount.before w t - n*lawTime ν (k t) + C := by
    rw [← (hU _).knot t ht (sub_one_lt _), timeCurve_eq hsl hk, ← mul_assoc,
      Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have q1 := hknot ha hka
  have q2 := hknot hb hkb
  have q3 := hge _ _ h1 h2 h3
  rw [← intervalIntegral.integral_interval_sub_left hg.intervalIntegrable (a := 0)
    hg.intervalIntegrable] at q3
  have q4 := hν _ _ h1 h2 h3
  set F := ∫ x in k a..k b, f x with hF
  set I := ∫ x in k a..k b, e x with hI
  have hF1 := (h.mass hf hka.1 h2 hkb.2).1
  rw [← hF] at hF1
  have hF0 : 0 ≤ F := le_trans (mul_nonneg hlo.le (sub_nonneg.mpr h2)) hF1
  have q5 : n*I - n*(θ*F) = OracleCount.before w b - OracleCount.before w a -
      n*(lawTime ν (k b) - lawTime ν (k a)) := by linear_combination q2 - q1 - n*q3
  have q6 : |n*I - n*(θ*F)| ≤ N + 1 := by
    rw [q5]
    rw [hc] at hN
    have k1 := key ha
    have k2 := key hb
    rw [abs_le] at hN ⊢
    constructor <;> linarith [hN.1, hN.2, k1.1, k1.2, k2.1, k2.2]
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  set E := ∫ x in u..v, e x ^ 2 with hE
  have hE0 : 0 ≤ E := intervalIntegral.integral_nonneg_of_forall ((h1.trans h2).trans h3)
    fun _ => sq_nonneg _
  have q7 : I^2 ≤ (k b - k a)*E := by
    rcases h2.eq_or_lt with h4 | h4
    · rw [hI, ← h4]; simp
    refine (integral_cauchy h4 he.intervalIntegrable he2.intervalIntegrable).trans
      (mul_le_mul_of_nonneg_left ?_ (sub_pos.mpr h4).le)
    exact intervalIntegral.integral_mono_interval h1 h2 h3 (ae_of_all _ fun _ => sq_nonneg _)
      he2.intervalIntegrable
  have q8 : |n*I| ≤ T*(S*(T*F)/4 + n*E/(lo*S)) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have r1 : k b - k a ≤ F/lo := by rw [le_div_iff₀ hlo]; linarith
    calc (n*I)^2 = n^2*I^2 := by ring
      _ ≤ n^2*(F/lo*E) := by gcongr; exact q7.trans (by gcongr)
      _ = T^2*(4*((S*(T*F)/4)*(n*E/(lo*S)))) := by rw [hn]; field_simp
      _ ≤ T^2*(S*(T*F)/4 + n*E/(lo*S))^2 := by
        gcongr; nlinarith [sq_nonneg (S*(T*F)/4 - n*E/(lo*S))]
      _ = _ := by ring
  have q9 : T*S*(T*F) = |n*(θ*F)| := by
    rw [abs_mul, abs_mul, hθ, abs_of_nonneg hF0, abs_of_pos hn0, hn]; field_simp
  rw [q9]
  have := abs_sub_abs_le_abs_sub (n*(θ*F)) (n*I)
  rw [abs_sub_comm] at this
  linarith

/-- Two elementary bounds. -/
theorem young_four {U a : ℝ} (ha : 0 < a) (hU : 0 ≤ U) : U ≤ a + U^4/a^3 := by
  by_cases h : U ≤ a
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have h1 := (not_le.mp h).le
    have h2 : U ≤ U^4/a^3 := by
      rw [le_div_iff₀ (by positivity)]
      calc U*a^3 ≤ U*U^3 := by gcongr
        _ = _ := by ring
    linarith

theorem young_high {V a : ℝ} (ha : 0 < a) (hV : 0 ≤ V) (p : ℕ) : V ≤ a + V^(p+1)/a^p := by
  by_cases h : V ≤ a
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have h1 := (not_le.mp h).le
    have h2 : V ≤ V^(p+1)/a^p := by
      rw [le_div_iff₀ (by positivity), pow_succ']
      gcongr
    linarith

/-- The mass between two knots is of order R⁻¹⁸/T, up to noise and energy. The number U is a bound
for the noise in all short windows, and O for the whole half cell. -/
theorem span_small {R r O U X : ℝ} (hR : 1 ≤ R) (hU : 0 ≤ U) (hX : 0 ≤ X)
    (hTR : 1/T ≤ 1/R^2)
    (h1 : r ≤ 1/(2*R^8) → 3/4*(R^16*r) ≤ 2*(1/R^2 + R^6*U) + 2/T + X/R^16)
    (h2 : 3/4*(R^16*r) ≤ 2*O + 2/T + X/R^16) :
    R^16*r ≤ 1/R^2*(16*(1 + O^2 + R^8*U) + 2*X) := by
  have hR0 : 0 < R := by linarith
  have e1 : 1/R^2*(R^8*U) = R^6*U := by field_simp
  have e2 : X/R^16 ≤ 1/R^2*X := by
    rw [div_eq_inv_mul, ← one_div]
    gcongr ?_*X
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR (by norm_num))
  have e3 : 2/T = 2*(1/T) := by ring
  have p1 : 0 ≤ 1/R^2*X := by positivity
  have p2 : 0 ≤ 1/R^2*O^2 := by positivity
  have p3 : 0 ≤ R^6*U := by positivity
  have p4 : 0 < 1/R^2 := by positivity
  have e4 : 1/R^2*(16*(1 + O^2 + R^8*U) + 2*X) =
      16*(1/R^2) + 16*(1/R^2*O^2) + 16*(R^6*U) + 2*(1/R^2*X) := by rw [← e1]; ring
  rw [e4]
  by_cases hs : r ≤ 1/(2*R^8)
  · have := h1 hs
    linarith
  · have h3 : R^8/2 ≤ R^16*r := by
      have := (not_le.mp hs).le
      calc R^8/2 = R^16*(1/(2*R^8)) := by field_simp
        _ ≤ _ := by gcongr
    have h4 : 2*O ≤ R^16*r/4 + 8*(1/R^8*O^2) := by
      have h5 : 0 < R^16*r := lt_of_lt_of_le (by positivity) h3
      have h6 : 4*O^2/(R^16*r) ≤ 8*(1/R^8*O^2) := by
        rw [div_le_iff₀ h5]
        calc 4*O^2 = 8*(1/R^8*O^2)*(R^8/2) := by field_simp; ring
          _ ≤ _ := by gcongr
      have h7 : 2*O ≤ R^16*r/4 + 4*O^2/(R^16*r) := by
        rw [← sub_le_iff_le_add', le_div_iff₀ h5]
        nlinarith [sq_nonneg (R^16*r - 4*O)]
      linarith
    have h8 : 1/R^8*O^2 ≤ 1/R^2*O^2 := by
      gcongr ?_*O^2
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR (by norm_num))
    linarith

end OracleCount.CLT
