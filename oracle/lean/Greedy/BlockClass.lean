import Greedy.BlockLine

/-!
# Blocks with a small slope

Let the line and the chord both be close to f on the block. If the chord is nearly flat, one bin is cheap
(`flat_env`). If its slope is small, bins of the length that balances bias and noise are cheap
(`crude_env`).
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount
open scoped Interval
noncomputable section
namespace GreedyBlock

open GreedyStuck

/-- The line is close to f on the block. -/
def Close (f : ℝ → ℝ) (P Q t : ℝ) (a β : ℝ) : Prop := (∫ x in P..Q, (f x - lineAt a β x)^2) ≤ t

theorem Covers.mono {f : ℝ → ℝ} {n : ℕ} {P Q : ℝ} {js : List ℕ} {Ok Ok' : ℝ → ℝ → Prop} {c : (Fin n → ℝ) → ℝ}
    (h : Covers f n P Q js Ok c) (hO : ∀ a β, Ok' a β → Ok a β) : Covers f n P Q js Ok' c :=
  Filter.Eventually.mono h fun _ hX a β hok => hX a β (hO a β hok)

/-- The slope of a close line, compared with half the slope of the chord. -/
theorem slope_range {f g : ℝ → ℝ} (hD : Dens f g) {P Q t b a β : ℝ} (h : P < Q) (hb : 0 ≤ b) (h48 : 48*t ≤ b^2*(Q-P)^3)
    (hr : (Q-P)^2*(∫ x in P..Q, (g x - chord f P Q)^2) ≤ t) (hl : Close f P Q t a β) : |β - chord f P Q| ≤ b := by
  have h1 := slope_close hD.cont h.le hl ((chord_err hD h).trans hr)
  have h3 : 0 < (Q-P)^3 := pow_pos (sub_pos.mpr h) 3
  exact abs_le_of_sq_le_sq (le_of_mul_le_mul_right (h1.trans h48) h3) hb

theorem flat_env : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n → ∀ P Q v t : ℝ, ∀ js : List ℕ,
    0 ≤ P → P < Q → Q ≤ 1 → (∀ x ∈ Icc P Q, f x ≤ v) → 1 ≤ n*v*(Q-P) → n*(chord f P Q)^2*(Q-P)^3 ≤ 4*v →
    3276800*(n*t) ≤ v → (Q-P)^2*(∫ x in P..Q, (g x - chord f P Q)^2) ≤ t →
    ∃ c : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ c X) ∧ Integrable c (iidLaw (densLaw f) n) ∧
      n*∫ X, c X ∂iidLaw (densLaw f) n ≤ C*v ∧ Covers f n P Q js (Close f P Q t) c := by
  obtain ⟨C, hC, H⟩ := flat
  refine ⟨3+C, by positivity, fun f g hD n hn P Q v t js hP hPQ hQ hv hnv hs ht hr => ?_⟩
  have hw : 0 < Q-P := sub_pos.mpr hPQ
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hv0 : 0 < v := by
    by_contra hc
    have : (n:ℝ)*v*(Q-P) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hn'.le (not_lt.mp hc)) hw.le
    linarith
  set b := √(v/(n*(Q-P)^3)) with hb
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b^2 = v/(n*(Q-P)^3) := Real.sq_sqrt (by positivity)
  have hb3 : b^2*(Q-P)^3 = v/n := by rw [hb2]; field_simp
  have ht' : 3276800*t ≤ v/n := by rw [le_div_iff₀ hn']; linarith
  have hvn : 0 < v/n := by positivity
  have hch : |chord f P Q| ≤ 2*b := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hb2, mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
  obtain ⟨c, c1, c2, c3, c4⟩ := H f g hD n hn P Q v b js hP hPQ hQ hv hnv
  refine ⟨c, c1, c2, c3.trans_eq ?_, c4.mono fun a β hl => ⟨?_, ?_⟩⟩
  · rw [mul_assoc (n:ℝ), hb3]; field_simp
  · have h1 := slope_range hD hPQ hb0 (by rw [hb3]; linarith) hr hl
    have h2 := abs_add_le (β - chord f P Q) (chord f P Q)
    rw [sub_add_cancel] at h2; linarith
  · unfold Close at hl; rw [hb3]; linarith

theorem slope_between {β β' b : ℝ} (h : |β'| = 2*b) (hb : 0 ≤ b) (h1 : |β-β'| ≤ b) : b ≤ |β| ∧ |β| ≤ 4*b := by
  have h2 := abs_add_le (β-β') β'
  have h3 := abs_add_le (β'-β) β
  rw [sub_add_cancel] at h2 h3
  rw [abs_sub_comm] at h3
  constructor <;> linarith

theorem crude_env : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n → ∀ P Q v t k T : ℝ, ∀ js : List ℕ,
    1 ∈ js → 0 ≤ P → P < Q → Q ≤ 1 → (∀ x ∈ Icc P Q, f x ≤ v) → 1 ≤ v → 0 < T → T^3 = n → 0 < k → k ≤ 1 →
    4*v ≤ n*(chord f P Q)^2*(Q-P)^3 → |chord f P Q| ≤ 2*k^3 →
    3276800*(n*t) ≤ v → (Q-P)^2*(∫ x in P..Q, (g x - chord f P Q)^2) ≤ t →
    ∃ c : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ c X) ∧ Integrable c (iidLaw (densLaw f) n) ∧
      n*∫ X, c X ∂iidLaw (densLaw f) n ≤ C*v*(k^2*((Q-P)*T)) ∧ Covers f n P Q js (Close f P Q t) c := by
  obtain ⟨C, hC, H⟩ := crude
  refine ⟨C, hC, fun f g hD n hn P Q v t k T js h1 hP hPQ hQ hv hv1 hT hT3 hk hk1 hs hsk ht hr => ?_⟩
  have hw : 0 < Q-P := sub_pos.mpr hPQ
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hv0 : 0 < v := by linarith
  set b := |chord f P Q|/2 with hb
  have hcb : |chord f P Q| = 2*b := by rw [hb]; ring
  have hc2 : (chord f P Q)^2 = 4*b^2 := by rw [← sq_abs, hcb]; ring
  have hb0' : 0 ≤ b := by positivity
  rw [hc2] at hs
  have hb0 : 0 < b := by
    rcases hb0'.eq_or_lt with h | h
    · rw [← h] at hs; norm_num at hs; linarith
    · exact h
  have hbk : b ≤ k^3 := by linarith
  set ω := (v/(n*b^2))^(1/3:ℝ) with hω
  have hq : 0 < v/(n*b^2) := by positivity
  have hω0 : 0 < ω := Real.rpow_pos_of_pos hq _
  have hω3 : ω^3 = v/(n*b^2) := by
    rw [hω, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num
  have hbal : n*b^2*ω^3 = v := by rw [hω3]; field_simp
  have hωw : ω ≤ Q-P := by
    refine le_of_pow_le_pow_left₀ three_ne_zero hw.le ?_
    rw [hω3, div_le_iff₀ (by positivity)]; linarith
  have hb1 : b ≤ 1 := hbk.trans (pow_le_one₀ hk.le hk1)
  have hnv : 1 ≤ n*v*ω := by
    by_contra hc
    have h2 : (n*v*ω)^3 < 1 := pow_lt_one₀ (by positivity) (not_le.mp hc) three_ne_zero
    have h3 : (n*v*ω)^3 = (n*v^2)^2/b^2 := by rw [mul_pow, hω3]; field_simp
    rw [h3, div_lt_one (by positivity)] at h2
    have h4 : 1 ≤ (n:ℝ)*v^2 := one_le_mul_of_one_le_of_one_le hn1 (one_le_pow₀ hv1)
    have h5 : 1 ≤ ((n:ℝ)*v^2)^2 := one_le_pow₀ h4
    have h6 : b^2 ≤ 1 := pow_le_one₀ hb0.le hb1
    linarith
  obtain ⟨c, c1, c2, c3, c4⟩ := H f g hD n hn P Q v b ω js h1 hP hPQ hQ hv hb0 hω0 hωw hnv hbal
  have hbω : b^2*ω^3 = v/n := by rw [eq_div_iff hn'.ne']; linarith
  refine ⟨c, c1, c2, c3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)), c4.mono fun a β hl => ?_⟩
  · rw [div_le_iff₀ hω0]
    have h2 : 1 ≤ k^2*T*ω := by
      by_contra hc
      have h3 : (k^2*T*ω)^3 < 1 := pow_lt_one₀ (by positivity) (not_le.mp hc) three_ne_zero
      have h4 : (k^2*T*ω)^3 = (k^3)^2*v/b^2 := by rw [mul_pow, mul_pow, hω3, hT3]; field_simp
      rw [h4, div_lt_one (by positivity)] at h3
      have h5 : b^2 ≤ (k^3)^2 := pow_le_pow_left₀ hb0.le hbk 2
      nlinarith [sq_nonneg (k^3)]
    calc Q-P = (Q-P)*1 := (mul_one _).symm
      _ ≤ (Q-P)*(k^2*T*ω) := mul_le_mul_of_nonneg_left h2 hw.le
      _ = _ := by ring
  · have h2 : 3276800*t ≤ v/n := by rw [le_div_iff₀ hn']; linarith
    have hvn : 0 < v/n := by positivity
    have h3 : v/n ≤ b^2*(Q-P)^3 := by rw [div_le_iff₀ hn']; linarith
    have h4 := slope_range hD hPQ hb0' (by linarith) hr hl
    obtain ⟨h5, h6⟩ := slope_between hcb hb0' h4
    unfold Close at hl
    exact ⟨h5, h6, by rw [hbω]; linarith⟩

end GreedyBlock
