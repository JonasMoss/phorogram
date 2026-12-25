module

public import TameBins.SurePrice
import Mathlib.Tactic

/-!
# The price of a flat piece

`flat_price`: a flat piece with `ν` observations in mean has a price `C ν ^ κ`, for each `κ > 2 / 3`.
For `ν ≤ n ^ (1 / 8)` the majorant is the local one of `flat_local`, cut off at `2 n ^ (1 / 8)`. For
other pieces it is a constant, by `weak_all`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk OracleCount.SharpCount
open OracleCount.LineCount hiding flat_piece

variable {f : ℝ → ℝ} {D S : Set ℝ} {n : ℕ} {u w κ x : ℝ}

theorem le_rpow_small (h0 : 0 ≤ x) (h1 : x ≤ 1) (hκ0 : 0 < κ) (hκ : κ ≤ 1) : x ≤ x ^ κ := by
  rcases h0.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hκ0.ne']
  · calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h h1 hκ

/-- A function of the observations in `S` does not see changes outside of `S`. -/
theorem sub_congr {i : Fin n} {X Y : Fin n → ℝ} (h : ∀ j, j ≠ i → X j = Y j) (hX : X i ∉ S)
    (hY : Y i ∉ S) (V : ∀ k, (Fin k → ℝ) → ℝ) :
    V _ (sub u w (inside X S) X) = V _ (sub u w (inside Y S) Y) := by
  have h1 : inside X S = inside Y S := by
    ext j
    rw [mem_inside, mem_inside]
    by_cases hj : j = i
    · subst hj; exact iff_of_false hX hY
    · rw [h j hj]
  have h2 : ∀ A : Finset (Fin n), i ∉ A → sub u w A X = sub u w A Y := fun A hA => by
    funext j
    have h3 : A.orderEmbOfFin rfl j ≠ i := fun h3 => hA (h3 ▸ Finset.orderEmbOfFin_mem A rfl j)
    simp only [sub, h _ h3]
  rw [h2 _ fun h3 => hX (mem_inside.1 h3), h1]

/-- The cut-off majorant is local. -/
theorem local_cut (hn : 0 < n) (V : ∀ k, (Fin k → ℝ) → ℝ) : Local n S 3 fun X : Fin n → ℝ =>
    min (max (V _ (sub u w (inside X S) X)) 0) (2 * cut n) + max ((tally X S : ℝ) - 2 * cut n) 0 := by
  intro i X Y h
  have hc := one_le_cut hn
  have h1 := tally_change h S
  by_cases h2 : X i ∉ S ∧ Y i ∉ S
  · have h3 := sub_congr h h2.1 h2.2 V (u := u) (w := w)
    rw [wt, indicator_of_notMem h2.1, indicator_of_notMem h2.2] at h1
    simp only [wt, indicator_of_notMem h2.1, indicator_of_notMem h2.2, h3]
    have : max ((tally X S : ℝ) - 2 * cut n) 0 ≤ max ((tally Y S : ℝ) - 2 * cut n) 0 :=
      max_le_max (by linarith) le_rfl
    linarith
  have h4 : 1 ≤ wt S 1 (X i) + wt S 1 (Y i) := by
    have k1 : ∀ x, 0 ≤ wt S 1 x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
    by_cases h5 : X i ∈ S
    · have := k1 (Y i); rw [wt, indicator_of_mem h5]; linarith
    · have h6 : Y i ∈ S := by by_contra h6; exact h2 ⟨h5, h6⟩
      have := k1 (X i); rw [wt] at this ⊢; rw [indicator_of_mem h6]; linarith
  have h5 : ∀ x, wt S 3 x = 3 * wt S 1 x := fun x => by
    by_cases h : x ∈ S <;> simp [wt, h]
  simp only [h5]
  set q := wt S 1 (X i) + wt S 1 (Y i)
  have h6 : max ((tally X S : ℝ) - 2 * cut n) 0 ≤ max ((tally Y S : ℝ) - 2 * cut n) 0 + q :=
    max_le (by linarith [le_max_left ((tally Y S : ℝ) - 2 * cut n) 0])
      (by linarith [le_max_right ((tally Y S : ℝ) - 2 * cut n) 0])
  have h7 : min (max (V _ (sub u w (inside X S) X)) 0) (2 * cut n) ≤
      min (max (V _ (sub u w (inside Y S) Y)) 0) (2 * cut n) + 2 * cut n := by
    have : 0 ≤ min (max (V _ (sub u w (inside Y S) Y)) 0) (2 * cut n) :=
      le_min (le_max_right _ _) (by linarith)
    linarith [min_le_right (max (V _ (sub u w (inside X S) X)) 0) (2 * cut n)]
  have h8 : 2 * cut n + q ≤ cut n * (3 * wt S 1 (X i) + 3 * wt S 1 (Y i)) := by
    rw [← mul_add]
    change _ ≤ cut n * (3 * q)
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 h4)]
  linarith

/-- Few observations: the local majorant. -/
theorem local_price : ∃ C : ℝ, 0 < C ∧ ∀ {D : Set ℝ} {f : ℝ → ℝ}, Density f → D.OrdConnected →
    ∀ u w, Good f u w → ∀ n : ℕ, 0 < n → 1 ≤ size f n u w → size f n u w ≤ cut n →
      Price D f n (Ico u (u + w)) (Ico u (u + w)) (C * size f n u w ^ (2 / 3 : ℝ)) 3 := by
  obtain ⟨C, hC, h1⟩ := flat_local
  refine ⟨5 * C + 2, by positivity, fun {D f} hf hD u w hg n hn hν hνc => ?_⟩
  have hW := hg.win hf
  obtain ⟨V, V1, V2, V3, V4⟩ := h1 hf hD u w _ hW hg.flat n hν
  have := hf.tail
  have hc := one_le_cut hn
  set S := Ico u (u + w)
  obtain ⟨m1, m2, m3, m4⟩ := tally_moments (n := n) (ν := tailLaw f) (S := S) measurableSet_Ico
  rw [hg.real hf] at m2 m3 m4
  have hsz : (n : ℝ) * ∫ x in u..u + w, f x = size f n u w := rfl
  rw [hsz] at V2
  set ν := size f n u w
  have hν0 : 0 < ν := by linarith
  set R := ν ^ (2 / 3 : ℝ)
  have hR : 1 ≤ R := Real.one_le_rpow hν (by norm_num)
  have hR0 : 0 < R := by linarith
  have hR2 : ν / R ≤ R := by
    rw [div_le_iff₀ hR0]
    calc ν = ν ^ (1 : ℝ) := (Real.rpow_one ν).symm
      _ ≤ ν ^ (2 / 3 + 2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hν (by norm_num)
      _ = R * R := Real.rpow_add hν0 _ _
  let b (k : ℕ) : ℝ := C * (R + R / ν * k + 1 + ((k : ℝ) - ν) ^ 2 / R)
  have hb : ∀ k : ℕ, C * ((k : ℝ) ^ (2 / 3 : ℝ) + 1 + ((k : ℝ) - ν) ^ 2 / R) ≤ b k := fun k => by
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have h2 : (k : ℝ) ^ (2 / 3 : ℝ) ≤ R + R / ν * k := by
      rcases le_total (k : ℝ) ν with h | h
      · have := Real.rpow_le_rpow (Nat.cast_nonneg k) h (show (0 : ℝ) ≤ 2 / 3 by norm_num)
        have h3 : 0 ≤ R / ν * k := by positivity
        linarith
      · have h3 : 1 ≤ (k : ℝ) / ν := (one_le_div hν0).2 h
        have h4 : ((k : ℝ) / ν) ^ (2 / 3 : ℝ) ≤ k / ν := by
          calc _ ≤ ((k : ℝ) / ν) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h3 (by norm_num)
            _ = _ := Real.rpow_one _
        have h5 : (k : ℝ) ^ (2 / 3 : ℝ) = R * ((k : ℝ) / ν) ^ (2 / 3 : ℝ) := by
          rw [← Real.mul_rpow hν0.le (by positivity), mul_div_cancel₀ _ hν0.ne']
        rw [h5]
        have := mul_le_mul_of_nonneg_left h4 hR0.le
        have h6 : R * (k / ν) = R / ν * k := by ring
        linarith
    linarith
  obtain ⟨i1, i2⟩ := sub_integral (n := n) hW.piece hf V1 fun k => (V2 k).trans (hb k)
  rw [← samples_eq_tail] at i1 i2 m1 m2 m3 m4
  have := hf.prob_samples n
  have e1 : ∫ X : Fin n → ℝ, b (tally X S) ∂samples f n ≤ 5 * C * R := by
    have j1 : Integrable (fun X : Fin n → ℝ => R + R / ν * (tally X S : ℝ) + 1) (samples f n) :=
      ((integrable_const R).add (m1.const_mul (R / ν))).add (integrable_const 1)
    have j2 : ∫ X : Fin n → ℝ, (R + R / ν * (tally X S : ℝ) + 1) ∂samples f n = R + R + 1 := by
      have k1 : Integrable (fun X : Fin n → ℝ => R + R / ν * (tally X S : ℝ)) (samples f n) :=
        (integrable_const R).add (m1.const_mul (R / ν))
      rw [integral_add k1 (integrable_const 1),
        integral_add (integrable_const R) (m1.const_mul (R / ν)), integral_const_mul, m2]
      simp [div_mul_cancel₀ _ hν0.ne']
    simp only [b]
    rw [integral_const_mul, integral_add j1 (m3.div_const R), integral_div, j2]
    have j3 := div_le_div_of_nonneg_right m4 hR0.le
    rw [mul_div_assoc] at j3
    nlinarith [mul_le_mul_of_nonneg_left (show R + R + 1 + (∫ X : Fin n → ℝ,
      ((tally X S : ℝ) - ν) ^ 2 ∂samples f n) / R ≤ 5 * R by linarith) hC.le]
  have i3 : Integrable (fun X : Fin n → ℝ => max ((tally X S : ℝ) - 2 * cut n) 0) (samples f n) :=
    (m1.sub (integrable_const _)).sup (integrable_const 0)
  have i4 : ∫ X : Fin n → ℝ, max ((tally X S : ℝ) - 2 * cut n) 0 ∂samples f n ≤ 2 := by
    refine (integral_mono i3 (m3.div_const ν) fun X => ?_).trans ?_
    · refine max_le ?_ (by positivity)
      rw [le_div_iff₀ hν0]
      set N := (tally X S : ℝ)
      rcases le_total N (2 * cut n) with h | h
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hν0.le).trans (sq_nonneg _)
      · nlinarith
    · rw [integral_div, div_le_iff₀ hν0]; exact m4
  have i5 : Integrable (fun X : Fin n → ℝ => min (max (V _ (sub u w (inside X S) X)) 0)
      (2 * cut n)) (samples f n) := (i1.sup (integrable_const 0)).inf (integrable_const _)
  refine ⟨measurableSet_Ico, _, i5.add i3, fun X => add_nonneg (le_min (le_max_right _ _)
    (by linarith)) (le_max_right _ _), ?_, local_cut hn V, ?_⟩
  · have e2 : ∫ X : Fin n → ℝ, min (max (V _ (sub u w (inside X S) X)) 0) (2 * cut n)
        ∂samples f n ≤ ∫ X : Fin n → ℝ, V _ (sub u w (inside X S) X) ∂samples f n := by
      refine integral_mono_ae i5 i1 ?_
      filter_upwards [sub_ae (n := n) hW.piece hf V3] with X hX
      exact (min_le_left _ _).trans (max_le le_rfl hX)
    refine (integral_add i5 i3).trans_le ?_
    have := e2.trans (i2.trans e1)
    nlinarith
  · have h2 : (samples f n).real {X | ¬AtMost D f S
        (min (max (V _ (sub u w (inside X S) X)) 0) (2 * cut n) +
          max ((tally X S : ℝ) - 2 * cut n) 0) X} = 0 := by
      rw [measureReal_eq_zero_iff, ← nonpos_iff_eq_zero, ← measure_empty (μ := samples f n)]
      refine measure_mono_ae ?_
      filter_upwards [V4] with X ⟨τ, hτ, hX⟩ (h3 : ¬_)
      refine (h3 ⟨τ, hτ, fun B hB => ?_⟩).elim
      have h4 := hX B hB
      have h5 : (meets X B S : ℝ) ≤ tally X S := by exact_mod_cast meets_le_tally hB.1.1 S
      have h6 := le_max_left (V _ (sub u w (inside X S) X)) 0
      rcases le_total (max (V _ (sub u w (inside X S) X)) 0) (2 * cut n) with h7 | h7
      · rw [min_eq_left h7]; linarith [le_max_right ((tally X S : ℝ) - 2 * cut n) 0]
      · rw [min_eq_right h7]; linarith [le_max_left ((tally X S : ℝ) - 2 * cut n) 0]
    refine h2.trans_le (mul_nonneg (by positivity) (integral_nonneg fun x => indicator_nonneg
      (fun _ _ => by norm_num) _))

/-- **The price of a flat piece.** -/
theorem flat_price (hκ : 2 / 3 < κ) (hκ1 : κ ≤ 1) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (D : Set ℝ) (f : ℝ → ℝ), Density f → D.OrdConnected → ∀ u w, Good f u w →
      Price D f n (Ico u (u + w)) (Ico u (u + w)) (C * size f n u w ^ κ) 3 := by
  obtain ⟨C₁, hC₁, h1⟩ := local_price
  obtain ⟨C₂, c, ν₀, hC₂, hc, hν₀, h2⟩ := weak_all hκ
  refine ⟨C₁ + C₂ + 1, by positivity, ?_⟩
  filter_upwards [exp_pow_le 3 (show 0 < c / 8 by positivity) one_pos,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop ν₀, eventually_gt_atTop 0]
    with n hexp hcut hn D f hf hD u w hg
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcut : ν₀ ≤ cut n := hcut
  have hreal := hg.real hf n
  have hν0 : 0 ≤ size f n u w := by rw [← hreal]; positivity
  set ν := size f n u w with hν
  have hp : 0 ≤ ν ^ κ := by positivity
  rcases le_or_gt ν 1 with h3 | h3
  · refine (price_tally hf D hn measurableSet_Ico).weaken hf subset_rfl zero_le_one (by norm_num) ?_
    rw [hreal]
    refine (le_rpow_small hν0 h3 (by linarith) hκ1).trans (le_mul_of_one_le_left hp (by linarith))
  rcases le_or_gt ν (cut n) with h4 | h4
  · refine (h1 hf hD u w hg n hn h3.le h4).weaken hf subset_rfl (by norm_num) le_rfl ?_
    have h5 := Real.rpow_le_rpow_of_exponent_le h3.le hκ.le
    calc _ ≤ C₁ * ν ^ κ := by gcongr
      _ ≤ _ := by gcongr; linarith
  have := hf.prob_samples n
  have := hf.tail
  refine ⟨measurableSet_Ico, fun _ => C₂ * ν ^ κ, integrable_const _, fun _ => by positivity,
    ?_, fun i X Y _ => ?_, ?_⟩
  · simp only [integral_const, probReal_univ, one_smul]; gcongr; linarith
  · refine le_add_of_nonneg_right (mul_nonneg (cut_nonneg n) (add_nonneg ?_ ?_)) <;>
      exact indicator_nonneg (fun _ _ => by norm_num) _
  · refine (h2 D f hf hD u w hg n (hcut.trans h4.le)).trans ?_
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul]
    have h5 : (tailLaw f).real (Ico u (u + w)) = ν / n := by rw [← hreal]; field_simp
    have h6 : (n : ℝ) ^ (c / 8) ≤ ν ^ c := by
      have := Real.rpow_le_rpow (cut_nonneg n) h4.le hc.le
      rwa [cut, ← Real.rpow_mul hn0.le, one_div_mul_eq_div] at this
    rw [h5]
    calc Real.exp (-(ν ^ c)) ≤ Real.exp (-(1 * (n : ℝ) ^ (c / 8))) :=
          Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / (n : ℝ) ^ 3 := hexp
      _ ≤ 3 * ν / (n : ℝ) ^ 3 := by gcongr; linarith
      _ = _ := by field_simp

end TameBins.Sure
