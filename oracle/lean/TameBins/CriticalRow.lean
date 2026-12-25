module

public import TameBins.CriticalRowBound
import Mathlib.Tactic

/-!
# One cell and a row of cells

Lemmas 4 and 5 of `oracle/notes/contents-critical.md`. The law (U) holds in a cell outside of a set
of samples with small probability. On this set the tail lemma bounds the count in mean.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails
namespace Row
open OracleCount OracleCount.LineCount OracleCount.SharpCount TameBins.Sparse.Ends CritShape

variable {n : ℕ} {f : ℝ → ℝ} {D : Set ℝ} {e : End} {ε v : ℝ}

/-- The law (U) for one fit, for the count by the last observation. -/
theorem count_inside {X : Fin n → ℝ} {B : Bins} {k : ℕ} (hB : LineFit X B)
    (hX : ∀ i, X i ≠ cellLeft e v ∧ X i ≠ cellLeft e v + cellLen e v)
    (h : InsideLaw f (cellLeft e v) (cellLen e v)
      (ε * ∫ x in cellLeft e v..cellLeft e v + cellLen e v, rate f x) k X B) :
    |(lastCount X B (strip e v (v + step)) k : ℝ) -
      countC * mass₀ k * weightOf f n (strip e v (v + step))| ≤
        2 + ε * weightOf f n (strip e v (v + step)) := by
  obtain ⟨b1, b2⟩ := cell_between e v
  have h1 := lastCount_inside (k := k) hB hX b1 b2
  rw [InsideLaw, cell_integral] at h
  have h2 : |(fitCount X (insideBins B (cellLeft e v) (cellLeft e v + cellLen e v)) k : ℝ) -
      countC * mass₀ k * weightOf f n (strip e v (v + step))| ≤
        ε * weightOf f n (strip e v (v + step)) := by
    rcases k with _ | k
    · refine le_of_eq_of_le (congrArg _ ?_) (h.1.trans_eq ?_)
      · simp only [fitCount, mass₀, weightOf, ite_true]; ring
      · rw [weightOf]; ring
    · refine le_of_eq_of_le (congrArg _ ?_) ((h.2 k k.lt_succ_self).trans_eq ?_)
      · simp only [fitCount, mass₀, weightOf, Nat.add_one_ne_zero, ite_false]; ring
      · rw [weightOf]; ring
  linarith [abs_sub_le (lastCount X B (strip e v (v + step)) k : ℝ)
    (fitCount X (insideBins B (cellLeft e v) (cellLeft e v + cellLen e v)) k)
    (countC * mass₀ k * weightOf f n (strip e v (v + step)))]

/-- The sizes of a far cell: with `P = (n ψ)^(2/3)`, the numbers of observations and of bins. -/
theorem sizes (hf : Shape f) (hl : LogShape f) {p : ℝ} (hv : Live f e)
    (hp : HasLim f e (p : EReal)) : ∀ᶠ v in atTop, ∀ n : ℕ, 0 < n * e.psi f v →
      IntegrableOn (rate f) (strip e v (v + step)) ∧
      step / 2 * (n * e.psi f v) ≤ n * ∫ x in strip e v (v + step), f x ∧
      n * (∫ x in strip e v (v + step), f x) ≤ n * e.psi f v ∧
      step / 2 * (n * e.psi f v) ^ (2 / 3 : ℝ) ≤ weightOf f n (strip e v (v + step)) := by
  obtain ⟨h1, h2⟩ := cell_size f hf hl e p hv hp
  have hst := step_pos
  filter_upwards [h1.eventually_const_lt (half_lt_self hst), h1.eventually_lt_const step_lt,
    h2.eventually_const_lt (half_lt_self hst)] with v h3 h4 h5 n h6
  have hn : 0 < (n : ℝ) := pos_of_mul_pos_left h6 (psi_nonneg hf.density e v)
  have hψ : 0 < e.psi f v := pos_of_mul_pos_right h6 hn.le
  have hψ' := Real.rpow_pos_of_pos hψ (2 / 3)
  rw [lt_div_iff₀ hψ] at h3
  rw [div_lt_one hψ] at h4
  rw [lt_div_iff₀ hψ'] at h5
  refine ⟨?_, ?_, by gcongr, ?_⟩
  · refine not_imp_comm.1 integral_undef (ne_of_gt ?_)
    exact lt_trans (by positivity) h5
  · rw [mul_left_comm]; gcongr
  · rw [Real.mul_rpow hn.le hψ.le, weightOf, mul_left_comm]; gcongr

/-- **Lemma 4 (one cell).** -/
theorem cell (h : CellGoal) (ht : TailGoal) (hf : Shape f) (hl : LogShape f)
    (hD : IsDomain f D) {p : ℝ} (hv : Live f e) (hp : HasLim f e (p : EReal))
    {η : ℝ} (hη : 0 < η) (k : ℕ) : ∃ Λ v₀ : ℝ, ∀ (n : ℕ) (v : ℝ), v₀ ≤ v → Λ ≤ n * e.psi f v →
      IntegrableOn (rate f) (strip e v (v + step)) ∧
      BoundD D f n (fun X B => |(lastCount X B (strip e v (v + step)) k : ℝ) -
          countC * mass₀ k * weightOf f n (strip e v (v + step))|)
        (η * weightOf f n (strip e v (v + step))) := by
  have hd := hf.density
  have hst := step_pos
  have hκ := countC_pos
  obtain ⟨C, ν₀, hC, ht⟩ := ht (η * step / 8) (by positivity)
  set c := 2 / step * C + countC with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨Λ₁, v₁, h1⟩ := h f D hf hl hD e p hv hp (η / 4) (η / 4 / c) (by positivity)
    (by positivity) k
  obtain ⟨v₂, h2⟩ := eventually_atTop.1 ((sizes hf hl hv hp).and (cell_flat f hf hl e p hv hp))
  obtain ⟨Λ₂, h3, h4, h5, h6⟩ := (((tendsto_rpow_atTop
    (show (0 : ℝ) < 2 / 3 by norm_num)).eventually_ge_atTop (16 / (η * step))).and ((eventually_ge_atTop Λ₁).and ((eventually_ge_atTop (2 / step * ν₀)).and
      (eventually_gt_atTop 0)))).exists
  refine ⟨Λ₂, max v₁ v₂, fun n v hv0 hΛ => ?_⟩
  obtain ⟨g1, g2, g3⟩ := h2 v ((le_max_right _ _).trans hv0)
  have hnψ := h6.trans_le hΛ
  obtain ⟨k1, k2, k3, k4⟩ := g1 n hnψ
  refine ⟨k1, ?_⟩
  set S := strip e v (v + step) with hS
  set w := weightOf f n S with hw
  set P := (n * e.psi f v) ^ (2 / 3 : ℝ) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hnψ _
  have hPw : P ≤ 2 / step * w := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hst]; linarith
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) k4
  have hw2 : 2 ≤ η / 4 * w := by
    have h7 : 16 / (η * step) ≤ P := h3.trans (Real.rpow_le_rpow h6.le hΛ (by norm_num))
    rw [div_le_iff₀ (by positivity)] at h7
    have h8 := mul_le_mul_of_nonneg_left k4 hη.le
    linarith
  rw [cell_integral] at g2
  have hν0 : 0 ≤ n * ∫ x in S, f x := mul_nonneg n.cast_nonneg (integral_nonneg hd.nonneg)
  have hν : (n * ∫ x in S, f x) ^ (2 / 3 : ℝ) ≤ P := Real.rpow_le_rpow hν0 k3 (by norm_num)
  obtain ⟨U, u1, u2, u3, u4⟩ := ht f D hd hD _ _ _ g2 g3 n (by
    refine le_trans ?_ k2
    have h7 := mul_le_mul_of_nonneg_left (h5.trans hΛ) (half_pos hst).le
    refine le_of_eq_of_le ?_ h7
    field_simp)
  have h7 := h1 n v ((le_max_left _ _).trans hv0) (h4.trans hΛ)
  have := hd.prob_samples n
  set E := {X : Fin n → ℝ | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
    InsideLaw f (cellLeft e v) (cellLen e v)
      (η / 4 * ∫ x in cellLeft e v..cellLeft e v + cellLen e v, rate f x) k X B}
  set H := toMeasurable (samples f n) E
  have hH : MeasurableSet H := measurableSet_toMeasurable _ _
  have hHm : (samples f n).real H ≤ η / 4 / c := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [measure_toMeasurable]; exact h7
  have i1 : Integrable (H.indicator fun _ => c * w) (samples f n) :=
    (integrable_const _).indicator hH
  have i2 : Integrable (fun X => H.indicator (fun _ => c * w) X + U X) (samples f n) := i1.add u2
  refine ⟨fun X => (2 + η / 4 * w) + (H.indicator (fun _ => c * w) X + U X), fun X => ?_,
    (integrable_const _).add i2, ?_, ?_⟩
  · have := indicator_nonneg (s := H) (f := fun _ : Fin n → ℝ => c * w)
      (fun _ _ => by positivity) X
    have := u1 X
    positivity
  · beta_reduce
    rw [integral_add (integrable_const _) i2, integral_add i1 u2, integral_const,
      probReal_univ, one_smul, integral_indicator hH, setIntegral_const, smul_eq_mul]
    have h8 : (samples f n).real H * (c * w) ≤ η / 4 * w := by
      refine (mul_le_mul_of_nonneg_right hHm (by positivity)).trans_eq ?_
      field_simp
    have h9 : η * step / 8 * (n * ∫ x in S, f x) ^ (2 / 3 : ℝ) ≤ η / 4 * w := by
      refine (mul_le_mul_of_nonneg_left (hν.trans hPw) (by positivity)).trans_eq ?_
      field_simp; ring
    linarith
  · have h8 : ∀ᵐ X ∂samples f n, ∀ i,
        X i ≠ cellLeft e v ∧ X i ≠ cellLeft e v + cellLen e v :=
      ae_samples hd n (P := fun x => x ≠ cellLeft e v ∧ x ≠ cellLeft e v + cellLen e v)
        (((measure_eq_zero_iff_ae_notMem.1 (measure_singleton (cellLeft e v))).and
          (measure_eq_zero_iff_ae_notMem.1 (measure_singleton
            (cellLeft e v + cellLen e v)))).mono fun x hx _ => hx)
    filter_upwards [u4, h8] with X ⟨τ, hτ, h9⟩ h10
    by_cases hXH : X ∈ H
    · refine ⟨τ, hτ, fun B hB => ?_⟩
      have h11 := h9 B hB
      have h12 : (lastCount X B S k : ℝ) ≤
          meets X B (Ico (cellLeft e v) (cellLeft e v + cellLen e v)) := by
        refine Nat.cast_le.2 (lastCount_le fun i hi => ?_)
        have h12 := (cell_between e v).2 hi
        exact ⟨h12.1, h12.2.lt_of_ne (h10 i).2⟩
      have h13 := mul_le_mul_of_nonneg_left (hν.trans hPw) hC
      obtain ⟨m0, m1⟩ := mass_bounds k
      have h14 : countC * mass₀ k * w ≤ countC * w := by
        rw [mul_assoc]; gcongr; exact mul_le_of_le_one_left hw0.le m1
      have h15 : 0 ≤ countC * mass₀ k * w := by positivity
      have h16 : (0 : ℝ) ≤ lastCount X B S k := Nat.cast_nonneg _
      have h17 : c * w = C * (2 / step * w) + countC * w := by rw [hc]; ring
      have h18 := u1 X
      have h19 : 0 ≤ C * (2 / step * w) := by positivity
      rw [indicator_of_mem hXH, abs_le]
      constructor <;> linarith
    · have h11 : X ∉ E := fun h => hXH (subset_toMeasurable _ _ h)
      obtain ⟨τ', hτ', h12⟩ := not_not.1 h11
      refine ⟨τ', hτ', fun B hB => ?_⟩
      have h13 := count_inside hB.1.1 h10 (h12 B hB)
      rw [indicator_of_notMem hXH]
      linarith [u1 X]

end Row

open Row CritShape OracleCount.SharpCount in
/-- **Lemma 5 (a row of cells).** The errors of the cells add up. -/
theorem row_of (h : CellGoal) (ht : TailGoal) : RowGoal := by
  intro f D hf hl hD e p hv hp η hη k
  obtain ⟨Λ, v₀, h1⟩ := cell h ht hf hl hD hv hp hη k
  refine ⟨Λ, v₀, fun n J v hv0 hJ => ?_⟩
  suffices h : IntegrableOn (rate f) (strip e v (v + J * step)) ∧
      BoundD D f n (fun X B => |(lastCount X B (strip e v (v + J * step)) k : ℝ) -
          countC * mass₀ k * weightOf f n (strip e v (v + J * step))|)
        (η * weightOf f n (strip e v (v + J * step))) from h.2
  have hst := step_pos
  induction J with
  | zero =>
    have h0 : strip e v (v + (0 : ℕ) * step) = ∅ := by simp [strip]
    simp only [h0]
    exact ⟨integrableOn_empty, by simpa [lastCount_empty, weightOf] using bound_zero⟩
  | succ J ih =>
    obtain ⟨i1, b1⟩ := ih fun j hj => hJ j (hj.trans J.lt_succ_self)
    have hJ0 : 0 ≤ J * step := by positivity
    obtain ⟨i2, b2⟩ := h1 n (v + J * step) (by linarith) (hJ J J.lt_succ_self)
    have e1 : v + (J + 1 : ℕ) * step = v + J * step + step := by push_cast; ring
    obtain ⟨e2, e3⟩ := strip_union (e := e) (show v ≤ v + J * step by linarith)
      (show v + J * step ≤ v + J * step + step by linarith)
    rw [e1, e2, weight_union e3 (measurableSet_strip _ _ _) i1 i2]
    refine ⟨i1.union i2, bound_mono (bound_add b1 b2) (fun X B => ?_) (mul_add _ _ _).ge⟩
    rw [lastCount_union e3]
    refine le_of_eq_of_le (congrArg _ ?_) (abs_add_le _ _)
    push_cast; ring

end TameBins.Profile.Tails
