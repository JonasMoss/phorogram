import SampleTree.Density.Hide
import SampleTree.Density.Parseval

/-! # Random signs at all places and at the fine scales

One independent sign for each long interval, and one for f - f̄_Q on each interval Q of length about 1/n. -/

open MeasureTheory Set
noncomputable section
namespace SampleTree

variable {ν M : ℝ} {f : ℝ → ℝ} {N : ℕ}

lemma step_smul (k : ℝ) (I : Node) (f : ℝ → ℝ) : step I (fun x => k * f x) = k * step I f := by
  induction I generalizing f with
  | nil =>
    have : ∀ c, half c (fun x => k * f x) = fun x => k * half c f x := fun c => by cases c <;> rfl
    rw [step, step, this, this, avg_smul, avg_smul]; ring
  | cons c I ih =>
    have : half c (fun x => k * f x) = fun x => k * half c f x := by cases c <;> rfl
    rw [step, this, ih]; rfl

lemma two_signs {T : ℝ} (h0 : 0 ≤ T) (h1 : T ≤ 1/32) :
    Real.exp (2*T) + Real.exp (-(2*T)) + (Real.exp (-(2*T)) + Real.exp (2*T)) ≤ 2^2 * Real.exp (T/16) := by
  have hc : Real.cosh (2 * T) ≤ Real.exp (T / 16) := by
    refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.2 ?_)
    nlinarith
  rw [Real.cosh_eq] at hc; linarith

/-- The energy of the signs, in units of 1/n. -/
def signEnergy (M : ℝ) (N : ℕ) (ν : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ I ∈ words N, min 1 (wt ν f I ^ 2)) / 144 + ν * res N f / (64 * M^2)

lemma signs_prior (hM : 1 ≤ M) (N : ℕ) (ν : ℝ) (f : ℝ → ℝ) (h1 : 2^N ≤ ν) (h2 : ν ≤ 2 * 2^N) (hf : Bd f)
    (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ M) :
    DPrior 1 ν f (signEnergy M N ν f) (Real.exp (signEnergy M N ν f / 16))
      (Icc (-(1/8 + 1/12 * slack ν)) (1/8 + 1/12 * slack ν)) := by
  have hM0 : 0 < M := by linarith
  induction N generalizing ν f with
  | zero =>
    simp only [pow_zero, mul_one] at h1 h2
    obtain ⟨m0, m1⟩ := avg_mem hf f0 f1
    obtain ⟨d0, -⟩ := slack_mem h1
    set g : ℝ → ℝ := fun x => 1/(8*M) * (f x - avg f) with hg
    have bg : Bd g := (hf.sub (.const _)).smul _
    have g1 : ∀ x, |g x| ≤ 1/8 := fun x => by
      rw [hg, abs_mul, abs_of_pos (by positivity), ← le_div_iff₀' (by positivity)]
      refine (abs_le.2 ⟨by linarith [f0 x], by linarith [f1 x]⟩ : |f x - avg f| ≤ M).trans (le_of_eq (by field_simp))
    have gm : avg g = 0 := by rw [hg, avg_smul, avg_sub hf (.const _), avg_const, sub_self, mul_zero]
    have gs : ∀ I, step I g = 1/(8*M) * step I f := fun I => by
      rw [hg, step_smul, step_congr (t := -avg f) (fun x _ => by ring) hf]
    have gE : ν * avg (fun x => g x ^ 2) = signEnergy M 0 ν f := by
      have : ∀ x, g x ^ 2 = (1/(8*M))^2 * (f x - avg f)^2 := fun x => by rw [hg]; ring
      simp only [this, signEnergy, words, res, Finset.sum_empty]
      rw [avg_smul]; field_simp; ring
    have gT : ν * avg (fun x => g x ^ 2) ≤ 1/32 := by
      have : avg (fun x => g x ^ 2) ≤ 1/64 := (avg_mono bg.sq (.const _) fun x => by
        have := sq_le_sq.2 ((g1 x).trans (le_abs_self _)); linarith).trans_eq (avg_const _)
      nlinarith [avg_nonneg (f := fun x => g x ^ 2) fun x => sq_nonneg _]
    have gT0 : 0 ≤ ν * avg (fun x => g x ^ 2) := mul_nonneg (by linarith) (avg_nonneg fun x => sq_nonneg _)
    let s : Bool → ℝ := fun k => if k then 1 else -1
    have hs : ∀ k, |s k| = 1 := fun k => by cases k <;> simp [s]
    refine ⟨Bool, inferInstance, inferInstance, fun k x => s k * g x, fun k x => s k * g x, fun k => (bg.smul _).1,
      fun k x => abs_le.1 (by rw [abs_mul, hs, one_mul]; linarith [g1 x]), fun k => by rw [avg_smul, gm, mul_zero],
      fun k I => ?_, fun k => .refl, fun k => by rw [avg_smul, gm, mul_zero], fun k => ?_, ?_⟩
    · rw [step_smul, abs_mul, hs, one_mul, gs, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).2 (by linarith))
    · rw [← gE]; congr 2; funext x; cases k <;> simp [s]
    · have e : ∀ k l, avg (fun x => s k * g x * (s l * g x)) = s k * s l * avg fun x => g x ^ 2 := fun k l => by
        rw [← avg_smul]; congr 1; funext x; ring
      simp only [e, ← gE, Fintype.sum_bool, Fintype.card_bool]
      have := two_signs gT0 gT
      convert this using 2
      all_goals simp [s, mul_assoc]
  | succ N ih =>
    rw [pow_succ] at h1 h2
    have hp2 : (1:ℝ) ≤ 2^N := one_le_pow₀ one_le_two
    have hν0 : 0 < ν := by linarith
    have g0 : ∀ b x, 0 ≤ half b f x := fun b x => by cases b <;> exact f0 _
    have g1 : ∀ b x, half b f x ≤ M := fun b x => by cases b <;> exact f1 _
    have i1 := ih (ν/2) (half false f) (by linarith) (by linarith) (hf.half _) (g0 _) (g1 _)
    have i2 := ih (ν/2) (half true f) (by linarith) (by linarith) (hf.half _) (g0 _) (g1 _)
    obtain ⟨d0, d1⟩ := slack_mem (ν := ν/2) (by linarith)
    obtain ⟨d2, d3⟩ := slack_mem (ν := ν) (by linarith)
    set T := min 1 (wt ν f [] ^ 2) / 144 with hT
    have t0 : 0 ≤ min 1 (wt ν f [] ^ 2) := le_min zero_le_one (sq_nonneg _)
    have t1 := min_le_left 1 (wt ν f [] ^ 2)
    have t2 := min_le_right 1 (wt ν f [] ^ 2)
    have hT0 : 0 ≤ T := by positivity
    have hr : ν * Real.sqrt (T/ν) ^ 2 = T := by rw [Real.sq_sqrt (by positivity)]; field_simp
    have hb : |Real.sqrt (T/ν)| ≤ 1/12 * (1 / Real.sqrt ν) := by
      have := abs_le_of_mul_sq (r := 12 * Real.sqrt (T/ν)) hν0 (by rw [mul_pow, mul_left_comm, hr]; linarith)
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 12)] at this; linarith
    have hle : |Real.sqrt (T/ν)| ≤ |step [] f| := by
      refine sq_le_sq.1 (le_of_mul_le_mul_left ?_ hν0)
      rw [hr, ← wt_nil hν0.le]; linarith
    have hsl := slack_half hν0 (by norm_num : (0:ℝ) ≤ 1/12)
    let t : Bool → ℝ := fun k => if k then Real.sqrt (T/ν) else -Real.sqrt (T/ν)
    have ht : ∀ k, |t k| = |Real.sqrt (T/ν)| := fun k => by cases k <;> simp [t]
    have hin : ∀ (r : ℝ), |r| ≤ 1/12 * (1 / Real.sqrt ν) → ∀ y ∈ Icc (-(1/8 + 1/12 * slack (ν/2))) (1/8 + 1/12 * slack (ν/2)),
        r + y ∈ Icc (-(1/8 + 1/12 * slack ν)) (1/8 + 1/12 * slack ν) := fun r hr y hy => by
      obtain ⟨a, b⟩ := abs_le.1 hr
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have := DPrior.join (c := 1) (ν := ν) (f := f) (κ := Bool) (t := t) (T := T) (Y := Real.exp (T/16)) (K := 1)
      (B := Icc (-(1/8 + 1/12 * slack ν)) (1/8 + 1/12 * slack ν))
      (fun k => by rw [← sq_abs, ht, sq_abs, hr]) (fun k => (ht k).trans_le hle) ?_ i1 i2
      (Icc_subset_Icc (by linarith) (by linarith)) (Icc_subset_Icc (by linarith) (by linarith))
      ⟨by linarith, by linarith⟩ (fun k => hin _ ((ht k).trans_le hb)) fun k => hin _ (by rw [abs_neg]; exact (ht k).trans_le hb)
    · have e : T + (signEnergy M N (ν/2) (half false f) + signEnergy M N (ν/2) (half true f)) = signEnergy M (N+1) ν f := by
        simp only [signEnergy, sum_words, res, hT]
        rw [← left_wt, ← right_wt]; simp only [left, right]; ring
      rw [← Real.exp_add, ← Real.exp_add, ← add_div, ← add_div, e] at this
      exact this
    · have h3 := two_signs hT0 (by linarith)
      have h4 : ν * (Real.sqrt (T/ν) * Real.sqrt (T/ν)) = T := by rw [← sq, hr]
      simp only [Fintype.sum_bool, Fintype.card_bool, t, ite_true, Bool.false_eq_true, ite_false, neg_mul, mul_neg, neg_neg,
        mul_one, mul_assoc, h4]
      push_cast; linarith

end SampleTree
