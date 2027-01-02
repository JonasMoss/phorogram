module

public import VarLower.Numbers
public import TameBins.NormalAssembly
import Mathlib.Tactic

/-!
# The characteristic function of the counts in the windows

`wave` is `exp (i t ∑ j (m_j - E m_j)/√n)` with the counts `m_j` of the problems on the windows. In the
limit it is independent of the data outside, and also of the numbers of observations in the windows
(`prod_limit`). So the mean of `wave` times the conjugate of its resampled value is at most the
square of the normal characteristic function, in the limit (`wave_square`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal ComplexConjugate
noncomputable section
@[expose] public section
namespace VarLower
open TameBins TameBins.Normal
open OracleCount (Batch draw countIn)
open OracleCount.CLT

variable {f : ℝ → ℝ} {v : ℝ≥0} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} {M : ℕ} {u w : Fin M → ℝ} {t : ℝ}

/-- One factor: the wave of one window. -/
def factor (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (f : ℝ → ℝ) (a b t : ℝ) (n : ℕ) (x : Batch) : ℂ :=
  Complex.exp (Complex.I * (t * ((win f n a b x - ∫ Y, win f n a b (draw n Y) ∂samples f n) / √n) : ℝ))

theorem norm_factor (a b t : ℝ) (n : ℕ) (x : Batch) : ‖factor win f a b t n x‖ = 1 := by
  rw [factor, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem norm_prod_factor (s : Finset (Fin M)) (t : ℝ) (n : ℕ) (x : Batch) :
    ‖∏ j ∈ s, factor win f (u j) (w j) t n x‖ = 1 := by
  rw [norm_prod]; simp [norm_factor]

theorem factor_meas {a b : ℝ} (h : IsWindow f a b) (hw : IsWin win) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    Measurable[countField (Ico a b)] (factor win f a b t n) := by
  let _ : MeasurableSpace Batch := countField (Ico a b)
  have h1 : Measurable (win f n a b) := (h.facts hw).meas n hn
  have h2 : Measurable fun x => (t * ((win f n a b x -
      ∫ Y, win f n a b (draw n Y) ∂samples f n) / √n) : ℝ) :=
    ((h1.sub_const _).div_const _).const_mul t
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp h2).const_mul Complex.I)

/-- The normal characteristic function for the windows in `s`. -/
def decay (v : ℝ≥0) (f : ℝ → ℝ) (u w : Fin M → ℝ) (s : Finset (Fin M)) (t : ℝ) : ℝ :=
  Real.exp (-(v * (∑ j ∈ s, (law f).real (Ico (u j) (w j))) * t ^ 2 / 2))

/-- **Several windows at once.** `Φ` is a statistic that is, for each window, a function of the data
outside of it. -/
theorem prod_limit (hf : Density f) (hW : WindowNormal v) (hw : IsWin win)
    (h : ∀ j, IsWindow f (u j) (w j))
    (hd : Pairwise fun i j => Disjoint (Ico (u i) (w i)) (Ico (u j) (w j))) {Φ : ℕ → Batch → ℂ}
    {Ψ : Fin M → ℕ → Batch → ℂ} (h1 : ∀ a n, 0 < n → Measurable[countField (Ico (u a) (w a))ᶜ] (Ψ a n))
    (h2 : ∀ a n b, ‖Ψ a n b‖ ≤ 1) (h3 : ∀ a n (X : Fin n → ℝ), Φ n (draw n X) = Ψ a n (draw n X))
    (t : ℝ) (s : Finset (Fin M)) :
    Tendsto (fun n : ℕ => (∫ X, (∏ j ∈ s, factor win f (u j) (w j) t n (draw n X)) *
        Φ n (draw n X) ∂samples f n) - (decay v f u w s t : ℂ) * ∫ X, Φ n (draw n X) ∂samples f n)
      atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [decay]
  | insert a s ha ih =>
    have k := (hW f hf (u a) (w a) (h a) win hw).1 t
      (fun n b => (∏ j ∈ s, factor win f (u j) (w j) t n b) * Ψ a n b) (fun n hn => ?_) fun n b => ?_
    · have k2 := ih.const_mul (Complex.exp (-(v * (law f).real (Ico (u a) (w a)) * t ^ 2 / 2) : ℝ))
      have k3 := k.add k2
      rw [mul_zero, add_zero] at k3
      refine k3.congr fun n => ?_
      have e1 : (decay v f u w (insert a s) t : ℂ) =
          Complex.exp (-(v * (law f).real (Ico (u a) (w a)) * t ^ 2 / 2) : ℝ) * decay v f u w s t := by
        rw [decay, decay, Finset.sum_insert ha, Complex.ofReal_exp, Complex.ofReal_exp,
            ← Complex.exp_add]
        congr 1; push_cast; ring
      have e2 : ∫ X, Complex.exp (Complex.I * (t * cen f (fun n => win f n (u a) (w a)) n X : ℝ)) *
          ((∏ j ∈ s, factor win f (u j) (w j) t n (draw n X)) * Ψ a n (draw n X)) ∂samples f n =
          ∫ X, (∏ j ∈ insert a s, factor win f (u j) (w j) t n (draw n X)) *
            Φ n (draw n X) ∂samples f n := by
        refine integral_congr_ae (.of_forall fun X => ?_)
        simp only
        rw [Finset.prod_insert ha, h3 a, mul_assoc]; rfl
      have e3 : ∫ X, (∏ j ∈ s, factor win f (u j) (w j) t n (draw n X)) * Ψ a n (draw n X) ∂samples f n =
          ∫ X, (∏ j ∈ s, factor win f (u j) (w j) t n (draw n X)) * Φ n (draw n X) ∂samples f n :=
        integral_congr_ae (.of_forall fun X => by simp only [h3 a])
      rw [e2, e3, e1]; ring
    · let _ : MeasurableSpace Batch := countField (Ico (u a) (w a))ᶜ
      refine Measurable.mul (Finset.measurable_prod _ fun j hj => ?_) (h1 a n hn)
      exact (factor_meas (h j) hw t hn).mono (countField_mono (subset_compl_iff_disjoint_left.mpr
        (hd fun e => ha (e ▸ hj)))) le_rfl
    · rw [norm_mul, norm_prod_factor, one_mul]; exact h2 a n b

/-! ### The resampled wave -/

/-- The product of all factors. -/
def wave (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (f : ℝ → ℝ) (u w : Fin M → ℝ) (t : ℝ) (n : ℕ)
    (x : Batch) : ℂ := ∏ j, factor win f (u j) (w j) t n x

/-- The windows as sets. -/
abbrev cell (u w : Fin M → ℝ) (j : Fin M) : Set ℝ := Ico (u j) (w j)

/-- The mean of the wave over the new data. -/
def smooth (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (f : ℝ → ℝ) (u w : Fin M → ℝ) (t : ℝ) (n : ℕ)
    (X : Fin n → ℝ) : ℂ :=
  ∫ z, wave win f u w t n (draw n (renew (cell u w) Finset.univ (X, z)))
    ∂(Measure.pi fun _ : Fin n => fresh (law f) (cell u w))

theorem wave_inside (hw : IsWin win) (h : ∀ j, IsWindow f (u j) (w j)) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    Inside (cell u w) (wave win f u w t n) := fun _ _ e =>
  Finset.prod_congr rfl fun j _ => field_congr (factor_meas (h j) hw t hn) fun S hS hS' => e j S hS hS'

theorem wave_meas (hw : IsWin win) (h : ∀ j, IsWindow f (u j) (w j)) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    Measurable (wave win f u w t n) :=
  Finset.measurable_prod _ fun j _ => (factor_meas (h j) hw t hn).mono (countField_le _) le_rfl

theorem window_mass (hf : Density f) {a b : ℝ} (h : IsWindow f a b) : law f (Ico a b) ≠ 0 := by
  obtain ⟨ρ, hρ, -, h5⟩ := h.room
  rw [law, withDensity_apply _ measurableSet_Ico, ← pos_iff_ne_zero,
    lintegral_pos_iff_support hf.meas.ennreal_ofReal]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ico a b) fun x hx => ?_)
  · rw [Measure.restrict_apply_self, Real.volume_Ico]; simp [h.lt]
  · have := (h5 x ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
    simpa using this

open Classical in
/-- The mean over the new data as a function of the numbers. -/
def ofNum (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (f : ℝ → ℝ) (u w : Fin M → ℝ) (t : ℝ) (n : ℕ)
    (k : Fin M → ℕ) : ℂ :=
  if h : ∃ X : Fin n → ℝ, (fun j => countIn (cell u w j) (draw n X)) = k then
    conj (smooth win f u w t n h.choose) else 0

theorem countIn_add (S : Set ℝ) {n : ℕ} (X : Fin n → ℝ) :
    n - countIn Sᶜ (draw n X) = countIn S (draw n X) := by
  classical
  rw [countIn_eq, countIn_eq]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    fun i => X i ∈ S
  rw [Finset.card_univ, Fintype.card_fin] at this
  simp only [mem_compl_iff]
  omega

/-- **The mean of the wave times the conjugate of the resampled wave.** -/
theorem wave_square (hf : Density f) (hW : WindowNormal v) (hw : IsWin win)
    (h : ∀ j, IsWindow f (u j) (w j))
    (hd : Pairwise fun i j => Disjoint (Ico (u i) (w i)) (Ico (u j) (w j))) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      ‖∫ p, wave win f u w t n (draw n p.1) *
          conj (wave win f u w t n (draw n (renew (cell u w) Finset.univ p)))
        ∂(samples f n).prod (Measure.pi fun _ : Fin n => fresh (law f) (cell u w))‖ ≤
        decay v f u w Finset.univ t ^ 2 + ε := by
  classical
  have := hf.prob
  have hp (n) := hf.prob_samples n
  have hc (j) : IsProbabilityMeasure (ProbabilityTheory.cond (law f) (cell u w j)) :=
    cond_isProbabilityMeasure (window_mass hf (h j))
  have hq : IsProbabilityMeasure (fresh (law f) (cell u w)) := by unfold fresh; infer_instance
  have sm (n) (X : Fin n → ℝ) : ‖smooth win f u w t n X‖ ≤ 1 :=
    (norm_integral_le_of_norm_le_const (.of_forall fun z => (norm_prod_factor _ _ _ _).le)).trans
      (by simp)
  have on (n : ℕ) (X : Fin n → ℝ) (hn : 0 < n) :
      ofNum win f u w t n (fun j => countIn (cell u w j) (draw n X)) =
        conj (smooth win f u w t n X) := by
    have h1 : ∃ X' : Fin n → ℝ, (fun j => countIn (cell u w j) (draw n X')) =
      fun j => countIn (cell u w j) (draw n X) := ⟨X, rfl⟩
    rw [ofNum, dite_eq_left h1]
    congr 1
    exact numbers hd (wave_inside hw h t hn) fun j => congrFun h1.choose_spec j
  have onb (n k) : ‖ofNum win f u w t n k‖ ≤ 1 := by
    unfold ofNum
    split_ifs with h1
    · rw [RCLike.norm_conj]; exact sm _ _
    · simp
  have A := prod_limit hf hW hw h hd (Φ := fun n b => ofNum win f u w t n fun j => countIn (cell u w j) b)
    (Ψ := fun a n b => ofNum win f u w t n
      (Function.update (fun j => countIn (cell u w j) b) a (n - countIn (cell u w a)ᶜ b)))
    (fun a n _ => ?_) (fun a n b => onb _ _) (fun a n X => ?_) t Finset.univ
  · have B := prod_limit hf hW hw h hd (Φ := fun _ _ => 1) (Ψ := fun _ _ _ => 1)
      (fun _ _ _ => measurable_const) (by simp) (fun _ _ _ => rfl) t Finset.univ
    have A' := (tendsto_zero_iff_norm_tendsto_zero.1 A).eventually_lt_const (half_pos hε)
    have B' := (tendsto_zero_iff_norm_tendsto_zero.1 B).eventually_lt_const (half_pos hε)
    filter_upwards [A', B', eventually_gt_atTop 0] with n A' B' hn
    set q := decay v f u w Finset.univ t with hqd
    have q0 : 0 ≤ q := (Real.exp_pos _).le
    have q1 : q ≤ 1 := by
      rw [hqd, decay, Real.exp_le_one_iff, neg_nonpos]
      have : 0 ≤ ∑ j, (law f).real (Ico (u j) (w j)) :=
        Finset.sum_nonneg fun _ _ => measureReal_nonneg
      positivity
    set κ := Measure.pi fun _ : Fin n => fresh (law f) (cell u w)
    set μ := samples f n
    set T := wave win f u w t n with hT
    have hTm : Measurable fun X : Fin n → ℝ => T (draw n X) :=
      (wave_meas hw h t hn).comp (OracleCount.measurable_draw n)
    have hTb (x) : ‖T x‖ ≤ 1 := (norm_prod_factor _ _ _ _).le
    have hR : MeasurePreserving (renew (cell u w) Finset.univ) (μ.prod κ) μ :=
      sample_preserving (refill_law (fun j => measurableSet_Ico) hd fun j => window_mass hf (h j)) n
    have iR : Integrable (fun p => T (draw n (renew (cell u w) Finset.univ p))) (μ.prod κ) :=
      Integrable.of_bound (hTm.comp hR.measurable).aestronglyMeasurable 1 (.of_forall fun p => hTb _)
    have e1 : ∫ p, T (draw n p.1) * conj (T (draw n (renew (cell u w) Finset.univ p))) ∂μ.prod κ =
        ∫ X, T (draw n X) * conj (smooth win f u w t n X) ∂μ := by
      rw [integral_prod]
      · refine integral_congr_ae (.of_forall fun X => ?_)
        simp only
        rw [integral_const_mul, integral_conj]; rfl
      · refine Integrable.of_bound ((hTm.comp measurable_fst).mul
          (Complex.continuous_conj.measurable.comp (hTm.comp hR.measurable))).aestronglyMeasurable 1
          (.of_forall fun p => ?_)
        simp only [norm_mul, RCLike.norm_conj]
        exact mul_le_one' (hTb _) (norm_nonneg _) (hTb _)
    have e2 : ∫ X, conj (smooth win f u w t n X) ∂μ = conj (∫ X, T (draw n X) ∂μ) := by
      rw [integral_conj]
      congr 1
      have k1 : ∫ X, smooth win f u w t n X ∂μ =
          ∫ p, T (draw n (renew (cell u w) Finset.univ p)) ∂μ.prod κ := (integral_prod _ iR).symm
      rw [k1]
      have := hTm.aestronglyMeasurable (μ := μ)
      rw [← hR.map_eq] at this
      rw [← integral_map hR.measurable.aemeasurable this, hR.map_eq]
    simp only [on n _ hn] at A'
    simp only [mul_one, integral_const, probReal_univ, one_smul] at B'
    change ‖(∫ X, T (draw n X) * _ ∂μ) - _‖ < _ at A'
    change ‖(∫ X, T (draw n X) ∂μ) - _‖ < _ at B'
    rw [e2] at A'
    rw [e1]
    have n1 := norm_le_norm_add_norm_sub' (∫ X, T (draw n X) * conj (smooth win f u w t n X) ∂μ)
      ((q : ℂ) * conj (∫ X, T (draw n X) ∂μ))
    have n2 := norm_le_norm_add_norm_sub' (∫ X, T (draw n X) ∂μ) (q : ℂ)
    rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg q0] at n1
    rw [Complex.norm_real, Real.norm_of_nonneg q0] at n2
    have n3 : q * ‖∫ X, T (draw n X) ∂μ‖ ≤ q * (q + ε / 2) := by gcongr; linarith
    nlinarith
  · let _ : MeasurableSpace Batch := countField (Ico (u a) (w a))ᶜ
    refine (measurable_of_countable (ofNum win f u w t n)).comp (measurable_pi_iff.2 fun j => ?_)
    by_cases e : j = a
    · subst e
      simp only [Function.update_self]
      exact measurable_const.sub (countIn_field measurableSet_Ico.compl subset_rfl)
    · simp only [Function.update_of_ne e]
      exact countIn_field measurableSet_Ico (subset_compl_iff_disjoint_left.mpr (hd (Ne.symm e)))
  · refine congrArg _ (funext fun j => ?_)
    by_cases e : j = a
    · subst e; rw [Function.update_self, countIn_add]
    · rw [Function.update_of_ne e]

end VarLower
