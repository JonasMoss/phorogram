module

public import SquareRisk.Pilot.Lines

/-! # The mean error of the lines with a threshold

`lines_risk`: it is at most 13/m plus the sum over the dyadic parts of the bounds of Lemma 4
(`bd`), plus the squared errors of the best lines on the last level. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Pilot
open JumpRisk GeneralPilot
variable {f : ℝ → ℝ} {m : ℕ} {a w : ℝ} {k : ℕ}

/-- The bound for the step on one part: noise if the part is long, and Lemma 4 if it is short. -/
def bd (f : ℝ → ℝ) (k m : ℕ) (a w : ℝ) : ℝ :=
  if (1/2:ℝ) ^ start k m < w then 8 * (m * mo0 f a w) / (m ^ 2 * w) else
    600 * min (lineErr f a (a+w)) (pr k (rate m w) (m * mo0 f a w) / (m ^ 2 * w)) +
      3000000 / k * tiny (rate m w) (m * mo0 f a w) / (m ^ 2 * w)

theorem lineErr_nonneg (ha : 0 ≤ w) : 0 ≤ lineErr f a (a+w) :=
  Real.iInf_nonneg fun _ => intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _

theorem mo0_nonneg (h : QDens f) (hw : 0 ≤ w) : 0 ≤ mo0 f a w :=
  intervalIntegral.integral_nonneg (by linarith) fun _ _ => h.nonneg _

theorem pr_nonneg {K a n : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hn : 0 ≤ n) : 0 ≤ pr K a n := by
  have := log_nonneg' ha hn
  unfold pr; positivity

theorem gap_risk (h : QDens f) (hm : 0 < m) (hk : 20000 ≤ k) (ha : 0 ≤ a) (hw : 0 < w)
    (hb : a + w ≤ 1) :
    Integrable (fun Y : Fin m → ℝ => gap f (coef k Y) a w) (Measure.pi fun _ => densLaw f) ∧
    ∫ Y : Fin m → ℝ, gap f (coef k Y) a w ∂Measure.pi (fun _ => densLaw f) ≤ bd f k m a w := by
  have := h.law
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hk' : (20000:ℝ) ≤ k := by exact_mod_cast hk
  have hc : 0 < (m:ℝ) ^ 2 * w := by positivity
  have e1 : ∫ x, H1 a w x ∂densLaw f = b1 f a w := law_piece h ha hw.le hb _
  have e2 : ∫ x, H2 a w x ∂densLaw f = b2 f a w := law_piece h ha hw.le hb _
  have eN := law_mass h ha hw.le hb
  have o1 := H1_on (a := a) hw
  have o2 := H2_on (a := a) hw
  have m1 := H1_meas a w
  have m2 := H2_meas a w
  by_cases c : (1/2:ℝ) ^ start k m < w
  · have e : ∀ Y : Fin m → ℝ, gap f (coef k Y) a w =
        (dif (densLaw f) (H1 a w) Y ^ 2 + dif (densLaw f) (H2 a w) Y ^ 2) / (m ^ 2 * w) :=
      fun Y => by
        rw [gap, coef, ite_eq_left (.inl c), dif, dif, e1, e2]; field_simp
    simp only [e]
    have i1 := o1.dif_sq_int (P := densLaw f) (m := m) m1
    have i2 := o2.dif_sq_int (P := densLaw f) (m := m) m2
    refine ⟨(i1.add i2).div_const _, ?_⟩
    rw [integral_div, bd, ite_eq_left c, integral_add i1 i2]
    have v1 := o1.dif_sq (P := densLaw f) (m := m) m1 measurableSet_Ioc
    have v2 := o2.dif_sq (P := densLaw f) (m := m) m2 measurableSet_Ioc
    rw [eN] at v1 v2
    gcongr; linarith
  · have e : ∀ Y : Fin m → ℝ, gap f (coef k Y) a w =
        stepErr (densLaw f) k (rate m w) (Ioc a (a+w)) (H1 a w) (H2 a w) Y / (m ^ 2 * w) :=
      fun Y => by
        have hi : Keep k Y a w ↔ pr k (rate m w) (num (Ioc a (a+w)) Y) ≤
            tot (H1 a w) Y ^ 2 + tot (H2 a w) Y ^ 2 := or_iff_right c
        rw [gap, coef, stepErr, err, e1, e2]
        by_cases c2 : Keep k Y a w
        · rw [ite_eq_left c2, ite_eq_left (hi.mp c2)]; field_simp
        · rw [ite_eq_right c2, ite_eq_right (mt hi.mpr c2)]; field_simp; ring
    simp only [e]
    refine ⟨(stepErr_int o1 m1 o2 m2 measurableSet_Ioc).div_const _, ?_⟩
    have h1 := cell_risk (P := densLaw f) (m := m) o1 m1 o2 m2 measurableSet_Ioc hk'
      (rate_nonneg m w)
    rw [e1, e2, eN] at h1
    have h2 : min ((m * b1 f a w) ^ 2 + (m * b2 f a w) ^ 2) (pr k (rate m w) (m * mo0 f a w)) ≤
        m ^ 2 * w * min (lineErr f a (a+w)) (pr k (rate m w) (m * mo0 f a w) / (m ^ 2 * w)) := by
      rw [mul_min_of_nonneg _ _ hc.le, mul_div_cancel₀ _ hc.ne']
      refine min_le_min_right _ ?_
      have h3 := mul_le_mul_of_nonneg_left (step_le h.nice ha hw hb) hc.le
      refine le_trans (le_of_eq ?_) h3
      field_simp
    rw [integral_div, bd, ite_eq_right c, div_le_iff₀ hc]
    refine h1.trans ?_
    have e5 : (600 * min (lineErr f a (a+w)) (pr k (rate m w) (m * mo0 f a w) / (m ^ 2 * w)) +
        3000000 / k * tiny (rate m w) (m * mo0 f a w) / (m ^ 2 * w)) * (m ^ 2 * w) =
        600 * (m ^ 2 * w * min (lineErr f a (a+w))
          (pr k (rate m w) (m * mo0 f a w) / (m ^ 2 * w))) +
        3000000 / k * tiny (rate m w) (m * mo0 f a w) := by
      rw [add_mul, div_mul_cancel₀ _ hc.ne']; ring
    rw [e5]
    linarith

/-- Means of sums over the dyadic parts. -/
theorem tr_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ → ℝ → ℝ} {B b : ℝ → ℝ → ℝ} (hF : ∀ a w, 0 ≤ a → 0 < w → a + w ≤ 1 →
      Integrable (fun ω => F ω a w) μ ∧ ∫ ω, F ω a w ∂μ ≤ B a w) :
    ∀ (d : ℕ) {a w : ℝ}, 0 ≤ a → 0 < w → a + w ≤ 1 →
      Integrable (fun ω => tr (F ω) b d a w) μ ∧ ∫ ω, tr (F ω) b d a w ∂μ ≤ tr B b d a w
  | 0, a, w, _, _, _ => by simp [tr]
  | d+1, a, w, ha, hw, hb => by
      obtain ⟨i0, j0⟩ := hF a w ha hw hb
      obtain ⟨i1, j1⟩ := tr_mean (b := b) hF d ha (half_pos hw) (by linarith)
      obtain ⟨i2, j2⟩ := tr_mean (b := b) hF d (a := a + w/2) (by linarith) (half_pos hw)
        (by linarith)
      have e1 := integral_add (i0.add i1) i2
      have e2 := integral_add i0 i1
      simp only [Pi.add_apply] at e1
      simp only [tr]
      refine ⟨(i0.add i1).add i2, ?_⟩
      rw [e1, e2]; linarith

/-- **The mean error.** -/
theorem lines_risk (h : QDens f) (hm : 0 < m) (hk : 20000 ≤ k) :
    Integrable (fun Y : Fin m → ℝ => sqDist (lines k Y) f) (Measure.pi fun _ => densLaw f) ∧
    ∫ Y : Fin m → ℝ, sqDist (lines k Y) f ∂Measure.pi (fun _ => densLaw f) ≤
      13 / m + tr (bd f k m) (rss f) (depth m) 0 1 := by
  have := h.law
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simp only [fun Y : Fin m → ℝ => (lines_error h k Y).2]
  have hi : ∀ {φ : ℝ → ℝ}, Measurable φ → (∀ x, |φ x| ≤ 1) →
      Integrable (fun Y : Fin m → ℝ => (emp Y φ - ∫ x, φ x ∂densLaw f) ^ 2)
        (Measure.pi fun _ => densLaw f) ∧
      ∫ Y : Fin m → ℝ, (emp Y φ - ∫ x, φ x ∂densLaw f) ^ 2 ∂(Measure.pi fun _ => densLaw f) ≤
        1 / m := fun {φ} h1 h3 => by
    have h4 : MemLp (fun Y : Fin m → ℝ => emp Y φ) 2 (Measure.pi fun _ => densLaw f) :=
      .of_bound (measurable_emp (φ := fun _ => φ) measurable_id
        (h1.comp measurable_snd)).aestronglyMeasurable 1 (ae_of_all _ (abs_emp_le zero_le_one h3))
    refine ⟨(h4.sub (memLp_const _)).integrable_sq, ?_⟩
    have h5 := emp_var (ι := Fin m) (P := densLaw f) h1 h3
    rw [Fintype.card_fin] at h5
    refine h5.trans ?_
    gcongr
    have h6 : ∀ x, φ x ^ 2 ≤ 1 := fun x => by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h3 x)
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const (1:ℝ))
      (ae_of_all _ h6)).trans_eq ?_
    simp
  obtain ⟨i0, j0⟩ := hi (u0_meas (a := 0) (w := 1)) u0_bdd
  obtain ⟨i1, j1⟩ := hi (u1_meas (a := 0) (w := 1)) (u1_bdd one_pos)
  obtain ⟨i2, j2⟩ := tr_mean (μ := Measure.pi fun _ : Fin m => densLaw f)
    (F := fun Y a w => gap f (coef k Y) a w) (b := rss f)
    (fun a w ha hw hb => gap_risk h hm hk ha hw hb) (depth m) le_rfl one_pos (zero_add _).le
  have e1 := integral_add (i0.add (i1.const_mul 12)) i2
  have e2 := integral_add i0 (i1.const_mul 12)
  simp only [Pi.add_apply] at e1
  refine ⟨(i0.add (i1.const_mul 12)).add i2, ?_⟩
  rw [e1, e2, integral_const_mul]
  have : 13 / (m:ℝ) = 1/m + 12 * (1/m) := by ring
  linarith

end OracleCount.SquareRisk.Pilot
