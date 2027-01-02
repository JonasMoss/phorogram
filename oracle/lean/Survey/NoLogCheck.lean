import Survey.NoLog

/-! `Survey.no_log` for concrete densities, and the axioms. Run with
`lake env lean oracle/lean/Survey/NoLogCheck.lean`. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Survey
open NoLog OracleCount
open OracleCount.SquareRisk (Facts.pole Facts.pole_dens Facts.pole_rough Facts.pole_eq)

/-- The density (4/5) x^(-1/5), which has no bound, is in the class with p = 7/10 and W = 350. -/
theorem pole_member : SquareClass (7/10) 350 Facts.pole := by
  have h := (roughLE_iff Facts.pole_dens.memLp.integrable_sq).mp Facts.pole_rough
  have : Nonempty {S // Disjoint01 S} := ⟨⟨∅, by simp, by simp⟩⟩
  exact ⟨.of_qdens Facts.pole_dens ⟨350, h⟩, ciSup_le fun S => h S.1 S.2⟩

example {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : Facts.pole x = 4/5 * x^(-(1/5):ℝ) := Facts.pole_eq hx

/-- The density that is 2 on [0,1/2) and 0 from 1/2 on. -/
def halfDensity (x : ℝ) : ℝ := if x < 1/2 then 2 else 0

example {x : ℝ} (hx : 1/2 ≤ x) : halfDensity x = 0 := ite_eq_right (not_lt.2 hx)

/-- It is in the class with p = 1 and some W. -/
theorem half_member : ∃ W > 0, SquareClass 1 W halfDensity := by
  have hm : Measurable halfDensity := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hB : JumpRisk.BDens halfDensity 2 := by
    refine ⟨hm, fun x => by unfold halfDensity; split_ifs <;> norm_num, fun x => by unfold halfDensity; split_ifs <;> norm_num, ?_⟩
    have e : halfDensity = (Iio (1/2:ℝ)).indicator fun _ => 2 := by
      funext x; simp [halfDensity, indicator_apply]
    rw [e, intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, show Iio (1/2:ℝ) ∩ Ico 0 1 = Ico 0 (1/2) by
        ext x; simp only [mem_inter_iff, mem_Iio, mem_Ico]; constructor <;> intro h <;> [exact ⟨h.2.1, h.1⟩; exact ⟨h.2, h.1, by linarith [h.2]⟩]]
    simp
  have hv : BoundedVariationOn halfDensity (Icc 0 1) := by
    have h1 : MonotoneOn (fun x => -halfDensity x) (Icc 0 1) := fun x _ y _ hxy => by
      simp only [halfDensity]; split_ifs <;> first | (exfalso; linarith) | norm_num
    have h2 := (h1.locallyBoundedVariationOn) 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [inter_self] at h2
    have h3 := LipschitzWith.id.neg.comp_boundedVariationOn h2
    simpa [Function.comp_def] using h3
  have h := (RoughClass.of hB (RoughRisk.roughLE_of_bv hB hv)).square zero_le_one
  exact ⟨max 1 _, by positivity, h.toRoughOf, h.le.trans (le_max_right _ _)⟩

/-- The same rule has the rate n^(-2/3) at both. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ f ∈ ({Facts.pole, halfDensity} : Set (ℝ → ℝ)),
    ∫⁻ X : Sample n, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((noLog X x - f x)^2)) ∂samples f n ≤
      ENNReal.ofReal (C * (n:ℝ)^(-(2/3:ℝ))) := by
  obtain ⟨W, hW, h⟩ := half_member
  obtain ⟨c1, C1, -, h1, H1⟩ := no_log.2 (7/10) (by norm_num) 350 (by norm_num)
  obtain ⟨c2, C2, -, h2, H2⟩ := no_log.2 1 (by norm_num) W hW
  refine ⟨max C1 C2, by positivity, fun n hn f hf => ?_⟩
  rcases hf with rfl | rfl
  · refine ((H1 n hn).1 _ pole_member).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr; exact le_max_left _ _
  · refine ((H2 n hn).1 _ h).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr; exact le_max_right _ _

#check @no_log
#print axioms no_log
#print axioms no_log_upper
#print axioms no_log_terms
#print axioms pole_member
#print axioms half_member
end Survey
