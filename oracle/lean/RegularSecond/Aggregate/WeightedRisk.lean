module

public import RegularSecond.Aggregate.Budget

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

variable {h : ℝ → ℝ} {w : Draw → ℝ}

theorem well_specified_error (hf : UnitH1 f f') (hh : Feature h)
    (he : energy f - 1 ≤ pop f h ^ 2) (a : ℝ) :
    sqDist (model h a) f ≤ (a - pop f h)^2 := by
  have eq : sqDist (model h a) f = (a - pop f h)^2 * energy h := by
    rw [sqDist, ii_eq, energy, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [correct hf hh he] with x hx
    rw [hx, model, model]; ring
  rw [eq]
  exact mul_le_of_le_one_right (sq_nonneg _) hh.norm

theorem bounded_model_error (hf : UnitH1 f f') (hh : Feature h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d, 0 < N d → sqDist (model h (emp d h)) f ≤ K := by
  obtain ⟨B, hb⟩ := hh.bdd
  obtain ⟨F, hF, hF'⟩ := hf.bounded
  have hb0 := (abs_nonneg _).trans (hb 0)
  have := unitVol_isProb
  refine ⟨(1+B*B+F)^2, sq_nonneg _, fun d hn => ?_⟩
  have ha : |emp d h| ≤ B := by
    rw [emp, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa [N, mul_comm] using Finset.sum_le_sum (s := Finset.univ)
      (fun i => fun _ => hb (d.X i))
  rw [sqDist, ii_eq]
  refine (integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
    (integrable_const ((1+B*B+F)^2)) (.of_forall fun x => ?_)).trans_eq (by simp)
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul]
    exact add_le_add le_rfl (mul_le_mul ha (hb x) (abs_nonneg _) hb0)
  · rw [abs_of_nonneg (hf.nonneg x)]; exact hF' x

/-- The auxiliary error is paid relative to the actual total weight, including
on atypical samples where a misspecified model gets large weight. -/
theorem feature_budget (hf : UnitDensity f f') (hh : Feature h) (hw : Admissible h w) :
    ∃ Y, Budget f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Inside X →
      let d := Draw.mk n X
      w d * sqDist (model h (emp d h)) f ≤ (W d + w d) * Y d := by
  rcases le_or_gt (energy f - 1) (pop f h ^ 2) with he | he
  · refine ⟨_, mean_budget hf.toUnitH1 hh, .of_forall fun n X _ => ?_⟩
    exact mul_le_mul (le_add_of_nonneg_left (wpos _).le)
      (well_specified_error hf.toUnitH1 hh he _) (sqDist_nonneg _ _) (add_nonneg (wpos _).le (hw.pos _))
  obtain ⟨K, hk, hK⟩ := bounded_model_error hf.toUnitH1 hh
  have hin : ∀ᶠ d in reliable f, Inside d.X :=
    ⟨_, Budget.zero, .of_forall fun _ _ hx _ => hx⟩
  have hs := suppressed_on (reliable_sizes f)
    (fun _ => reference_on (reliable_sizes f) hin (fun _ he =>
      ((spline_budget hf one_pos).small he).mono fun _ ht => ht.le) hf)
    (rate_limit_on (reliable_grows f) (reliable_mean hf.toUnitH1 hh)) hw he hk one_pos
  obtain ⟨Z, hz, hgood⟩ := hs
  refine ⟨_, (inv_budget hf.toUnitH1).add (hz.scale hk), ?_⟩
  filter_upwards [hgood, eventually_gt_atTop 0] with n hn hn' X hx
  let d := Draw.mk n X
  have hn0 : 0 < N d := by unfold N; exact_mod_cast hn'
  have h0 := hw.pos d
  have h1 := wpos d
  have h2 := hz.1 d
  refine (mul_le_mul_of_nonneg_left (hK d hn0) h0).trans ?_
  change w d * K ≤ (W d + w d) * (1 / N d + K * Z d)
  by_cases small : Z d < 1
  · have h3 : w d * K ≤ 1 / N d * W d := hn X hx small
    refine h3.trans ?_
    rw [mul_comm (W d + w d)]
    gcongr <;> linarith [mul_nonneg hk h2]
  · exact mul_le_mul (le_add_of_nonneg_left h1.le)
      ((le_mul_of_one_le_right hk (le_of_not_gt small)).trans
        (le_add_of_nonneg_left (by positivity))) hk (by positivity)

end OracleCount.RegularSecond.Aggregate
