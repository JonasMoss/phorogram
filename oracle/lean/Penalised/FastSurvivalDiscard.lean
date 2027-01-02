module
public import Penalised.FastSurvivalReject
public import Penalised.FastRefreshSupport
import Mathlib.Tactic

/-! The actual singleton pilot for a discarded innovation. A column supported in the open node cannot affect its own test. The resulting group needs zero cap and no miss event. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalDiscard
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local SurvivalReject SurvivalFeasible SurvivalMenu SurvivalConfidence PressureGrid RefreshFrame RefreshPlan RefreshPilot RefreshGrid RefreshSupport RefreshNormal
open scoped Classical

variable {m : ℕ} {G : Grid m} {t M : ℝ} (R : Rule G t M) (U : Rotation m)

def input := (frame (original m) U).input

def localTo (i : Fin m) := ∀ y ∉ R.region, column G U i y = 0

theorem noise (x : Draw m) (r : ℝ) :
    RefreshPrune.noise G (input U x) r =
      √G.step * ∑ j, x (j,0) * column G U j r := by
  rw [← expand G U]
  simp only [RefreshPrune.noise,input,frame,Function.comp_apply,RefreshSupport.read,LinearMap.sum_apply,
    LinearMap.comp_apply,ContinuousLinearMap.coe_coe,PiLp.proj_apply,
    LinearIsometryEquiv.coe_toLinearEquiv,LinearEquiv.coe_toLinearMap,← Finset.sum_filter]
  rfl

theorem blind {i : Fin m} (hi : localTo R U i) (x y : Draw m)
    (hxy : ∀ j, j ≠ i → x (j,0) = y (j,0)) :
    input U x ∈ R.keep ↔ input U y ∈ R.keep := by
  refine R.blind fun r hr => ?_
  rw [noise,noise]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases he : j = i
  · simp [he,hi r hr]
  rw [hxy j he]

def pilot {i : Fin m} (hi : localTo R U i) : Pilot m where
  allowed := {i}
  chosen x := {j | j = i ∧ input U x ∉ R.keep}
  sub _ _ h := h.1
  meas j := (MeasurableSet.const _).inter
    (R.meas.preimage (frame (original m) U).meas).compl
  external x y h := by
    have e := blind R U hi x y fun j hj => h j 0 (Or.inl hj)
    ext
    exact and_congr_right fun _ => not_congr e

def irregular (G : Grid m) (t : ℝ) := {x : Draw m | ¬ regular (select G (inputs U t x))}

theorem irregular_meas (G : Grid m) (t : ℝ) : MeasurableSet (irregular U G t) := by
  have hh := (winner G).obs (fun _ D => if regular D then (1:ℝ) else 0)
    (fun _ => measurable_const)
  have h := hh.comp ((frame (original m) U).meas.const_smul t)
  convert h (measurableSet_singleton (0:ℝ)) using 1
  ext x
  simp [irregular,inputs]

def limits (G : Grid m) (t M : ℝ) : Limits m where
  cap := 0
  bad := irregular U G t ∪ input U ⁻¹' failure G M
  miss := ∅

theorem bad_meas (G : Grid m) (t M : ℝ) : MeasurableSet (limits U G t M).bad :=
  (irregular_meas U G t).union ((failure_meas G M).preimage (frame (original m) U).meas)

theorem check {κ : Type} {P : Plan m κ} {L : κ → Limits m} {k : κ} {i : Fin m}
    (hg : Full G) (hi : localTo R U i) (hp : P.pilot k = pilot R U hi)
    (hl : L k = limits U G t M) : Check G U P L t k := by
  constructor
  · rw [hl]; exact bad_meas ..
  · rw [hl]; exact MeasurableSet.empty
  · rw [hl]; exact le_rfl
  · intro x _ _ _ h
    simp [hl,limits] at h
  intro x hx _
  rw [hl] at hx
  have hd : regular (select G (t • input U x)) := by
    exact not_not.mp (fun h => hx (Or.inl h))
  have hz : input U x ∉ failure G M := fun h => hx (Or.inr h)
  rw [hp]
  by_cases he : input U x ∈ R.keep
  · simp [RefreshTies.Avoids,patch,pilot,he]
  have ha := R.avoid hg hd hz he
  have sub : patch G U (pilot R U hi) x ⊆ R.region := by
    rintro r ⟨j,hj,hc⟩
    rw [show j = i from hj.1] at hc
    exact by_contra fun hr => hc (hi r hr)
  intro e h
  exact ⟨fun hr => (ha e h).1 (sub hr),fun hr => (ha e h).2 (sub hr)⟩


theorem tail (G : Grid m) {p : ℝ} (hp : 2 ≤ p) (hd : (m:ℝ) ≤ p^(40:ℝ))
    (hM : 0 ≤ M) (hu : 500*log p ≤ M^2)
    (hi : (joint (Axis m)).real (irregular U G t) ≤ p^(-121:ℝ)) :
    (joint (Axis m)).real (limits U G t M).bad ≤ p^(-120:ℝ) := by
  have hp' : 0 < p := by linarith
  have h := (SurvivalSafe.frame_failure (G := G) (frame (original m) U) hp hd hM hu).2
  refine (measureReal_union_le _ _).trans ((add_le_add hi h).trans ?_)
  have he : p^(-168:ℝ) ≤ p^(-121:ℝ) :=
    rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [show (-120:ℝ) = -121+1 by norm_num,rpow_add hp',rpow_one]
  nlinarith [show 0 < p^(-121:ℝ) by positivity]

end OracleCount.Penalised.Extreme.Fast.SurvivalDiscard
