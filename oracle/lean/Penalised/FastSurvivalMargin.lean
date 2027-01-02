module
public import Penalised.FastSurvivalCompare
public import Penalised.FastSurvivalDiscard
import Mathlib.Tactic

/-! The full menu satisfies the fixed width margin simultaneously on the good increment event. This closes the local exceptional probability for discarded nodes. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalMargin
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local SurvivalWindow SurvivalGrid SurvivalMenu SurvivalConfidence SurvivalFeasible SurvivalReject PressureGrid PressureGaussian RefreshFrame RefreshPilot RefreshPlan RefreshNormal
open scoped Classical

variable {m : ℕ} {G : Grid m} {t M p : ℝ} {z w : Vec m}

structure Setup (G : Grid m) (t M : ℝ) : Prop where
  full : Full G
  mesh : aligned G (1/1024)
  horizon : 2050 ≤ m*G.step
  positive : 0 < t
  threshold : 0 ≤ M
  small : t*(M*√1026) ≤ 1/1000000

theorem margin (h : Setup G t M) (hz : z ∉ failure G M) :
    regular (select G (t • z)) := by
  have hd := (h.full _).mp ((winner G).mem (t • z))
  intro e he
  obtain ⟨u,hu,v,hv,h₁,h₂,hr⟩ := SurvivalWindow.window hd he h.horizon
  have hB := SurvivalWindow.restrict hd hu hv
  have hl := (hd.1.knots _ hu).1
  obtain ⟨E,hE,hw⟩ := SurvivalRound.competitor h.mesh hl (hd.1.knots _ hv).2 hr.1
  have hbest := local_optimum (z := t • z) h.full hB hE
    (Finset.filter_subset _ _) (hd.1.proper _ hu).1 (hd.1.proper _ hv).2.2
  have hs := SurvivalCompare.compare hz hl hr h.threshold h.positive h.small hB hE hw hbest
  exact SurvivalCompare.individual hB (Finset.mem_filter.mpr ⟨he,h₁,h₂⟩) hs hr.2

theorem stable (h : Setup G t M) (R : Rule G t M)
    (hz : z ∉ failure G M) (hw : w ∉ failure G M) (hr : z ∉ R.keep)
    (hs : ∀ y ∉ R.region, RefreshPrune.noise G z y = RefreshPrune.noise G w y) :
    PressureGrid.rate G (t • z) = PressureGrid.rate G (t • w) :=
  R.unchanged h.full (margin h hz) (margin h hw) hz hw hr hs

variable (U : Rotation m)

theorem exception (h : Setup G t M) :
    (SurvivalDiscard.limits U G t M).bad = SurvivalDiscard.input U ⁻¹' failure G M := by
  apply union_eq_self_of_subset_left
  intro x hx
  by_contra he
  exact hx (margin h (show SurvivalDiscard.input U x ∉ failure G M from he))

theorem tail (h : Setup G t M) (hp : 2 ≤ p) (hd : (m:ℝ) ≤ p^(40:ℝ))
    (hu : 500*log p ≤ M^2) :
    (joint (Axis m)).real (SurvivalDiscard.limits U G t M).bad ≤ p^(-168:ℝ) := by
  rw [exception U h]
  exact (SurvivalSafe.frame_failure (frame (original m) U) hp hd h.threshold hu).2

theorem discard (h : Setup G t M) (R : Rule G t M)
    {κ : Type} {P : Plan m κ} {L : κ → Limits m} {k : κ} {i : Fin m}
    (hi : SurvivalDiscard.localTo R U i) (hp : P.pilot k = SurvivalDiscard.pilot R U hi)
    (hl : L k = SurvivalDiscard.limits U G t M)
    (hp' : 2 ≤ p) (hd : (m:ℝ) ≤ p^(40:ℝ)) (hu : 500*log p ≤ M^2) :
    RefreshSupport.Check G U P L t k ∧
    (joint (Axis m)).real (L k).bad ≤ p^(-120:ℝ) ∧ (L k).cap = 0 ∧ (L k).miss = ∅ := by
  refine ⟨SurvivalDiscard.check R U h.full hi hp hl,?_⟩
  rw [hl]
  exact ⟨(tail U h hp' hd hu).trans
    (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)),rfl,rfl⟩

end OracleCount.Penalised.Extreme.Fast.SurvivalMargin
