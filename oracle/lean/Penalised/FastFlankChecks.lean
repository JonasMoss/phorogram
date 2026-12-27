module
public import Penalised.FastFlankPlan
public import Penalised.FastFlankDyadic
import Mathlib.Tactic

/-! Verify the four redraw checks, the common cap and the rare-event budget. See oracle/notes/response-tubes.md, Dyadic rotation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankChecks
open Real Set RefreshFrame RefreshSupport PressureGrid FlankWave FlankTree FlankBasis MeasureTheory RefreshPilot RefreshPlan RefreshBlind SurvivalReject FlankRoute PressureGaussian RefreshNormal PressureSlope FlankPlan FlankRefresh
open scoped Classical

variable {m n K N L : ℕ} {G : Grid m} {t M p : ℝ} {T : System m n K}
  {E : Set (Vec m)} (A : Layout G T L N t M)

def limits (p : ℝ) (E : Set (Vec m)) : Group (Fin L) m → Limits m
  | .inl j => FlankRefresh.limits G T.R (A.plan.pilot (.inl j)) p t E
  | .inr i => if A.test i = none then ⟨0,∅,∅⟩ else SurvivalDiscard.limits T.R G t M

structure Conditions (G : Grid m) (p t M : ℝ) (N K : ℕ) (E : Set (Vec m)) : Prop where
  control : Control G p E
  margin : SurvivalMargin.Setup G t M
  level : 500*log p ≤ M^2
  amplitude : t ∈ Icc (pos (p+2)) (pos (p-1))
  length : (N:ℝ)*CombMesh.step (2^K) G.step = (RigidityScale.length p:ℝ)

include A in
theorem endpt (k : Fin L) : k.val*N+N ≤ n := by
  rw [← Nat.succ_mul,A.blocks]
  exact Nat.mul_le_mul_right _ k.isLt

include A in
theorem window (h : Conditions G p t M N K E) (k : Fin L) :
    FlankTotal.Window G p (FlankBlock.point G K (k.val*N)) (FlankBlock.point G K (k.val*N+N)) := by
  have hw := FlankBlock.mono G K (endpt A k)
  have eq : FlankBlock.point G K n = m*G.step := by
    unfold FlankBlock.point CombMesh.step
    rw [← mul_assoc,← Nat.cast_mul,← A.mesh]
  refine FlankGaussian.block h.control.large
    (mul_nonneg (Nat.cast_nonneg _) (CombMesh.pos (by positivity) G.pos).le) (hw.trans_eq eq) ?_
  rw [FlankBlock.point,FlankBlock.point,Nat.cast_add,add_mul,add_sub_cancel_left,h.length]

theorem discarded (h : Conditions G p t M N K E) (i : Fin m) :
    RefreshSupport.Check G T.R A.plan (limits A p E) t (.inr i) ∧
    (joint (Axis m)).real (limits A p E (.inr i)).bad ≤ p^(-120:ℝ) ∧
    (limits A p E (.inr i)).cap = 0 ∧ (limits A p E (.inr i)).miss = ∅ := by
  have hp : 2 ≤ p := by linarith [h.control.large]
  cases he : A.test i with
  | some D =>
    obtain ⟨c,a,b,hi,hd⟩ := A.matched i D he
    have hs := FlankTest.localTo T A.mesh hi hd
    exact SurvivalMargin.discard T.R h.margin D hs (A.rejected he hs)
      (by simp [limits,he]) hp h.control.experiment.dimension h.level
  | none =>
    have hl : limits A p E (.inr i) = ⟨0,∅,∅⟩ := by simp [limits,he]
    have hempty (x : Draw m) : (A.plan.pilot (.inr i)).chosen x = ∅ := by
      change {j | j = i ∧ x ∉ A.keep i} = ∅
      simp [Layout.keep,he]
    refine ⟨?_,by rw [hl]; simp; positivity,by rw [hl],by rw [hl]⟩
    constructor
    · rw [hl]; exact MeasurableSet.empty
    · rw [hl]; exact MeasurableSet.empty
    · rw [hl]
    · intro x _ _ _ hx
      simp [hl] at hx
    intro x _ _ e _
    simp [patch,hempty]

theorem checked (h : Conditions G p t M N K E) (j : Group (Fin L) m) :
    RefreshSupport.Check G T.R A.plan (limits A p E) t j ∧
    (joint (Axis m)).real (limits A p E j).bad ≤ p^(-120:ℝ) := by
  rcases j with ⟨k,a⟩|i
  · exact ⟨h.control.check h.amplitude (window A h k) (A.large k a) rfl,h.control.tail T.R⟩
  exact ⟨(discarded A h i).1,(discarded A h i).2.1⟩

end OracleCount.Penalised.Extreme.Fast.FlankChecks
