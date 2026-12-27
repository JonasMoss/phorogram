module
public import Penalised.FastFlankWitness
import Mathlib.Tactic

/-! The finite score theorem with numeric grid, test and size assumptions. All pilots, rotations, tests and assignments are constructed internally. See oracle/notes/response-tubes.md, Finite Gaussian score bound. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankFinite
open Real Set RefreshFrame RefreshSupport PressureGrid FlankWave FlankTree FlankBasis MeasureTheory RefreshPilot RefreshPlan RefreshBlind SurvivalReject FlankRoute PressureGaussian FlankPlan RefreshNormal SurvivalDyadic SurvivalPilot FlankSite Filter Topology FlankChecks FlankCovers RigidityRates FlankBudget PressureSlope RigidityTheorem
open scoped Classical

variable {m n N L K J : ℕ} {G : Grid m} {B M t p u C V : ℝ}

structure Input (G : Grid m) (B p t M u C V : ℝ) (L N K J : ℕ) : Prop where
  experiment : Experiment G p
  grid : m = (L*N)*2^K
  positive : 0 < N
  groups : ((L*3+m:ℕ):ℝ) ≤ p^(40:ℝ)
  width : CombMesh.step (2^K) G.step ≤ B*p^(-(1:ℝ)/6)
  length : (N:ℝ)*CombMesh.step (2^K) G.step = len p
  amplitude : t ∈ Icc (pos (p+2)) (pos (p-1))
  margin : SurvivalMargin.Setup G t M
  scale : Scale G t M J
  level : 500*log p ≤ M^2
  size : FlankBudget.Size p M u C V N K J

theorem witness (hB : 0 ≤ B) :
    ∀ᶠ p : ℝ in atTop, ∀ {m L N K J : ℕ} {G : Grid m} {t M u C V : ℝ},
      Input G B p t M u C V L N K J → RefreshPowers.Witness G p exponent u t := by
  filter_upwards [FlankRefresh.eventual,CombRefresh.unselected hB,FlankBudget.room]
    with p hf hu hr m L N K J G t M u C V h
  obtain ⟨E,he⟩ := hf h.experiment
  obtain ⟨T⟩ := FlankBasis.exists_system h.grid G.size
  have hc : Conditions G p t M N K E :=
    ⟨he,h.margin,h.level,h.amplitude,h.length⟩
  have hpilot (k : Fin L) := hu T.R _ _ h.experiment
    (FlankDyadic.block h.grid h.experiment h.scale.ht
      (show k.val*N+N ≤ L*N by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ k.isLt)
      h.width h.length) h.amplitude h.length.ge
    (FlankBlock.supported T (k.val*N) G h.grid h.positive)
  choose S hs hb using hpilot
  let A := FlankSite.pack h.grid h.scale (L := L) rfl h.positive T S hs
  have ht : Tests A h.scale := fun _ => rfl
  have hb' : PilotBounds A p := ⟨fun k => (hb k).1,fun k => (hb k).2.1⟩
  exact FlankWitness.witness ht hc h.size hr hb' h.groups

theorem correlation (hB : 0 ≤ B) :
    ∀ᶠ p : ℝ in atTop, ∀ {m L N K J : ℕ} {G : Grid m} {t M u C V : ℝ},
      Input G B p t M u C V L N K J → u ≤ p^((1:ℝ)/2500) →
      |PressureScore.corr (PressureGrid.rate G) t| ≤ 15*p^(-(1:ℝ)/2500) := by
  filter_upwards [witness hB,eventually_ge_atTop (1:ℝ)] with p hw hp m L N K J G t M u C V h hu
  have hb := (hw h).bound h.experiment.full.half hp (by unfold exponent; norm_num)
    (by rw [show exponent/5 = (1:ℝ)/2500 by unfold exponent; norm_num]; exact hu)
  rwa [show -(exponent/5) = -(1:ℝ)/2500 by unfold exponent; norm_num] at hb

end OracleCount.Penalised.Extreme.Fast.FlankFinite
