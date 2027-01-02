module
public import Penalised.FastRigidityScale
import Mathlib.Tactic

/-! Finite high probability rigidity simultaneously over all unit-price amplitudes. This is the run estimate in equation (2) of the response draft. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityTheorem
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian PressureSlope SurvivalGrid SurvivalMenu SurvivalWindow RigidityScale RigidityUniform RigidityLocal RigidityMass RefreshNormal
open scoped Classical

variable {m k : ℕ} {G : Grid m} {z : Vec m} {M p t x y : ℝ} {B D : Bins}

/-- A deterministic property of a single winning partition. -/
structure Rigid (G : Grid m) (D : Bins) (k : ℕ) (M : ℝ) : Prop where
  valid : legal G D
  large : (5:ℝ) ≤ k
  control : ∀ {B : Bins} {x y : ℝ}, B ⊆ D → (∀ e ∈ B, x ≤ e.1 ∧ e.2 ≤ y) →
    y-x ≤ 2*k → Controlled k M B

structure Experiment (G : Grid m) (p : ℝ) : Prop where
  full : Full G
  unit : aligned G 1
  fine : G.step ≤ 1/(RigidityScale.length p:ℝ)
  horizon : 2*(RigidityScale.length p:ℝ) ≤ m*G.step
  dimension : (m:ℝ) ≤ p^(40:ℝ)

theorem rigidity (hp : 125 ≤ p) (h : Experiment G p)
    (hz : z ∉ exceptional G (RigidityScale.threshold p)) (ht : t ∈ Icc (pos (p+2)) (pos (p-1))) :
    Rigid G (select G (t • z)) (RigidityScale.length p) (RigidityScale.threshold p) := by
  have P := params hp ht h.unit h.fine h.horizon h.dimension hz
  exact ⟨(h.full _).mp ((winner G).mem _),P.large,fun hs hx hy =>
    RigidityExtend.subset h.full P h.horizon hs hx hy⟩

theorem simultaneous (hp : 125 ≤ p) (h : Experiment G p) :
    ∃ E : Set (Vec m), MeasurableSet E ∧ (joint (Fin m)).real E ≤ p^(-226:ℝ) ∧
      ∀ z ∉ E, ∀ t ∈ Icc (pos (p+2)) (pos (p-1)),
        Rigid G (select G (t • z)) (RigidityScale.length p) (RigidityScale.threshold p) := by
  have hp' : 2 ≤ p := by linarith
  exact ⟨_,RigidityUniform.meas G (RigidityScale.threshold p),
    rare G h.unit hp' h.dimension (sqrt_nonneg _) (threshold_sq hp').ge,
    fun _ hz _ ht => rigidity hp h hz ht⟩

theorem Rigid.run (h : Rigid G D k M) (hs : B ⊆ D) (hb : piece G x y B)
    (hc : B.card ≤ k) : Controlled k M B := by
  rcases B.eq_empty_or_nonempty with he|he
  · subst B
    simp only [Controlled,deviation,squares,Finset.sum_empty,mul_zero]
    constructor <;> positivity
  have hl := RigiditySplit.span hb (Finset.card_pos.mpr he)
  refine h.control (x := x) (y := y) hs (fun e h' =>
    ⟨(hb.1.proper _ h').1,(hb.1.proper _ h').2.2⟩) ?_
  linarith [(RigidityRound.counts hb hl).2,Nat.cast_le (α := ℝ) |>.mpr hc]

def constant : ℝ := 303000*700^2

theorem run_bound (hp : 125 ≤ p) (h : Experiment G p) :
    ∃ E : Set (Vec m), MeasurableSet E ∧ (joint (Fin m)).real E ≤ p^(-226:ℝ) ∧
      ∀ z ∉ E, ∀ t ∈ Icc (pos (p+2)) (pos (p-1)), ∀ {B : Bins} {x y : ℝ},
      B ⊆ select G (t • z) → piece G x y B → B.card ≤ RigidityScale.length p →
      (∑ e ∈ B, (e.2-e.1-1)^2) ≤ constant * (log p)^2 / RigidityScale.length p := by
  obtain ⟨E,hE,hp',h₀⟩ := simultaneous hp h
  refine ⟨E,hE,hp',fun z hz t ht B x y hs hb hc => ?_⟩
  have hw := ((h₀ z hz t ht).run hs hb hc).2
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,threshold_sq (by linarith),mul_comm] at hw
  rw [le_div_iff₀ (by linarith [large hp] : (0:ℝ) < RigidityScale.length p)]
  exact hw.trans_eq (by unfold constant; ring)

end OracleCount.Penalised.Extreme.Fast.RigidityTheorem
