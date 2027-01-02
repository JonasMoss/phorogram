module
public import Penalised.FastSurvivalConfidence
public import Penalised.FastSurvivalPrune
public import Penalised.FastRefreshFrame
import Mathlib.Tactic

/-! Uniform pruning safety for feasible cuts on the good increment event. The cut and its neighbouring endpoints may be random. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalSafe
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local PressureGrid PressureGaussian SurvivalConfidence SurvivalPrune SurvivalGrid RefreshCut RefreshNormal
open scoped Classical

variable {m n : ℕ} {G : Grid m} {z : Vec m} {x a h l c r D t M : ℝ}

/-- Local hypotheses on a putative winning cut. D is an upper bound
on both adjacent bin lengths. -/
structure Candidate (G : Grid m) (z : Vec m) (x a h l c r D t : ℝ) (n : ℕ) : Prop where
  left : SurvivalConfidence.vertex G l
  center : SurvivalConfidence.vertex G c
  right : SurvivalConfidence.vertex G r
  start : SurvivalConfidence.vertex G x
  radius : aligned G a
  near : |x-c| ≤ h
  span₁ : 1/2 ≤ c-l
  span₂ : 1/2 ≤ r-c
  width₁ : c-l ≤ D
  width₂ : r-c ≤ D
  minus : Move G (t • z) l c r (c-a)
  plus : Move G (t • z) l c r (c+a)
  tests : ∀ j : ℕ, j ≤ n → Move G (t • z) l c r (x-j*h) ∧ Move G (t • z) l c r (x+j*h)

theorem endpoints {y : ℝ} (hy : SurvivalConfidence.vertex G y) :
    0 ≤ y ∧ y ≤ m*G.step := by
  obtain ⟨i,rfl⟩ := hy
  exact ⟨mul_nonneg (Nat.cast_nonneg _) G.pos.le,mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) G.pos.le⟩

theorem margins (hc : Candidate G z x a h l c r D t n) :
    1/2 ≤ c ∧ c+1/2 ≤ m*G.step := by
  constructor
  · linarith only [hc.span₁,(endpoints hc.left).1]
  · linarith only [hc.span₂,(endpoints hc.right).2]

theorem safe (hh : 0 < h) (hn : 0 < n) (hM : 0 ≤ M) (ha : n*h ≤ a)
    (ht : 0 < t) (hu : a ≤ 1/4) (hs : √6/2*a^2 ≤ t*(M*√a)) (hd : t*(M*√D) ≤ 1/8)
    (hz : z ∉ failure G M) (hc : Candidate G z x a h l c r D t n) :
    inside G (barrier hh hn hM ha) x ∧ z ∈ pass G (barrier hh hn hM ha) x := by
  have hh' : h ≤ a := (le_mul_of_one_le_left hh.le (by exact_mod_cast hn)).trans ha
  have ha' := hh.trans_le hh'
  obtain ⟨h₀,h₁⟩ := margins hc
  have hx := abs_le.mp hc.near
  have hv : aligned G c := by
    obtain ⟨i,he⟩ := hc.center
    exact ⟨i.val,he⟩
  have hm : SurvivalConfidence.vertex G (c-a) := by
    apply vertex_of_aligned _ (by linarith : c-a ≤ m*G.step)
    simpa using aligned_sub G hv hc.radius (i := 1) (by push_cast; linarith)
  have hp : SurvivalConfidence.vertex G (c+a) := by
    apply vertex_of_aligned _ (by linarith : c+a ≤ m*G.step)
    simpa using aligned_add G hv hc.radius 1
  constructor
  · change n*h ≤ x ∧ x+n*h ≤ m*G.step
    constructor <;> linarith
  refine cut_passes hh hn hM ha ht hc.near hs hc.span₁ hc.span₂ ?_ ?_ hc.minus hc.plus
    hc.tests ?_ ?_ (SurvivalConfidence.local_bound hz hc.center hc.start hM hc.near)
  · exact (SurvivalConfidence.bin hz hc.left hc.center hM
      (by rw [abs_of_nonneg (by linarith [hc.span₁])]; exact hc.width₁) ht).trans hd
  · exact (SurvivalConfidence.bin hz hc.center hc.right hM
      (by rw [abs_of_nonneg (by linarith [hc.span₂])]; exact hc.width₂) ht).trans hd
  · exact SurvivalConfidence.local_bound hz hc.center hm hM (by rw [show c-a-c = -a by ring,abs_neg,abs_of_pos ha'])
  · exact SurvivalConfidence.local_bound hz hc.center hp hM (by rw [add_sub_cancel_left,abs_of_pos ha'])

variable {ι : Type} [Fintype ι] (Y : RefreshBatch.Frame ι m)

theorem frame_failure {p : ℝ} (hp : 2 ≤ p) (hm : (m:ℝ) ≤ p^(40:ℝ))
    (hM : 0 ≤ M) (hu : 500*log p ≤ M^2) :
    MeasurableSet (Y.input ⁻¹' failure G M) ∧
    (joint ι).real (Y.input ⁻¹' failure G M) ≤ p^(-168:ℝ) := by
  have h : MeasurePreserving Y.input (joint ι) (joint (Fin m)) :=
    ⟨Y.meas,Y.law.map_eq⟩
  refine ⟨(failure_meas G M).preimage Y.meas,?_⟩
  rw [Measure.real,h.measure_preimage (failure_meas G M).nullMeasurableSet]
  exact confidence G hp hm hM hu

end OracleCount.Penalised.Extreme.Fast.SurvivalSafe
