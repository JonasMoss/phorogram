module
public import Penalised.FastSlopeBlockMesh
import Mathlib.Tactic

/-! A simultaneous good event for slope blocks. The mesh sizes refer to probability time. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockEvent
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh ScanHungarian
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}

variable {μ : Measure (Input n)} {C c : ℝ}

def fine (h Z : ℝ) := h^2*Z^8
def coarse (h Z : ℝ) := h*Z^4

structure Good (h Z : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Path) : Prop where
  approx : Approx f X B Z
  last : |B 1-B 0| ≤ 2*Z
  narrow : Modulus (fine h Z) Z B
  wide : Modulus (coarse h Z) Z B

def chance (n : ℕ) (C c Z : ℝ) :=
  C*exp (-c*(Z/2))+3*((n+1)*(4*exp (-(1/8)*Z^2)))

theorem event (k : Coupling f C c μ) (hh : 0 < h) (hz : 0 < Z)
    (hc : C*log n ≤ Z/2) (hn : 2 ≤ (n:ℝ)) (hs : 2 ≤ n*fine h Z)
    (ht : 2 ≤ n*coarse h Z) :
    ∃ E : Set (Input n), MeasurableSet E ∧ μ.real E ≤ chance n C c Z ∧
      ∀ᵐ ω ∂μ, ω ∉ E → Good h Z (ext f) (obs f ω) (driver ω) := by
  have := k.prob
  let A := {ω : Input n | C*log n + Z/2 < envelope ω}
  have ha : MeasurableSet A := measurableSet_lt measurable_const measurable_fst.snd.snd
  have hp : 0 < fine h Z := by unfold fine; positivity
  have hq : 0 < coarse h Z := by unfold coarse; positivity
  let F := bad zero_lt_one Z n ∪ bad hp Z n ∪ bad hq Z n
  have hf : MeasurableSet F := ((SlopeBlockMesh.measurable ..).union
    (SlopeBlockMesh.measurable ..)).union (SlopeBlockMesh.measurable ..)
  refine ⟨A ∪ driver ⁻¹' F,ha.union (k.motion.measurable hf),?_,?_⟩
  · refine (measureReal_union_le ..).trans ?_
    rw [k.motion.measureReal_preimage hf.nullMeasurableSet]
    refine (add_le_add (k.tail _ (half_pos hz).le)
      ((measureReal_union_le ..).trans (add_le_add ((measureReal_union_le ..).trans
        (add_le_add (tail zero_lt_one hz.le n) (tail hp hz.le n))) (tail hq hz.le n)))).trans_eq ?_
    unfold chance
    ring
  filter_upwards [k.approx] with ω hw he
  simp only [A,F,mem_union,mem_preimage,mem_ofPred_eq,not_or,not_lt] at he
  refine ⟨fun x hx => (hw x hx).trans (by linarith only [he.1,hc]),?_,
    good hp hz.le hs he.2.1.2,good hq hz.le ht he.2.2⟩
  have h' := good zero_lt_one hz.le (by simpa using hn : 2 ≤ (n:ℝ)*1) he.2.1.1
  simpa using h' 1 0 (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)

end OracleCount.Penalised.Extreme.Fast.SlopeBlockEvent
