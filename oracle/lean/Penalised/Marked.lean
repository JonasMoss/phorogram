module
public import Penalised.Blocks
public import Penalised.Located
public import Penalised.Regenerate
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

/-- A test on one increment path. The implication must be robust to all
continuous exterior paths, and to changing the two end horizons by one. -/
def Forces (θ p : ℝ) (E : Set Block) : Prop :=
  ∀ n i : ℕ, 12*(i+1) ≤ n → ∀ W, block i W ∈ E → Good θ p n W

theorem forces_of_located {θ p : ℝ} {E : Set Block}
    (h : ∀ n i : ℕ, 12*(i+1) ≤ n → ∀ W, block i W ∈ E → FourLocated θ p n W) :
    Forces θ p E :=
  fun n i hn W hw => (h n i hn W hw).good

theorem deriv_of_block (θ : ℝ) {p : ℝ} (hp : 0 ≤ p) (ha : Agreement θ p)
    {E : Set Block} (hE : MeasurableSet E) (hpos : 0 < wiener.real (block 0 ⁻¹' E))
    (hg : Forces θ p E) :
    ∃ c, HasDerivAt (J θ p) c 0 ∧ HasDerivAt (H θ p) c 0 :=
  deriv_of_marks θ hp ha _ (fun i => (block_measurable i) hE) (block_independent hE)
    hpos (fun i => (block_mass i hE).ge) hg

end OracleCount.Penalised.Local
