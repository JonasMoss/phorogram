module
public import Penalised.FastFlankBlock
public import Penalised.FastFlankL2
import Mathlib.Tactic

/-! Mean-square stability of the total count for the explicitly constructed dyadic rotation. See oracle/notes/response-tubes.md, Dyadic rotation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankDyadic
open Real Set MeasureTheory ProbabilityTheory Filter Topology PressureGrid PressureGaussian PressureSlope RigidityTheorem RigidityWinner RefreshNormal FlankLocal FlankTotal RefreshFrame RefreshPilot RefreshPlan RefreshGrid RefreshSupport RefreshSwap FlankGaussian FlankRefresh FlankBasis FlankL2
open scoped Classical

variable {m n K N s : ℕ} {G : Grid m} {B a p t : ℝ}

theorem block (hm : m = n*2^K) (hg : Experiment G p) (ht : 0 < t)
    (hs : s+N ≤ n) (hw : CombMesh.step (2^K) G.step ≤ B*p^(-(1:ℝ)/6))
    (hk : (N:ℝ)*CombMesh.step (2^K) G.step = (RigidityScale.length p:ℝ)) :
    CombCoupled.Block G (2^K) t p B (FlankBlock.point G K s) (FlankBlock.point G K (s+N)) := by
  have h := CombMesh.pos (by positivity : 0 < 2^K) G.pos
  refine ⟨hg.full,ht,by positivity,hw,hg.dimension,mul_nonneg (Nat.cast_nonneg _) h.le,
    (FlankBlock.mono G K hs).trans_eq ?_,?_⟩
  · unfold FlankBlock.point CombMesh.step
    rw [← mul_assoc,← Nat.cast_mul,← hm]
  rw [FlankBlock.point,FlankBlock.point,Nat.cast_add,add_mul,add_sub_cancel_left,hk]

/-- The rotation works for all aligned blocks and all comparison amplitudes.
Only the pilot cell rule may depend on the block and amplitude. -/
theorem unselected (hB : 0 ≤ B) (ha : a < 1/60) :
    ∀ᶠ p : ℝ in atTop, ∀ {m n K : ℕ} {G : Grid m}, Experiment G p → m = n*2^K →
      CombMesh.step (2^K) G.step ≤ B*p^(-(1:ℝ)/6) →
      ∃ T : System m n K, ∀ {s N : ℕ}, (hn : 0 < N) → s+N ≤ n →
        (N:ℝ)*CombMesh.step (2^K) G.step = (RigidityScale.length p:ℝ) →
        ∀ t ∈ Icc (pos (p+2)) (pos (p-1)),
        ∃ (S : Vec m → Finset (Fin N)) (hs : ∀ i, MeasurableSet {z | i ∈ S z}),
          let P := CombRefresh.policy T.R (FlankBlock.fine T s N) (FlankBlock.slot T s hn) S hs
          (∀ z, ((S z).card:ℝ) ≤ (12*√(RigidityRates.band p))^2 * Fintype.card (Fin N)) ∧
          (joint (Axis m)).real (CombRefresh.miss T.R G P t) ≤ p ^ (-(1:ℝ)/60) ∧
          Integrable (fun x => jump G T.R P t x ^ 2) (joint (Axis m)) ∧
          (∫ x, jump G T.R P t x ^ 2 ∂joint (Axis m)) ≤ p^(-a) := by
  filter_upwards [FlankL2.unselected hB ha,eventually_ge_atTop (125:ℝ)]
    with p h hp m n K G hg hm hw
  obtain ⟨T⟩ := exists_system hm G.size
  refine ⟨T,?_⟩
  intro s N hn hs hk t ht
  have hpos := lt_of_lt_of_le (show 0 < pos (p+2) by unfold pos; positivity) ht.1
  exact h T.R _ _ hg (block hm hg hpos hs hw hk) ht hk.ge (FlankBlock.supported T s G hm hn)

end OracleCount.Penalised.Extreme.Fast.FlankDyadic
