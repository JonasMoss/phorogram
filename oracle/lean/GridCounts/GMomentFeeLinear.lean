module
public import GridCounts.ConeLocal
import Mathlib.Tactic

/-! # Centering the mass for an affine target

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3). The change
of path by a linear function affects only the endpoint cost. Restrict
the centering identity to the part of the lattice used by the fit.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {M Y q : ℝ → ℝ} {a b s d p : ℝ} {x : ℕ → ℝ} {n : ℕ}

private theorem path_window_iff {F : ℝ → ℝ → ℝ} (ha : x 0 = a) (hb : x n = b) :
    BestPath S F x n ↔ BestPath (S ∩ Icc a b) F x n := by
  constructor
  · intro hx
    refine ⟨fun i hi => ⟨hx.mem i hi,ha.ge.trans (hx.ordered (Nat.zero_le i) hi),
      (hx.ordered hi le_rfl).trans hb.le⟩,hx.inc,?_⟩
    exact fun y m hl hr hm => hx.best y m hl hr (fun i hi => (hm i hi).1)
  · intro hx
    refine ⟨fun i hi => (hx.mem i hi).1,hx.inc,?_⟩
    intro y m hl hr hm hi
    have hy : StrictMonoOn y (Iic m) :=
      strictMonoOn_of_lt_add_one ordConnected_Iic fun i _ _ h => hi i h
    refine hx.best y m hl hr (fun i hil => ⟨hm i hil,?_,?_⟩) hi
    · exact (hl.trans ha).ge.trans (hy.monotoneOn (Nat.zero_le m) hil (Nat.zero_le i))
    · exact (hy.monotoneOn hil (mem_Iic.mpr le_rfl) hil).trans (hr.trans hb).le

theorem BestPath.fee_of_linear (hx : BestPath S (histogramFee M q p) x n)
    (ha : x 0 = a) (hb : x n = b) (hq : ∀ z, q z = q 0 + s*z)
    (h : CentredOn (S ∩ Icc a b) M (fun z => q z + d) Y) :
    BestPath S (fee Y (fun z => s*z) p) x n := by
  let g := fun z => s*z
  have hg : Continuous g := by unfold g; fun_prop
  let N := fun z => M z - q 0 * z
  have hn : BestPath (S ∩ Icc a b) (histogramFee N g p) x n := by
    refine ((path_window_iff ha hb).mp hx).recost ?_
    intro u _ v _ huv
    have hd := (sub_pos.mpr huv).ne'
    unfold histogramFee
    congr 1
    refine intervalIntegral.integral_congr fun z _ => ?_
    unfold N g
    rw [hq z]
    field_simp
    ring
  have hc : CentredOn (S ∩ Icc a b) N (fun z => g z + d) Y := by
    intro u hu v hv huv
    rw [h u hu v hv huv, show (fun z => q z + d) = (fun z => (g z + d) + q 0) by
      funext z; rw [hq z]; unfold g; ring]
    have hg' : Continuous (fun z => g z + d) := hg.add continuous_const
    rw [intervalIntegral.integral_add (hg'.intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul]
    unfold N
    ring
  have hzero : targetDrift (fun z => g z + d) g = 0 := by
    funext z
    simp [targetDrift]
  have he := hn.of_histogram hc (hg.add continuous_const) hg
  rw [hzero,sub_zero] at he
  exact (path_window_iff ha hb).mpr he

end OracleCount.GridCone
