module
public import GridCounts.StableCellPair
public import GridCounts.StableCellSelect
import Mathlib.Tactic

/-! # Independent tests for similar heights along a chain

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each pair test reads one centered trace. Consecutive traces share at
most their endpoints, so requiring all n tests costs a factor 2⁻ⁿ.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def cellChain (u a D : ℝ) (n : ℕ) (W : ℝ → ℝ) : Prop :=
  ∀ i : ℕ, i < n → cellPair u (a+i*(65537*D)) D W

theorem cellChain_trace {u D a : ℝ} {n : ℕ} (hD : 0 < D) (p : Path × Path) :
    cellChain u a D n (slopeTrace a (a+n*(65537*D)) p) ↔ cellChain u a D n (linePath p) := by
  refine forall_congr' fun i => forall_congr' fun hi => cellPair_trace hD
    (le_add_of_nonneg_right (by positivity)) ?_ p
  have hle : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  rw [add_assoc,← add_one_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hle (by positivity)) _

private theorem chain_bound {u D : ℝ} (hu : 0 < u) (hD : 0 < D) (a : ℝ) (n : ℕ) :
    lineLaw.real {p | cellChain u a D n (linePath p)} ≤ (1/2:ℝ)^n := by
  let d := 65537*D
  let E (i : ℕ) := {W | cellPair u (a+i*d) D W}
  have hd : 0 < d := by unfold d; positivity
  have he (i : ℕ) : cellEvent a d E i = {p | cellPair u (a+i*d) D (linePath p)} := by
    ext p
    exact cellPair_trace hD le_rfl (by unfold d; linarith) p
  have hset : {p | cellChain u a D n (linePath p)} = ⋂ i ∈ range n, cellEvent a d E i := by
    ext p
    simp only [he,Set.mem_iInter,mem_range,Set.mem_ofPred_eq,cellChain,d]
  have hi := iIndepFun_iff_measure_inter_preimage_eq_mul.mp (cell_trace_indep (a := a) hd)
    (range n) (sets := E) (fun _ _ => cellPair_measurable hu _ _)
  rw [hset]
  unfold cellEvent
  rw [measureReal_def,hi,ENNReal.toReal_prod]
  refine (prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
    (g := fun _ => (1/2:ℝ)) ?_).trans_eq (by rw [prod_const,card_range])
  intro i _
  change lineLaw.real (cellEvent a d E i) ≤ 1/2
  rw [he]
  exact cellPair_bound hu hD _

theorem cellChain_small {D u : ℝ} {n J : ℕ} (hu : 0 < u) (hD : 0 < D)
    (hn : 3*(2*J+2) ≤ n) (a : ℝ) :
    let L := n*(65537*D)
    cellSmall a L J (fun i => {W | cellChain u (a+i*L) D n W}) := by
  intro L
  constructor
  · intro i
    simp only [cellChain,Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => cellPair_measurable hu _ _
  intro i
  have he : a+((i:ℝ)+1)*L = a+i*L+n*(65537*D) := by unfold L; ring
  unfold cellEvent
  rw [he]
  simp only [Set.preimage,Set.mem_ofPred_eq,cellChain_trace hD]
  refine (chain_bound hu hD _ n).trans ?_
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hn).trans_eq ?_
  rw [pow_mul]
  norm_num

end OracleCount.GridCone
