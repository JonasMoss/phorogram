module
public import Penalised.FastSlopeBlockTheorem
import Mathlib.Tactic

/-! Absolute costs of stretched partitions, for removing exceptional observations in the expectation comparison. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockExpense
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite SlopeBlockIncrements SlopeBlockHeight SlopeBlockRate ScanSampleRate SlopeBlockBudget SlopeBlockSlope SlopeBlockReady SlopeBlockUniform SlopeBlockTheorem WienerReserve WienerClock WienerEdge WienerTilt WienerBlock LossTilt
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}
variable {m ε : ℝ}

variable {N : ℕ → ℕ} {V H U Y : ℕ → ℝ} {l A : ℝ}
variable {F : ℝ → ℝ} {s β J R q : ℝ}
variable {j k : ℕ} {c d z : ℝ}

theorem spacing_mem (hL : 4 ≤ L) (hp : p ∈ Icc (L/2) (2*L)) (hv : |v*z| ≤ L/2) :
    spacing L p v z ∈ Icc (1/2:ℝ) 2 := by
  obtain ⟨_,hq,hc,hd,_⟩ := WienerTilt.range hL hp.1 hv
  have he := spacing_cube hq hc
  have h₁ : (1/2:ℝ)^3 ≤ spacing L p v z ^ 3 := by
    rw [he,le_div_iff₀ hc]
    linarith [hp.1,(abs_le.mp hv).2]
  have h₂ : spacing L p v z ^ 3 ≤ (2:ℝ)^3 := by
    rw [he,div_le_iff₀ hc]
    linarith [hp.2,(abs_le.mp hv).1]
  exact ⟨le_of_not_gt fun h => h₁.not_gt (pow_lt_pow_left₀ h hd.le (by decide)),
    le_of_not_gt fun h => h₂.not_gt (pow_lt_pow_left₀ h (by norm_num) (by decide))⟩

theorem edge (hL : 4 ≤ L) (hp : L/2 ≤ p) (hv : |v*z| ≤ L/2) (W : Path) (e : Bin) :
    |LossTilt.cost L p v z (cubic e+1-LongResponse.clock L p (v*z)*xterm W e)
      (Local.noise W e) (LossTilt.q L p v z)| ≤ factor L p v z * mag W e := by
  obtain ⟨hl,hq,_,_,hf,ht⟩ := WienerTilt.range hL hp hv
  have hq' : |LossTilt.q L p v z| ≤ 1 := by
    rw [LossTilt.q,abs_div,abs_of_pos hq,div_le_iff₀ hq]
    have ht' : |v*z/L| ≤ 1/2 := by
      rw [abs_div,abs_of_pos hl,div_le_iff₀ hl]
      linarith
    rw [abs_le]
    constructor <;> linarith [abs_le.mp ht']
  rw [LossTilt.cost,abs_mul,abs_of_pos (show 0 < p/spacing L p v z from hf)]
  refine mul_le_mul_of_nonneg_left ?_ hf.le
  refine (abs_sub ..).trans (add_le_add ((abs_sub ..).trans (add_le_add ?_ ?_)) ?_)
  · simpa using abs_add_le (cubic e) 1
  · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ht
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hq'

theorem expense (hL : 4 ≤ L) (hp : L/2 ≤ p) (hv : |v*z| ≤ L/2)
    (ht : 0 < T) (hδ : 0 < δ) (a : ℝ) (W : Path) (h : Fits 0 T D) :
    let d := spacing L p v z
    |WienerPhysical.expense L p v z W (WienerAffine.stretch a (√d) D)| ≤
      p*(δ*reserve T (look a d W)+2*T/δ) := by
  obtain ⟨hl,hq,hc,hd,hf,_⟩ := WienerTilt.range hL hp hv
  let d := spacing L p v z
  let V := look a d W
  have hm : (∑ e ∈ D, mag V e) ≤ δ*reserve T V + 2*T/δ := by
    refine (Finset.sum_le_sum (s := D) fun e _ => WienerRare.young hδ (mag V e)).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one_div]
    exact add_le_add (mul_le_mul_of_nonneg_left (sum_sq V h) hδ.le)
      (div_le_div_of_nonneg_right (WienerReserve.card h ht) hδ.le)
  have ha : |adjusted L p v z V D| ≤ factor L p v z * (δ*reserve T V+2*T/δ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun e _ => edge hL hp hv V e)).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hm hf.le
  dsimp only
  rw [WienerPhysical.expense_eq hl hq hc a W h,abs_mul,abs_of_pos hd]
  refine (mul_le_mul_of_nonneg_left ha hd.le).trans_eq ?_
  rw [← mul_assoc,WienerTilt.factor,mul_div_cancel₀ _ hd.ne']

end OracleCount.Penalised.Extreme.Fast.SlopeBlockExpense
