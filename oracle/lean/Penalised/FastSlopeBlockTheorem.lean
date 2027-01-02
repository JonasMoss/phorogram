module
public import Penalised.FastSlopeBlockUniform
import Mathlib.Tactic

/-! Unconditional simultaneous empirical comparison on the interior of all the slope pieces. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockTheorem
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite SlopeBlockIncrements SlopeBlockHeight SlopeBlockRate ScanSampleRate SlopeBlockBudget SlopeBlockSlope SlopeBlockReady SlopeBlockUniform
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}
variable {m ε : ℝ}

variable {N : ℕ → ℕ} {V H U Y : ℕ → ℝ} {l A : ℝ}
variable {F : ℝ → ℝ} {s β J R q : ℝ}

variable {k : ℕ} {S : Bins}

def motion (f : ℝ → ℝ) (y h : ℝ) :=
  read (slope (ext f y) (deriv f y)) (prim (ext f) y)
    (h*PressureIntegral.radius f y*ext f y)

def Applies (α γ h L w : ℝ) (k : ℕ) (f : ℝ → ℝ) (e : Bin)
    (X : Fin n → ℝ) (B : Path) :=
  ∀ y ∈ Ioo e.1 e.2, ∀ T ∈ Icc 0 (L^5), coord y h (PressureIntegral.radius f y) T ≤ e.2 →
    SlopeBlockUniform.Accurate α γ (ext f y) y h (PressureIntegral.radius f y) L w T k f X
      (motion f y h B)

theorem law (hf : H1Density f) (P : MarkedPieces.Conditions f D S l A)
    (he : e ∈ S) (hy : y ∈ Ioo e.1 e.2) (hh : 0 < h) :
    MeasurePreserving (motion f y h) wiener wiener := by
  obtain ⟨F,s,J,M,β,hs,_,_,_,h⟩ := P.slope e he
  have hu := P.pos.trans_le (h.lower _ (Ioo_subset_Icc_self hy))
  have hm : 0 < |deriv f y| := by
    rw [(h.deriv _ hy).deriv]
    exact hs.trans_le (h.steep _ (Ioo_subset_Icc_self hy))
  have hr : 0 < PressureIntegral.radius f y := radius_pos hu hm
  exact SlopeBlockClock.law (prim_zero.symm.trans_le
    (hf.dens.mono (h.left.trans hy.1.le))) (mul_pos (mul_pos hh hr) hu) _

theorem every (reg : Regime atTop N V H U) (hf : H1Density f)
    (P : MarkedPieces.Conditions f D S l A) (ha : 0 ≤ α) (hg : 0 ≤ γ) (k : ℕ) :
    ∀ᶠ i in atTop, ∀ e ∈ S, ∀ X B, Good (H i) (capN (N i)) (ext f) X B →
      Applies α γ (H i) (V i) (U i) k f e (n := N i) X B := by
  apply (eventually_all_finset S).mpr
  intro e he
  obtain ⟨F,s,J,M,β,hs,_,_,hβ,h⟩ := P.slope e he
  have hj : 0 < J := hs.trans_le ((h.steep _ (left_mem_Icc.mpr
    (P.partition.proper _ (P.subset he)).2.1.le)).trans (h.slope _ (left_mem_Icc.mpr
      (P.partition.proper _ (P.subset he)).2.1.le)))
  filter_upwards [SlopeBlockReady.ready reg P.pos hj hβ α γ A s M k,reg.cube]
    with i hr hc X B hb y hy T ht hd
  rw [PressureIntegral.radius,(h.deriv _ hy).deriv] at hd
  unfold motion PressureIntegral.radius
  rw [(h.deriv _ hy).deriv]
  exact accurate hf h P.pos hs hβ ha hg hc hr hb (Ioo_subset_Icc_self hy) ht hd

/-- A single joint law and a single exceptional set per row.
Both exponents may be chosen arbitrarily before taking the limit. -/
theorem simultaneous (reg : Regime atTop N V H U) (hf : H1Density f)
    (P : MarkedPieces.Conditions f D S l A) (ha : 0 ≤ α) (hg : 0 ≤ γ) (k j : ℕ) :
    ∀ᶠ i in atTop, ∃ (μ : Measure (ScanHungarian.Input (N i))) (E : Set (ScanHungarian.Input (N i))),
      IsProbabilityMeasure μ ∧ MeasurePreserving (obs f) μ (ScanPooled.data f (N i)) ∧
      MeasurePreserving driver μ wiener ∧ MeasurableSet E ∧ μ.real E ≤ 1/(N i:ℝ)^j ∧
      ∀ᵐ ω ∂μ, ω ∉ E → ∀ e ∈ S,
        Applies α γ (H i) (V i) (U i) k f e (obs f ω) (driver ω) := by
  obtain ⟨C,c,hC,hc,h⟩ := exists_coupling
  filter_upwards [reg.size.eventually (eventually_gt_atTop 0),
    SlopeBlockConfidence.high reg hC hc j,every reg hf P ha hg k] with i hn hp he
  obtain ⟨μ,hμ⟩ := h hf _ hn
  obtain ⟨E,hm,ht,hw⟩ := hp hμ
  exact ⟨μ,E,hμ.prob,hμ.law,hμ.motion,hm,ht,hw.mono fun ω h' ho e hS => he e hS _ _ (h' ho)⟩

end OracleCount.Penalised.Extreme.Fast.SlopeBlockTheorem
