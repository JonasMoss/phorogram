module
public import Penalised.FastSlopeBlockPair
import Mathlib.Tactic

/-! One-sided empirical pressure repair on a common span. The two signs use the identical unperturbed price and the original divergence. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockRepair
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite SlopeBlockIncrements SlopeBlockHeight SlopeBlockRate ScanSampleRate SlopeBlockBudget SlopeBlockSlope SlopeBlockReady SlopeBlockUniform SlopeBlockTheorem WienerReserve WienerClock WienerEdge WienerTilt WienerBlock LossTilt SlopeBlockExpense SlopeBlockMask SlopeBlockRestricted SlopeBlockSandwich SlopeBlockSpan SlopeBlockPair
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}
variable {m ε : ℝ}

variable {N : ℕ → ℕ} {V H U Y : ℕ → ℝ} {l A : ℝ}
variable {F : ℝ → ℝ} {s β J R q : ℝ}

variable {S : Bins}

/-- All input widths in [d/2,2d] in normalised units. No alignment assumption
on the ends or the interior cuts, and no sample-independent proxy for the loss. -/
theorem block (reg : Regime atTop N V H U) (hf : H1Density f)
    (P : MarkedPieces.Conditions f D S l A) (ha : 0 ≤ α) (hg : 0 ≤ γ) (k m : ℕ) :
    ∀ᶠ i in atTop, ∃ (μ : Measure (ScanHungarian.Input (N i))) (E : Set (ScanHungarian.Input (N i))),
      IsProbabilityMeasure μ ∧ MeasurePreserving (obs f) μ (ScanPooled.data f (N i)) ∧
      MeasurePreserving driver μ wiener ∧ MeasurableSet E ∧ μ.real E ≤ 1/(N i:ℝ)^m ∧
      ∀ e ∈ S, ∀ y ∈ Ioo e.1 e.2, ∀ p ∈ Icc (V i/2) (2*V i), ∀ v, |v| ≤ 1 →
        ∀ a, 0 ≤ a → ∀ T : ℝ, 8 ≤ T →
        let r := PressureIntegral.radius f y
        a+T ≤ (V i)^5 → coord y (H i) r (a+T) ≤ e.2 →
        ∀ E' : Set (ScanHungarian.Input (N i)), E ⊆ E' → MeasurableSet E' →
          ∀ δ > 0, μ.real E' ≤ δ^2 → ∀ ε > 0,
          Repair μ E' (obs f) α γ p v (ext f y) y (H i) r (V i) (U i) a T ε δ f k := by
  let c := A^γ/l^α
  filter_upwards [SlopeBlockPressure.block reg hf P ha hg k m,reg.pos,
    reg.level.eventually (eventually_ge_atTop 4),
    reg.level.eventually (eventually_ge_atTop (2*c))] with i hi hh hL hc
  obtain ⟨μ,E,hμ,hm,hV,hE,hp,hall⟩ := hi
  refine ⟨μ,E,hμ,hm,hV,hE,hp,?_⟩
  intro e he y hy p hp v hv a h₀ T hT r hlen hend E' hsub he' δ hδ hδ' ε hε
  obtain ⟨h₁,_,h₂⟩ := P.partition.proper _ (P.subset he)
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨h₁.trans hy.1.le,hy.2.le.trans h₂⟩
  have hu := P.pos.trans_le (P.lower _ hy')
  have hr : 0 < r := by
    obtain ⟨F,s,J,M,β,hs,_,_,_,h⟩ := P.slope e he
    have hq : 0 < |deriv f y| := by
      rw [(h.deriv _ hy).deriv]
      exact hs.trans_le (h.steep _ (Ioo_subset_Icc_self hy))
    exact radius_pos hu hq
  let z := PressureIntegral.ratio f α γ y
  have hz : |z| ≤ c := by
    obtain ⟨hl,hh⟩ := PressureIntegral.ratio_bound P ha hg hy'
    exact (abs_of_nonneg hl).trans_le hh
  have hd (b : ℝ) (hb : |b| ≤ 1) : spacing (V i) p b z ∈ Icc (1/2:ℝ) 2 := by
    apply spacing_mem hL hp
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (hz.trans (by linarith))
  have hs (b : ℝ) (hb : |b| ≤ 1) :
      Sandwich μ E' (obs f) (motion f y (H i) ∘ driver) α γ p b (ext f y) y (H i) r (V i)
        (U i) a c ε δ f (T/spacing (V i) p b z) k := by
    let d := spacing (V i) p b z
    have hd' : 0 < d := (by norm_num : (0:ℝ) < 1/2).trans_le (hd b hb).1
    have hj : 4 ≤ T/d := (le_div_iff₀ hd').mpr (by
      have : d ≤ 2 := (hd b hb).2
      linarith)
    have ht := hall e he y hy p hp b hb (T/d) hj a h₀
    dsimp only at ht
    rw [div_mul_cancel₀ _ hd'.ne'] at ht
    exact ht hlen hend E' hsub he' δ hδ hδ' ε hε
  exact SlopeBlockPair.compare hh hr hu (by linarith [hp.1]) (by linarith) hδ.le
    (hd v hv).1 (hd 0 (by norm_num)).1 (hs v hv) (hs 0 (by norm_num))

end OracleCount.Penalised.Extreme.Fast.SlopeBlockRepair
