module
public import Penalised.FastSlopeBlockPressure
import Mathlib.Tactic

/-! Changing coordinates of a whole physical patch on a fixed span, including the inverse map. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockSpan
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite SlopeBlockIncrements SlopeBlockHeight SlopeBlockRate ScanSampleRate SlopeBlockBudget SlopeBlockSlope SlopeBlockReady SlopeBlockUniform SlopeBlockTheorem WienerReserve WienerClock WienerEdge WienerTilt WienerBlock LossTilt SlopeBlockExpense SlopeBlockMask SlopeBlockRestricted SlopeBlockSandwich
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}
variable {m ε : ℝ}

variable {N : ℕ → ℕ} {V H U Y : ℕ → ℝ} {l A : ℝ}
variable {F : ℝ → ℝ} {s β J R q : ℝ}
variable {j : ℝ} {k : ℕ} {c d z : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Set Ω} {V₀ : Ω → Path}

variable {data : Ω → Fin n → ℝ}

def Range (y h r a T d : ℝ) (D : Bins) :=
  Piece (coord y h r a) (coord y h r (a+T)) D ∧
    ∀ e ∈ D, e.2-e.1 ∈ Icc (h*r*d/2) (2*(h*r*d))

theorem represent (hh : 0 < h) (hr : 0 < r) (hd : 0 < d) (hD : Range y h r a T d D) :
    ∃ A, Fits 0 (T/d) A ∧ SlopeBlockPatch.cells y h r (WienerAffine.stretch a (√d) A) = D := by
  let c := coord y h r a
  let q := h*r*d
  have hq : 0 < q := by unfold q;positivity
  let g := coord (-c/q) q⁻¹ 1
  have eq (x : ℝ) : g x = (x-c)/q := by unfold g coord;ring
  have ha : g c = 0 := by rw [eq,sub_self,zero_div]
  have ht : g (coord y h r (a+T)) = T/d := by
    rw [eq]
    unfold c q coord
    field_simp
    ring
  refine ⟨WienerMap.image g D,⟨?_,?_⟩,?_⟩
  · have hs : Piece (g c) (g (coord y h r (a+T))) (WienerMap.image g D) :=
      piece hD.1 (inv_pos.mpr hq) zero_lt_one (-c/q)
    rwa [ha,ht] at hs
  · intro _ he
    obtain ⟨e,he',rfl⟩ := Finset.mem_image.mp he
    change g e.2 - g e.1 ∈ _
    rw [eq,eq,← sub_div,sub_sub_sub_cancel_right]
    obtain ⟨hl,hu⟩ := hD.2 _ he'
    rw [mem_Icc,le_div_iff₀ hq,div_le_iff₀ hq]
    unfold q
    constructor <;> linarith
  have hi (x : ℝ) : coord y h r (WienerAffine.atTime a (√d) (g x)) = x := by
    rw [WienerAffine.atTime,sq_sqrt hd.le,eq]
    unfold q c coord
    field_simp
    ring
  unfold SlopeBlockPatch.cells WienerAffine.stretch WienerMap.image
  rw [Finset.image_image,Finset.image_image]
  have hid : ((WienerMap.pair (coord y h r) ∘
      WienerMap.pair (WienerAffine.atTime a (√d))) ∘ WienerMap.pair g) = id := by
    ext e <;> simp only [Function.comp_apply,WienerMap.pair,id_eq,hi]
  rw [hid,Finset.image_id]

end OracleCount.Penalised.Extreme.Fast.SlopeBlockSpan
