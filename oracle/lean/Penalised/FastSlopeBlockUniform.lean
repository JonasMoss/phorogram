module
public import Penalised.FastSlopeBlockReady
import Mathlib.Tactic

/-! Simultaneous tilted comparisons over real cuts with arbitrary polynomial accuracy. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockUniform
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite SlopeBlockIncrements SlopeBlockHeight SlopeBlockRate ScanSampleRate SlopeBlockBudget SlopeBlockSlope SlopeBlockReady
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}
variable {m ε : ℝ}

variable {N : ℕ → ℕ} {V H U Y : ℕ → ℝ} {l A : ℝ}
variable {F : ℝ → ℝ} {s β J R q : ℝ}

variable {k : ℕ}

def charge (α γ p v u y h r L : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (W : Path)
    (x t : ℝ) (D : Bins) :=
  SlopeBlockCompare.base α p u y h r L x t X W -
    PressureValue.scoreAt α γ f h L p v X (SlopeBlockPatch.cells y h r D)/h

structure Accurate (α γ u y h r L w T : ℝ) (k : ℕ)
    (f : ℝ → ℝ) (X : Fin n → ℝ) (W : Path) : Prop where
  legal : ∀ {x t D}, 0 ≤ x → x < t → t ≤ T → Regular x t D →
    Feasible w (coord y h r x) (coord y h r t) (SlopeBlockPatch.cells y h r D)
  approx : ∀ {x t D}, 0 ≤ x → x < t → t ≤ T → Regular x t D →
    ∀ {p v : ℝ}, |p| ≤ 2*L → |v| ≤ 1 →
    |charge α γ p v u y h r L f X W x t D -
      u^α * WienerPhysical.expense L p v (u^γ/u^α) W D| ≤ (t-x)*(1/L^k)

theorem accurate (hf : H1Density f) (P : RawSmooth.Piece f F a q l A s J M β)
    (hl : 0 < l) (hs : 0 < s) (hβ : 0 < β) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hc : (n:ℝ)*h^3 = L) (rd : SlopeBlockReady.Ready α γ l A s J M β h w L Z k)
    (g : Good h Z (ext f) X B) (hy : y ∈ Icc a q) (ht : T ∈ Icc 0 (L^5))
    (hend : coord y h (SlopeBlockSlope.radius (ext f y) (F y)) T ≤ q) :
    let u := ext f y
    let r := SlopeBlockSlope.radius u (F y)
    let V := read (slope u (F y)) (prim (ext f) y) (h*r*u) B
    Accurate α γ u y h r L w T k f X V := by
  have hp := site hf P hl hs hβ hy (rd.level.trans rd.cap) rd.level
    rd.positive rd.small rd.floor rd.ceiling rd.height rd.deriv ⟨ht.1,ht.2.trans rd.span⟩
    hend rd.clock
  have hM := ((abs_nonneg _).trans (P.slope _ hy)).trans P.ceiling
  have hh := rd.positive
  have hε : 0 ≤ remainder M β h Z := by unfold remainder; positivity
  have hn := (div_le_div_of_nonneg_left (show 0 ≤ h*reach Z by unfold reach;positivity)
    hl (P.lower _ hy)).trans rd.rel
  have c := SlopeBlockControl.control hp g hc γ hε hn
  have hw := (bounds hl ⟨P.lower _ hy,P.upper _ hy⟩ hs ⟨P.steep _ hy,P.slope _ hy⟩).1
  have hw' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw hh.le)
    (by norm_num : (0:ℝ) ≤ 4)
  intro u r V
  constructor
  · exact fun _ _ _ hD => feasible hp.scale hD (rd.width.trans hw') y
  intro x t D hx hxt ht' hD p v hprice hv
  have c' : Control γ (slope u (F y)) u y h r L (reach Z)
      (precision h Z (remainder M β h Z)) x t (ext f) X V :=
    ⟨c.scale,c.window,c.size,c.cont,fun z hz => c.truth z (Icc_subset_Icc hx ht' hz),
      fun e he he' => c.counts e (hx.trans he) (he'.trans ht')⟩
  have hbound := SlopeBlockBudget.estimate ha hg hl ⟨P.lower _ hy,P.upper _ hy⟩ hh
    ⟨(zero_le_one.trans rd.level),rd.cap⟩ ⟨hp.scale.length.le,hp.upper⟩
    (hprice.trans (by gcongr; exact rd.cap)) hv hε
  exact (c'.compare ha hg p v (rd.cutoff.trans_le hw') hxt hD).trans
    (mul_le_mul_of_nonneg_left (hbound.trans rd.error) (sub_pos.mpr hxt).le)

end OracleCount.Penalised.Extreme.Fast.SlopeBlockUniform
