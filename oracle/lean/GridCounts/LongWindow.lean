module
public import GridCounts.LongBin
public import GridCounts.WindowComparison
import Mathlib.Tactic

/-! # Fitting a window inside a steep region

For oracle/notes/ratio-one-general.md, §2 and §3, Corollary 3. Reserve
half the allowed slope error for the pilot. The middle half of the
reference interval is protected by the long-bin estimate.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {f q : ℝ → ℝ} {n j : ℕ} {a A B M D δ ζ ρ R T G : ℝ}
  {x : ℕ → ℝ} {z : Fin n → ℝ}

/-- All these conditions concern the reference density and window locations. -/
structure SampleWindow.Guarded (v : SampleWindow n T G a δ R f) (ζ : ℝ) : Prop where
  left : v.A+(v.B-v.A)/4 ≤ v.L
  right : v.U ≤ v.B-(v.B-v.A)/4
  length : 16*(log (n:ℝ)/T) ≤ v.B-v.A
  core : Icc v.A v.B ⊆ SteepCore f δ ζ
  close : ∀ t ∈ Ioo v.A v.B, |deriv f t-v.σ| ≤ |v.σ|/(2*10^27)

theorem LongPilot.slope (he : LongPilot f q M ρ) (hf : BoundedSlope A B D f)
    (hA : ρ ≤ A) (hB : B ≤ 1-ρ) : BoundedSlope A B (D+ρ) q := by
  have hi := he.interior
  have hc := hi.cont.mono (Icc_subset_Icc hA hB)
  have hd := hi.diff.mono (Ioo_subset_Ioo hA hB)
  have hq : DifferentiableOn ℝ q (Ioo A B) := by simpa using hd.add hf.diff
  refine ⟨add_nonneg hf.nonneg hi.nonneg,by simpa using hc.add hf.cont,hq,?_⟩
  intro t ht
  have h := hi.bound t (Ioo_subset_Ioo hA hB ht)
  rw [deriv_sub (hq.differentiableAt (isOpen_Ioo.mem_nhds ht))
    (hf.diff.differentiableAt (isOpen_Ioo.mem_nhds ht))] at h
  linarith only [h,hf.bound t ht,abs_sub_abs_le_abs_sub (deriv q t) (deriv f t)]

theorem LongPilot.physical {v : SampleWindow n T G a δ R f} (he : LongPilot f q M ρ)
    (hv : v.Guarded ζ) (hζ : ρ ≤ ζ) (hρ : ρ ≤ δ/(2*10^27)) :
    PhysicalSlope v.A v.B v.σ q := by
  have hsub : Icc v.A v.B ⊆ Icc ρ (1-ρ) := by
    intro t ht
    obtain ⟨u,w,hu,hw,_,hl,hr⟩ := hv.core ht
    exact ⟨by linarith,by linarith⟩
  have hab := (v.left.trans_lt v.ordered).le.trans v.right
  have hA := (hsub (left_mem_Icc.mpr hab)).1
  have hB := (hsub (right_mem_Icc.mpr hab)).2
  have hi := he.interior
  have hd := hi.diff.mono (Ioo_subset_Ioo hA hB)
  have hq : DifferentiableOn ℝ q (Ioo v.A v.B) := by simpa using hd.add v.slope.diff
  refine ⟨by simpa using (hi.cont.mono hsub).add v.slope.cont,hq,?_⟩
  intro t ht
  have h := hi.bound t (Ioo_subset_Ioo hA hB ht)
  rw [deriv_sub (hq.differentiableAt (isOpen_Ioo.mem_nhds ht))
    (v.slope.diff.differentiableAt (isOpen_Ioo.mem_nhds ht))] at h
  exact (abs_sub_le _ (deriv f t) _).trans (by linarith only [h,hv.close t ht,hρ,v.steep])

theorem NoLongBins.window_fit {v : SampleWindow n T G a δ R f}
    (h : NoLongBins a (1/G) (log (n:ℝ)/T) δ ζ M ρ (observedMass n (draw n z)) f)
    (he : LongPilot f q M ρ) (hv : v.Guarded ζ) (hζ : ρ ≤ ζ) (hρ : ρ ≤ δ/(2*10^27))
    (hx : BestPath (latticeSites a (1/G)) (windowFee z T G q 0) x j)
    (hl : x 0 = 0) (hr : x j = 1) :
    WindowFit z T G 0 a v.A v.B v.L v.U v.σ q 0 x j := by
  have hsub : x '' Iic j ⊆ Icc 0 1 := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨hl ▸ hx.ordered (Nat.zero_le i) hi,hr ▸ hx.ordered hi le_rfl⟩
  refine ⟨he.physical hv hζ hρ,by simp,hx,hl.le.trans (v.lower.trans v.left),
    (v.right.trans v.upper).trans hr.ge,Or.inr ⟨hv.left,hv.right,?_⟩⟩
  intro i hi hiL hiU
  have hx' : BestPath (latticeSites a (1/G)) (histogramFee (observedMass n (draw n z)) q 0) x j := by
    simpa [windowFee,samplePrice] using hx
  have hmeet : (Icc (x i) (x (i+1)) ∩ SteepCore f δ ζ).Nonempty := by
    have hab := (v.left.trans_lt v.ordered).le.trans v.right
    refine ⟨max (x i) v.A,⟨le_max_left _ _,max_le (hx.inc i hi).le (by linarith)⟩,
      hv.core ⟨le_max_right _ _,max_le (by linarith) hab⟩⟩
  linarith only [h he hx' hsub i hi hmeet,hv.length]

end OracleCount.GridCone
