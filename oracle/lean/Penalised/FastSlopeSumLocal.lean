module
public import Penalised.FastSlopeSumFree
import Mathlib.Tactic

/-! Cancellation of the exterior against a zero-tilt competitor for the empirical pressure. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumLocal
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumCut SlopeSumForce SlopeSumMany ShapeResidual ShapeSplit SlopeSumMarked SlopeSumBounds SlopeSumEnvelope SlopeSumInsert SlopeSumExpectation SlopeSumInsertion SlopeSumFrame SlopeSumGrid SlopeSumTiling SlopeSumGlue SlopeSumBoundary SlopeSumFit PressureValue OuterCode SlopeSumClip SlopeSumFree SlopeSumOptimum
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T : ℝ}
  {F H : (ℝ × ℝ) → ℝ} {G : Finset ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
variable {Q : Measure ℝ}
variable {k : ℕ} {ε : ℝ}
variable {γ v : ℝ} {ν : Measure (Fin n → ℝ)} {P : ℝ → Bins}

def loose (G : Finset ℝ) (f : ℝ → ℝ) (α γ w h L p v : ℝ) (Y : Fin n → ℝ) :=
  ∑ x ∈ G, free f α γ w h L p v x Y

def avgLoose (G : Finset ℝ) (f : ℝ → ℝ) (n : ℕ) (α γ w h L p v : ℝ) :=
  ∫ Y, loose G f α γ w h L p v Y ∂ScanPooled.data f n

def change (G : Finset ℝ) (f : ℝ → ℝ) (n : ℕ) (α γ w h L p v : ℝ) :=
  avgLoose G f n α γ w h L p v - avgLoose G f n α γ w h L p 0

theorem integrable [IsFiniteMeasure ν] (R : SlopeSumOptimum.Ready n k G f α γ w h L p v) (hv : 0 ≤ v) :
    Integrable (loose G f α γ w h L p v) ν :=
  integrable_finsetSum G fun x hx => SlopeSumFree.integrable (R x hx) hv

theorem lower (R₀ : SlopeSumOptimum.Ready n k G f α γ w h L p 0)
    (hE : Frame w G (tileWidth h L) B) (hs : Separate G (tileWidth h L))
    (hL : 0 ≤ L) (hb : PressureValue.Bounded n α γ f w h L p 0) (Y : Fin n → ℝ) :
    scoreAt α γ f h L p 0 Y B + loose G f α γ w h L p 0 Y ≤
      PressureValue.value α γ f w h L p 0 Y := by
  apply le_of_forall_pos_le_add
  intro ε he
  let d := ε / (G.card+1:ℝ)
  have hd : 0 < d := by unfold d; positivity
  choose! Q hQ hu using fun x hx => SlopeSumFree.approx (R₀ x hx) Y hd
  have hm := Finset.sum_le_sum hu
  simp only [SlopeSumClip.unperturbed hL,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hm
  have hε : (G.card:ℝ)*d ≤ ε := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  have hc := PressureValue.major hb Y (SlopeSumFrame.valid hE hs hQ)
  rw [score_glue hE hs (fun x hx => (hQ x hx).1)] at hc
  unfold SlopeSumBundle.total at hc
  unfold loose
  linarith only [hm,hc,hε]

theorem point (R : Safe n k f α γ w h L) (hP : Conditions f D S l U)
    (ht : Tiling G S (tileWidth h L)) (hu : w ≤ 1) (hx : 6*w ≤ tileWidth h L)
    (hp : p ∈ Icc (L/2) (2*L)) (hv : 0 ≤ v)
    (Rv : SlopeSumOptimum.Ready n k G f α γ w h L p v) (R₀ : SlopeSumOptimum.Ready n k G f α γ w h L p 0)
    (hb : PressureValue.Bounded n α γ f w h L p 0) (hi : Allows n Y α w h L ε) :
    PressureValue.value α γ f w h L p v Y ≤ PressureValue.value α γ f w h L p 0 Y +
      (loose G f α γ w h L p v Y - loose G f α γ w h L p 0 Y) + ε := by
  refine PressureValue.below Y (OuterSkip.unit_fits hu le_rfl le_rfl).1 ?_
  intro C hC
  have hL : 0 ≤ L := by linarith [R.level]
  obtain ⟨E,Q,hE,hq,hde⟩ := decompose_marked hP ht R.width hx hi hp
    (SlopeSumClip.bounded hL γ f h v Y) hC
  simp only [← SlopeSumClip.expression] at hde
  have hlo := lower R₀ hE ht.sep hL hb Y
  have h₁ := (SlopeSumClip.sandwich R hv hC.1.proper Y p).1
  have h₂ := (SlopeSumClip.sandwich R hv hE.proper Y p).2
  have h₃ := Finset.sum_le_sum fun x hx => SlopeSumFree.above (Rv x hx) hv Y (hq x hx)
  unfold loose at *
  linarith only [hde,hlo,h₁,h₂,h₃]


theorem widths (R : Safe n k f α γ w h L) (hw : 4*L*w ≤ h) :
    w ≤ 1 ∧ 6*w ≤ tileWidth h L := by
  have h₁ := mul_le_mul_of_nonneg_right R.level R.width.le
  have h₂ := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith [R.level] : 1 ≤ L)
    (n := 4)) R.small.1.le
  unfold tileWidth
  constructor <;> linarith only [R.width,R.small.2,h₁,h₂,hw]

/-- The exterior may contain arbitrary bins and entire flat pieces. -/
theorem positive (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (ha : 0 ≤ α) (hg : 0 ≤ γ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ p ∈ Icc (V i/2) (2*V i), ∀ v ∈ Icc (0:ℝ) 1,
      ∀ G, Tiling G S (tileWidth (W i) (V i)) →
        V i * ((PressureValue.pressure α γ f (N i) (A i) (W i) (V i) p v -
          PressureValue.pressure α γ f (N i) (A i) (W i) (V i) p 0) -
          change G f (N i) α γ (A i) (W i) (V i) p v) ≤ ε := by
  have := hf.prob
  obtain ⟨k,hk⟩ := SlopeSumSample.safe reg hf P ha hg
  filter_upwards [hk,SlopeSumBounds.bounded reg P ha hg,PressureValue.bounds reg hf P ha hg,
    SlopeSumInsertion.expected reg hf P ha he] with i hi hB hb hj p hp v hv G hG
  obtain ⟨R,hw,hc⟩ := hi
  obtain ⟨hu,hx⟩ := widths R hw
  obtain ⟨J,hJ,_,hm,hall⟩ := hj
  have h₀ : SlopeSumOptimum.Ready (N i) k G f α γ (A i) (W i) (V i) p 0 :=
    fun _ hy => site R hw hc P hB hG hp (by norm_num) hy
  have hᵥ : SlopeSumOptimum.Ready (N i) k G f α γ (A i) (W i) (V i) p v :=
    fun _ hy => site R hw hc P hB hG hp (by rw [abs_of_nonneg hv.1];exact hv.2) hy
  have i₀ := PressureValue.integrable (μ := ScanPooled.data f (N i)) R.cont hg hu (hb p 0)
  have iᵥ := PressureValue.integrable (μ := ScanPooled.data f (N i)) R.cont hg hu (hb p v)
  have j₀ := integrable (ν := ScanPooled.data f (N i)) h₀ le_rfl
  have jᵥ := integrable (ν := ScanPooled.data f (N i)) hᵥ hv.1
  have hh := integral_mono_ae iᵥ ((i₀.add (jᵥ.sub j₀)).add hJ)
    (hall.mono fun Y hy => point R P hG hu hx hp hv.1 hᵥ h₀ (hb p 0) hy)
  rw [integral_add' (i₀.add (jᵥ.sub j₀)) hJ,integral_add' i₀ (jᵥ.sub j₀),integral_sub' jᵥ j₀] at hh
  unfold PressureValue.pressure change avgLoose
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith [R.level] : 0 ≤ V i)) hm
  linarith only [hh]

end OracleCount.Penalised.Extreme.Fast.SlopeSumLocal
