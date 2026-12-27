module
public import Penalised.FastSlopeSumLocal
import Mathlib.Tactic

/-! Charge just the bins contained in one tile. The error for negative tilt is evaluated on the original fit. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumMask
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumCut SlopeSumForce SlopeSumMany ShapeResidual ShapeSplit SlopeSumMarked SlopeSumBounds SlopeSumEnvelope SlopeSumInsert SlopeSumExpectation SlopeSumInsertion SlopeSumFrame SlopeSumGrid SlopeSumTiling SlopeSumGlue SlopeSumBoundary SlopeSumFit PressureValue OuterCode SlopeSumClip SlopeSumFree SlopeSumOptimum SlopeSumLocal
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T : ℝ}
  {F H : (ℝ × ℝ) → ℝ} {G : Finset ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
variable {Q : Measure ℝ}
variable {k : ℕ} {ε : ℝ}
variable {γ v : ℝ} {ν : Measure (Fin n → ℝ)} {P : ℝ → Bins}

variable {e : ℝ × ℝ}

def covered (G : Finset ℝ) (t : ℝ) (e : ℝ × ℝ) : Prop :=
  ∃ x ∈ G, x ≤ e.1 ∧ e.2 ≤ x+t

def mask (G : Finset ℝ) (γ : ℝ) (f : ℝ → ℝ) (h L v : ℝ) (Y : Fin n → ℝ) (e : ℝ × ℝ) :=
  if covered G (tileWidth h L) e then mark γ f h L v Y e else 0

def omitted (G : Finset ℝ) (γ : ℝ) (f : ℝ → ℝ) (h L : ℝ) (Y : Fin n → ℝ) (e : ℝ × ℝ) :=
  let q := PressureValue.charge γ f h L Y {e}
  if covered G (tileWidth h L) e then max (q-h*L) 0 else q

def missed (G : Finset ℝ) (γ : ℝ) (f : ℝ → ℝ) (h L : ℝ) (Y : Fin n → ℝ) (B : Bins) :=
  ∑ e ∈ B, omitted G γ f h L Y e

theorem outside (hE : Frame w G (tileWidth h L) B) (he : e ∈ B) :
    ¬ covered G (tileWidth h L) e := by
  rintro ⟨x,hx,hl,hr⟩
  have := (hE.proper _ he).2.1
  rcases hE.outside e he x hx with h|h <;> linarith

theorem inside_tile (hx : x ∈ G) (hD : Feasible w x (x+tileWidth h L) D) (he : e ∈ D) :
    covered G (tileWidth h L) e :=
  ⟨x,hx,(hD.1.proper _ he).1,(hD.1.proper _ he).2.2⟩

theorem clipped (R : Safe n k f α γ w h L) (hv : |v| ≤ 1) (he : Bias.Inside e)
    (G : Finset ℝ) (Y : Fin n → ℝ) :
    -v * PressureValue.charge γ f h L Y {e} ≤
      h * mask G γ f h L v Y e + max (-v) 0 * omitted G γ f h L Y e := by
  have hq := cell_nonneg R he Y
  have hh := R.small.1
  have hL : 0 ≤ L := by linarith [R.level]
  simp only [mask,omitted]
  split
  · rcases le_total 0 v with hvp|hvn
    · rw [max_eq_right (neg_nonpos.mpr hvp),zero_mul,add_zero]
      exact (SlopeSumClip.nonpos R hvp he Y).1
    have ha := neg_nonneg.mpr hvn
    rw [max_eq_left ha]
    have hx := mul_nonneg ha hq
    rw [mark,max_eq_right ((neg_nonpos.mpr hL).trans (le_min hL (div_nonneg hx hh.le)))]
    rw [mul_min_of_nonneg _ _ hh.le,mul_div_cancel₀ _ hh.ne',← sub_le_iff_le_add,le_min_iff]
    have hm := mul_le_mul_of_nonneg_left
      (le_max_left (PressureValue.charge γ f h L Y {e}-h*L) 0) ha
    have hb := mul_le_of_le_one_left (mul_nonneg hh.le hL)
      (by linarith only [(abs_le.mp hv).1] : -v ≤ 1)
    exact ⟨by linarith only [hm,hb],sub_le_self _ (mul_nonneg ha (le_max_right ..))⟩
  rw [mul_zero,zero_add]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) hq

theorem original (R : Safe n k f α γ w h L) (hv : |v| ≤ 1)
    (hB : Valid w B) (G : Finset ℝ) (Y : Fin n → ℝ) (p : ℝ) :
    scoreAt α γ f h L p v Y B ≤
      h*(∑ e ∈ B, marked α p Y (mask G γ f h L v Y) e) +
        max (-v) 0 * missed G γ f h L Y B := by
  rw [SlopeSumGlue.score_sum,missed,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  rw [scoreAt,marked,mul_add]
  linarith only [clipped R hv (hB.1.proper e he) G Y]


theorem exterior (hE : Frame w G (tileWidth h L) B) (Y : Fin n → ℝ) (α γ p v : ℝ)
    (f : ℝ → ℝ) :
    h*(∑ e ∈ B, marked α p Y (mask G γ f h L v Y) e) = scoreAt α γ f h L p 0 Y B := by
  rw [scoreAt,zero_mul,sub_zero,criterion_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  rw [marked,mask,ite_eq_right (outside hE he),add_zero]

theorem interior (hx : x ∈ G) (hD : Feasible w x (x+tileWidth h L) D) (Y : Fin n → ℝ)
    (α γ p v : ℝ) (f : ℝ → ℝ) :
    h*(∑ e ∈ D, marked α p Y (mask G γ f h L v Y) e) = capped γ f h L p v α Y D := by
  rw [SlopeSumClip.expression]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  rw [marked,mask,ite_eq_left (inside_tile hx hD he)]
  rfl

theorem support (R : Safe n k f α γ w h L) (hP : Conditions f D S l U)
    (ht : Tiling G S (tileWidth h L)) (hx : 6*w ≤ tileWidth h L)
    (hp : p ∈ Icc (L/2) (2*L)) (hv : |v| ≤ 1)
    (Rv : SlopeSumOptimum.Ready n k G f α γ w h L p v)
    (R₀ : SlopeSumOptimum.Ready n k G f α γ w h L p 0)
    (hb : PressureValue.Bounded n α γ f w h L p 0) (hi : Allows n Y α w h L ε)
    (hfit : NearMax w 1 (criterion α p Y) B) :
    -v * PressureValue.charge γ f h L Y B ≤
      (loose G f α γ w h L p v Y - loose G f α γ w h L p 0 Y) +
        (ε+h) + max (-v) 0 * missed G γ f h L Y B := by
  have hL : 0 ≤ L := by linarith [R.level]
  have hm (e) : |mask G γ f h L v Y e| ≤ L := by
    unfold mask
    split
    · exact SlopeSumClip.bounded hL γ f h v Y e
    rwa [abs_zero]
  obtain ⟨E,Q,hE,hq,hde⟩ := decompose_marked hP ht R.width hx hi hp hm hfit.valid
  rw [exterior hE] at hde
  have hlo := SlopeSumLocal.lower R₀ hE ht.sep hL hb Y
  have h₁ := SlopeSumMask.original R hv hfit.valid G Y p
  have h₂ := Finset.sum_le_sum fun x hy =>
    (interior hy (hq x hy) Y α γ p v f).trans_le (SlopeSumFree.above (Rv x hy) Y (hq x hy))
  have h₃ : PressureValue.value α γ f w h L p 0 Y ≤ h*criterion α p Y B + h := by
    refine PressureValue.below Y hfit.valid fun C hC => ?_
    rw [scoreAt,zero_mul,sub_zero]
    linarith only [mul_le_mul_of_nonneg_left (hfit.bound C hC) R.small.1.le]
  unfold scoreAt at h₁
  unfold loose at *
  linarith only [h₁,h₂,h₃,hlo,hde]

end OracleCount.Penalised.Extreme.Fast.SlopeSumMask
