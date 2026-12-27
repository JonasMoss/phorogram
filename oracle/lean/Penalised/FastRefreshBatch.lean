module
public import Penalised.FastRefreshBound
import Mathlib.Tactic

/-! Sum the refresh inequalities across score groups. The number of independent pilot and replacement coordinates is arbitrary. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RefreshBatch
open Real MeasureTheory Set Filter Topology MarkedBase ProbabilityTheory RefreshNormal RefreshBlind RefreshMask RefreshSwap LongResponse RefreshBound
open scoped Classical

structure Batch (ι : Type) where
  mask : Mask ι
  shuffle : Shuffle ι
  cap : ℝ
  bad : Set (ι → ℝ)
  miss : Set (ι → ℝ)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {C : (ι → ℝ) → ℝ} {B : ℝ} {live : Finset ι}

def cost (G : Batch ι) (B : ℝ) :=
  2 * √((joint ι).real G.bad * (2*B)^2 + (joint ι).real G.miss * G.cap^2) *
    √(RefreshMask.budget G.mask)

def ValidFor (G : Batch ι) (C : (ι → ℝ) → ℝ) (live : Finset ι) :=
  Deletes G.shuffle G.mask live ∧ Control G.mask G.shuffle C G.cap G.bad G.miss

/-- Each active coordinate contributes once, regardless of the pilot. -/
def Splits (G : κ → Batch ι) (live : Finset ι) :=
  ∀ x i, ∑ j, ((G j).mask.keep i).indicator (1 : (ι → ℝ) → ℝ) x =
    if i ∈ live then 1 else 0

variable {G : κ → Batch ι}

omit [Fintype ι] in
theorem Splits.coordinate (hs : Splits G live) (x : ι → ℝ) (i : ι) :
    ∑ j, part (G j).mask i x = if i ∈ live then term i x else 0 := by
  have he (j : κ) : part (G j).mask i x =
      ((G j).mask.keep i).indicator (1 : (ι → ℝ) → ℝ) x * term i x := by
    by_cases h : x ∈ (G j).mask.keep i <;> simp [part,h]
  simp_rw [he]
  rw [← Finset.sum_mul,hs x i]
  split <;> simp

theorem Splits.all (hs : Splits G live) (x : ι → ℝ) :
    ∑ j, RefreshMask.total (G j).mask x = ∑ i ∈ live, term i x := by
  unfold RefreshMask.total
  rw [Finset.sum_comm]
  simp_rw [hs.coordinate x]
  rw [← Finset.sum_filter]
  simp

theorem aggregate (hc : Readout C live B) (hs : Splits G live)
    (hg : ∀ j, ValidFor (G j) C live) :
    |∫ x, C x * (∑ i ∈ live, term i x) ∂joint ι| ≤ ∑ j, cost (G j) B := by
  have hi (j : κ) : Integrable (fun x => C x * RefreshMask.total (G j).mask x) (joint ι) :=
    hc.lp.integrable_mul (lp_total _)
  simp_rw [← hs.all,Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => hi j]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ =>
    (hg j).2.bound hc (hg j).1)

open PressureGaussian PressureScore

/-- The experiment can use an orthogonal change of coordinates along
with extra independent coordinates for auxiliary randomisation. -/
structure Frame (ι : Type) [Fintype ι] (m : ℕ) where
  live : Finset ι
  input : (ι → ℝ) → Vec m
  meas : Measurable input
  law : HasLaw input (PressureGaussian.law m) (joint ι)
  score_eq : ∀ x, PressureScore.score (input x) = ∑ i ∈ live, term i x
  source : ∀ x y, (∀ i ∈ live, x i = y i) → input x = input y

variable {m : ℕ} {g : Vec m → ℝ} {t : ℝ} (A : Frame ι m)

def observed (g : Vec m → ℝ) (t : ℝ) (x : ι → ℝ) := g (t • A.input x)

theorem readout (hg : Statistic g) (hb : ∀ z, |g z| ≤ B) (t : ℝ) :
    Readout (observed A g t) A.live B := by
  refine ⟨hg.meas.comp (show Measurable fun x => t • A.input x from
    A.meas.const_smul t),fun _ => hb _,?_⟩
  intro x y h
  unfold observed
  rw [A.source x y h]

theorem correlation (hg : Statistic g) (hb : ∀ z, |g z| ≤ B)
    (hs : Splits G A.live) (hv : ∀ j, ValidFor (G j) (observed A g t) A.live) :
    |corr g t| ≤ ∑ j, cost (G j) B := by
  have he := A.law.integral_comp (integrable_corr hg t).aestronglyMeasurable
  simp only [Function.comp_apply,A.score_eq] at he
  unfold corr
  rw [← he]
  exact aggregate (readout A hg hb t) hs hv

end OracleCount.Penalised.Extreme.Fast.RefreshBatch
