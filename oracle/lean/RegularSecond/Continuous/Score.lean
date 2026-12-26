module
public import RegularSecond.Continuous.Drift
public import RegularSecond.Continuous.Orders
public import RegularSecond.Aggregate.PhaseCompare
public import RegularSecond.LineSpline.Main

/-! # The two spline scores on the actual width and phase mesh -/

open MeasureTheory Real Set Filter
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open LineSpline
open Aggregate.Phases (score_identity residual)

variable {U Ω : Set ℝ} {f v d : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    {C c h a δ : ℝ} {n : ℕ} {X : Fin n → ℝ}

/-- The plain and leave-one-out rules share the same mesh and spline kernel. -/
inductive Rule
  | plain
  | leaveOut

/-- Plain squared distance, or the leave-one-out score with the original
n² denominator. The origin is in the units of the data. -/
def score (rule : Rule) (k : ℝ → ℝ → ℝ) (G : ℝ × ℝ) (X : Fin n → ℝ) : ℝ :=
  match rule with
  | .plain => ∫ x, (hist G.1 G.2 X x - linePilot k X x) ^ 2
  | .leaveOut => (∫ x, hist G.1 G.2 X x ^ 2) - 2 / (n:ℝ)^2 *
      ∑ i, ∑ j ∈ Finset.univ.erase i, avg (fun u => k u (X j)) G.1 G.2 (X i)

theorem score_cut (P : Pair Ω U) (H : SplineKernel Ω δ k) (hX : ∀ i, X i ∈ U)
    (rule : Rule) (G : ℝ × ℝ) : score rule k G X = score rule (cut U k) G X := by
  cases rule
  · refine integral_congr_ae ?_
    have h : ∀ᵐ x, ∀ i : Fin n, cut U k x (X i) = k x (X i) :=
      ae_all_iff.mpr fun i => cut_ae P H (hX i)
    filter_upwards [h] with x hx
    simp only [linePilot,hx]
  · have h (j : Fin n) (x : ℝ) : avg (fun u => k u (X j)) G.1 G.2 x =
        avg (fun u => cut U k u (X j)) G.1 G.2 x := by
      rw [avg,avg,mass,mass]
      congr 1
      exact integral_congr_ae (ae_restrict_of_ae (cut_ae P H (hX j)).symm)
    simp only [score,h]

theorem pilot_avg_at (a : ℝ) (hk : ∀ y, MemLp (fun x => k x y) 2 volume) (h x : ℝ) (X : Fin n → ℝ) :
    avg (linePilot k X) h a x = (∑ j, avg (fun z => k z (X j)) h a x) / n := by
  simp only [avg, mass, linePilot]
  rw [integral_div, integral_finsetSum _ fun i _ => Shift.memLp_cell a (hk (X i)) _ _, ← Finset.sum_div]
  ring

/-- **The criterion without the diagonal.** -/
theorem out_eq (hh : 0 < h) (hf : MemLp f 2 volume) (hk : ∀ y, MemLp (fun x => k x y) 2 volume)
    (hg : MemLp (linePilot k X) 2 volume) :
    (∫ x, hist h a X x ^ 2) - 2 / (n:ℝ) ^ 2 * ∑ i, ∑ j ∈ Finset.univ.erase i,
      avg (fun u => k u (X j)) h a (X i) = loss f h a X + baseOut f (linePilot k X) k X +
        2 * crossAt a f h (fun x => linePilot k X x - f x) + 2 * Shift.rhoOut a f h k X := by
  set g := linePilot k X with hgd
  set e : ℝ → ℝ := fun x => g x - f x with hed
  have he : MemLp e 2 volume := hg.sub hf
  have hH := memLp_hist (a := a) hh X
  have h1 := score_identity hh a hf hg X
  have i1 : Integrable fun x => hist h a X x ^ 2 := hH.integrable_sq
  have i2 : Integrable fun x => hist h a X x * g x := hH.integrable_mul hg
  have i3 : Integrable fun x => g x ^ 2 := hg.integrable_sq
  have i4 : Integrable fun x => hist h a X x ^ 2 - 2 * (hist h a X x * g x) := i1.sub (i2.const_mul 2)
  have h2 : ∫ x, (hist h a X x - g x) ^ 2 =
      (∫ x, hist h a X x ^ 2) - 2 * (∫ x, hist h a X x * g x) + ∫ x, g x ^ 2 := by
    rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul 2), ← integral_add i4 i3]
    congr 1; ext x; ring
  have h3 : ∑ i, ∑ j ∈ Finset.univ.erase i, avg (fun u => k u (X j)) h a (X i) =
      (∑ i, ∑ j, avg (fun u => k u (X j)) h a (X i)) - ∑ i, avg (fun u => k u (X i)) h a (X i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_erase_eq_sub (Finset.mem_univ i)
  have h4 : ∫ x, hist h a X x * g x = (∑ i, ∑ j, avg (fun u => k u (X j)) h a (X i)) / (n:ℝ) ^ 2 := by
    rw [hist_pair_at a hh X hg]
    simp only [hgd, pilot_avg_at a hk]
    rw [← Finset.sum_div, div_div, ← pow_two]
  have h5 : ∑ i, Shift.dq a k h (X i) (X i) =
      (∑ i, k (X i) (X i)) - ∑ i, avg (fun u => k u (X i)) h a (X i) := by
    rw [← Finset.sum_sub_distrib]; rfl
  have h6 : base f g X = (∫ x, g x ^ 2) - (∫ x, f x ^ 2) - 2 * ((∑ i, (g (X i) - f (X i))) / n) := by
    rw [base, integral_sub i3 hf.integrable_sq]
  rw [h2, h4, h6] at h1
  rw [h3, Shift.rhoOut, h5, baseOut]
  unfold crossAt Shift.rho Shift.dev
  unfold Aggregate.Phases.residual at h1
  linear_combination h1

/-- The fluctuation kept by each score. -/
def randomPart (rule : Rule) (f : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (X : Fin n → ℝ) (h a : ℝ) :=
  match rule with
  | .plain => Shift.rho a f h (fun x => linePilot k X x - f x) X
  | .leaveOut => Shift.rhoOut a f h k X

def center (rule : Rule) (f : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (X : Fin n → ℝ) :=
  match rule with
  | .plain => base f (linePilot k X) X
  | .leaveOut => baseOut f (linePilot k X) k X

theorem split (rule : Rule) (hf : MemLp f 2 volume) (K : Ker U δ k) (hh : 0 < h)
    (d v : ℝ → ℝ) (c : ℝ) (X : Fin n → ℝ) :
    score rule k (h,a) X = loss f h a X +
      exc f v d c (fun x => linePilot k X x - f x) n h a (randomPart rule f k X h a) +
      (center rule f k X + sig v d (gap4 c n) / (6 * lineCount v n ^ 2)) := by
  have hg := (pilot_spl K X).sq
  cases rule
  · simp only [score,randomPart,center,exc,score_identity hh a hf hg,Shift.rho,crossAt,
      Shift.dev,Aggregate.Phases.residual]
    ring
  · simp only [score,randomPart,center,exc,out_eq hh hf K.sq hg]
    ring

theorem random_bound (rule : Rule) (H : controlled f k δ h a X) :
    |randomPart rule f k X h a| ≤
      5*(n:ℝ)^(-(17/20):ℝ) + 7*h/δ^2/n * Shift.spread a f h := by
  obtain ⟨ho,hd⟩ := H
  cases rule
  · have e : randomPart .plain f k X h a = Shift.rhoOut a f h k X +
        (∑ i, Shift.dq a k h (X i) (X i))/(n:ℝ)^2 := by
      rw [randomPart,Shift.rhoOut]; ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [randomPart]
    linarith [abs_nonneg ((∑ i, Shift.dq a k h (X i) (X i))/(n:ℝ)^2)]

/-- A joint representation for the two actual scores. The term z
depends on the observations, but is common to all candidate grids. -/
def Represents (B : Set (ℝ × ℝ)) (U : Set ℝ) (f v : ℝ → ℝ) (c : ℝ)
    (k : ℝ → ℝ → ℝ) (X : Fin n → ℝ) : Prop :=
  ∀ rule, ∃ (g d : ℝ → ℝ) (r : ℝ → ℝ → ℝ) (z : ℝ),
    Err U (gap4 c n) (U.indicator f) v g d ∧ nrm d ≤ (n:ℝ)^(-(1/8)+1/200:ℝ) ∧
    ∀ G ∈ mesh B n,
      |r G.1 G.2| ≤ 5*(n:ℝ)^(-(17/20):ℝ) +
        7*G.1/(gap4 c n)^2/n * Shift.spread G.2 (U.indicator f) G.1 ∧
      score rule k G X = loss f G.1 G.2 X +
        exc (U.indicator f) v d c (fun x => g x - U.indicator f x) n G.1 G.2 (r G.1 G.2) + z

theorem representation {B : Set (ℝ × ℝ)} (hB : Mesh.continuousFamily Ω B)
    (P : Pair Ω U) (D : LineSpline.Dens U (U.indicator f) v C) (he : U.indicator f =ᵐ[volume] f)
    (hc : 0 < c) {k : ℕ → ℝ → ℝ → ℝ} (K : ∀ n, 0 < n → SplineKernel Ω (gap4 c n) (k n)) :
    Likely f fun n X => Represents B U f v c (k n) X := by
  let q := fun n => cut U (k n)
  have hq (n : ℕ) (hn : 0 < n) : Ker U (gap4 c n) (q n) :=
    ker_cut P (by unfold gap4; positivity) (K n hn)
  have hi : Likely (U.indicator f) fun _ X => ∀ i, X i ∈ U := by
    have h (n : ℕ) : sampleLaw (U.indicator f) n {X | ¬ ∀ i, X i ∈ U} = 0 :=
      ae_iff.mp (D.ae_mem n)
    simp only [Likely,h]; exact tendsto_const_nhds
  have hel : sampleLaw (U.indicator f) = sampleLaw f := funext (law_congr he)
  unfold Likely
  rw [← hel]
  refine (((mesh_control D P hc hB hq).and (slim_likely D P hc hq)).and hi).mono ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨⟨h₁,d,hE,hd⟩,hx⟩ rule
  refine ⟨linePilot (q n) X,d,randomPart rule (U.indicator f) (q n) X,
    center rule (U.indicator f) (q n) X + sig v d (gap4 c n) / (6 * lineCount v n ^ 2),
    hE,hd,fun G hG => ⟨random_bound rule (h₁ G hG),?_⟩⟩
  have hh := (fits_of_mem hB.mem (sub B n hG)).1
  have hl : loss (U.indicator f) G.1 G.2 X = loss f G.1 G.2 X := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  rw [score_cut P (K n hn) hx,← hl]
  exact split rule D.h1.sq (hq n hn) hh d v c X

end OracleCount.RegularSecond.Continuous
