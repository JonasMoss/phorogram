module

public import RegularSecond.Aggregate.PhaseKernel

/-! # Uniform stochastic remainder for the eight-phase search -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate
open Anchored LineSpline

namespace Phases

variable {f v : ℝ → ℝ} {c C : ℝ} {k : ℕ → ℝ → ℝ → ℝ}

/-- Each count may have a different deterministic origin. -/
theorem off_diagonal (D : LineSpline.Dens univ f v C) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker univ (gap4 c n) (k n)) (a : ℕ → ℝ) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ m ∈ menu n,
      |Shift.rhoOut (a m) f (1/m) (k n) X| ≤ Y ⟨n,X⟩ := by
  have P : Pair univ univ := Or.inl ⟨rfl,rfl⟩
  obtain ⟨L,hL⟩ := rho_menu_scaled_at a (fun _ => Or.inr rfl) D P hc K
  exact max_tail D (fun d m => |Shift.rhoOut (a m) f (1/m) (k d.n) d.X|)
    (L := L) (hL.mono fun n hn m hm z hz => (hn m hm z hz).1)

theorem sum_remainders {ι : Type} (s : Finset ι) (Y : ι → Draw → ℝ)
    (hy : ∀ i ∈ s, Remainder f (Y i)) :
    Remainder f (fun d => ∑ i ∈ s, Y i d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Remainder.zero (f := f))
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hy i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hy j (Finset.mem_insert_of_mem hj))

/-- A single integrable envelope simultaneously covers all eight phases
and all counts. The diagonal has the same bound as at phase zero. -/
theorem noise_bound (D : LineSpline.Dens univ f v C) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker univ (gap4 c n) (k n)) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ m ∈ menu n, ∀ p,
      |Shift.rho (edge m p) f (1/m) (fun x => linePilot (k n) X x - f x) X| ≤
        Y ⟨n,X⟩ + fac c n m := by
  choose Y hy h using fun p : Fin 8 => off_diagonal D hc K (fun m => edge m p)
  refine ⟨_, sum_remainders Finset.univ Y (fun i _ => hy i), ?_⟩
  filter_upwards [eventually_all.mpr h, menu_pos, eventually_gt_atTop 0] with n hu hp hn
  filter_upwards [eventually_all.mpr hu] with X hx m hm p
  have h1 := (hx p m hm).trans (Finset.single_le_sum (f := fun i => Y i ⟨n,X⟩)
    (fun i _ => (hy i).1 _) (Finset.mem_univ p))
  have h2 := diagonal_le hc hn (hp _ hm) (K n hn) (edge m p) X
  rw [Shift.rhoOut] at h1
  apply le_trans _ (add_le_add h1 h2)
  have aux (a b : ℝ) : |a| ≤ |a-b| + |b| := by
    simpa only [sub_add_cancel] using abs_add_le (a-b) b
  exact aux _ _

/-- Population part of the residual, evaluated with the fitted pilot. -/
def drift (f : ℝ → ℝ) {n : ℕ} (k : ℝ → ℝ → ℝ) (X : Fin n → ℝ) (m : ℕ) (p : Fin 8) :=
  2 * ∫ x, f x * Shift.dev (edge m p) (fun z => linePilot k X z - f z) (1/m) x

private theorem rate (D : LineSpline.Dens univ f v C) {L : ℝ} (hl : 0 ≤ L) :
    Remainder f (fun d => L * (d.n:ℝ)^(-(5/6):ℝ)) := by
  refine ⟨fun _ => by positivity, L, hl, .of_forall fun n => ?_⟩
  have := D.weak.isProbability_sample n
  dsimp only
  exact ⟨integrable_const _, by rw [integral_const, probReal_univ, one_smul]⟩

/-- The stochastic term costs an arbitrarily small multiple of the
deterministic risk gap plus O(n^(-5/6)) in mean. -/
theorem pilot_noise (D : LineSpline.Dens univ f v C) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker univ (gap4 c n) (k n)) {η : ℝ} (he : 0 < η) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ m ∈ menu n, ∀ p,
      |residual (fun x => linePilot (k n) X x - f x) (1/m) (edge m p) X - drift f (k n) X m p| ≤
        η * gap (LineSpline.pr v) n m + Y ⟨n,X⟩ := by
  obtain ⟨Y,hy,hu⟩ := noise_bound D hc K
  obtain ⟨L,hl,ht⟩ := diagonal_gap D hc he
  refine ⟨_, (hy.scale (by norm_num : (0:ℝ) ≤ 2)).add (rate D hl), ?_⟩
  filter_upwards [hu,ht] with n h h1
  filter_upwards [h] with X hx m hm p
  have eq : residual (fun x => linePilot (k n) X x - f x) (1/m) (edge m p) X -
      drift f (k n) X m p =
      2 * Shift.rho (edge m p) f (1/m) (fun x => linePilot (k n) X x - f x) X := by
    rw [drift, residual, Shift.rho, mul_sub]
    rfl
  rw [eq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp : 0 ≤ fac c n m := by unfold fac; positivity
  linarith only [hx m hm p, h1 m hm, hp]

/-- Simultaneous control of all ten fitted pilots, including any
data-dependent component witnessing the ordering of the scores. -/
theorem frozen_noise (D : LineSpline.Dens univ f v C) {η : ℝ} (he : 0 < η) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      ∀ a ∈ lineMultipliers, ∀ m ∈ menu n, ∀ p,
        |errorAt f a X m p - drift f (lineKernels domain a n) X m p| ≤
          η * gap (LineSpline.pr v) n m + Y ⟨n,X⟩ := by
  classical
  have single (a : ℝ) (ha : a ∈ lineMultipliers) :
      ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ m ∈ menu n, ∀ p,
        |errorAt f a X m p - drift f (lineKernels domain a n) X m p| ≤
          η * gap (LineSpline.pr v) n m + Y ⟨n,X⟩ := by
    obtain ⟨c,hc,h⟩ := lineKernels_valid domain a ha
    apply pilot_noise (k := lineKernels domain a) D hc _ he
    intro n hn
    have K := ker_cut (Or.inl ⟨rfl,rfl⟩ : Pair univ univ)
      (by unfold gap4; positivity) (h n hn)
    rwa [show cut univ (lineKernels domain a n) = lineKernels domain a n by
      ext x y; simp [cut]] at K
  choose! Y hy h using single
  refine ⟨_, sum_remainders lineMultipliers Y hy, ?_⟩
  filter_upwards [(eventually_all_finset lineMultipliers).mpr h] with n hn
  filter_upwards [(eventually_all_finset lineMultipliers).mpr hn] with X hx a ha m hm p
  exact (hx a ha m hm p).trans (add_le_add le_rfl (Finset.single_le_sum
    (f := fun i => Y i ⟨n,X⟩) (fun i hi => (hy i hi).1 _) ha))

end Phases
end OracleCount.RegularSecond.Aggregate
