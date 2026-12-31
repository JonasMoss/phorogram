module

public import RegularSecond.Origins.Rule
public import RegularSecond.Aggregate.PhaseGain

/-! # The residual of the score is nearly the same for all grids

For finitely many origins, `frozen_noise` bounds the random part and `frozen_drift` the population part.
The proofs are those for eight origins -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Origins
open Anchored LineSpline
open Phases (domain anchor diagonal_le sum_remainders off_diagonal)

variable {q : ℕ} (o : ℕ → Fin (q+1) → ℝ) {f v f' : ℝ → ℝ} {c C η : ℝ} {k : ℕ → ℝ → ℝ → ℝ}

/-- One integrable envelope covers all origins and all counts. -/
theorem noise_bound (D : LineSpline.Dens univ f v C) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker univ (gap4 c n) (k n)) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ m ∈ menu n, ∀ p,
      |Shift.rho (o m p) f (1/m) (fun x => linePilot (k n) X x - f x) X| ≤
        Y ⟨n,X⟩ + fac c n m := by
  choose Y hy h using fun p : Fin (q+1) => off_diagonal D hc K (fun m => o m p)
  refine ⟨_, sum_remainders Finset.univ Y (fun i _ => hy i), ?_⟩
  filter_upwards [eventually_all.mpr h, menu_pos, eventually_gt_atTop 0] with n hu hp hn
  filter_upwards [eventually_all.mpr hu] with X hx m hm p
  have h1 := (hx p m hm).trans (Finset.single_le_sum (f := fun i => Y i ⟨n,X⟩)
    (fun i _ => (hy i).1 _) (Finset.mem_univ p))
  have h2 := diagonal_le hc hn (hp _ hm) (K n hn) (o m p) X
  rw [Shift.rhoOut] at h1
  apply le_trans _ (add_le_add h1 h2)
  have aux (a b : ℝ) : |a| ≤ |a-b| + |b| := by
    simpa only [sub_add_cancel] using abs_add_le (a-b) b
  exact aux _ _

/-- Population part of the residual, evaluated with the fitted pilot. -/
def drift (o : ℕ → Fin (q+1) → ℝ) (f : ℝ → ℝ) {n : ℕ} (k : ℝ → ℝ → ℝ) (X : Fin n → ℝ) (m : ℕ) (p : Fin (q+1)) :=
  2 * ∫ x, f x * Shift.dev (o m p) (fun z => linePilot k X z - f z) (1/m) x

private theorem rate (D : LineSpline.Dens univ f v C) {L : ℝ} (hl : 0 ≤ L) :
    Remainder f (fun d => L * (d.n:ℝ)^(-(5/6):ℝ)) := by
  refine ⟨fun _ => by positivity, L, hl, .of_forall fun n => ?_⟩
  have := D.weak.isProbability_sample n
  dsimp only
  exact ⟨integrable_const _, by rw [integral_const, probReal_univ, one_smul]⟩

/-- The stochastic term costs an arbitrarily small multiple of the
deterministic risk gap plus O(n^(-5/6)) in mean. -/
theorem pilot_noise (D : LineSpline.Dens univ f v C) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker univ (gap4 c n) (k n)) (he : 0 < η) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ m ∈ menu n, ∀ p,
      |Phases.residual (fun x => linePilot (k n) X x - f x) (1/m) (o m p) X - drift o f (k n) X m p| ≤
        η * gap (LineSpline.pr v) n m + Y ⟨n,X⟩ := by
  obtain ⟨Y,hy,hu⟩ := noise_bound o D hc K
  obtain ⟨L,hl,ht⟩ := diagonal_gap D hc he
  refine ⟨_, (hy.scale (by norm_num : (0:ℝ) ≤ 2)).add (rate D hl), ?_⟩
  filter_upwards [hu,ht] with n h h1
  filter_upwards [h] with X hx m hm p
  have eq : Phases.residual (fun x => linePilot (k n) X x - f x) (1/m) (o m p) X -
      drift o f (k n) X m p =
      2 * Shift.rho (o m p) f (1/m) (fun x => linePilot (k n) X x - f x) X := by
    rw [drift, Phases.residual, Shift.rho, mul_sub]
    rfl
  rw [eq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp : 0 ≤ fac c n m := by unfold fac; positivity
  linarith only [hx m hm p, h1 m hm, hp]

/-- Simultaneous control of all ten fitted pilots, including any
data-dependent component witnessing the ordering of the scores. -/
theorem frozen_noise (D : LineSpline.Dens univ f v C) (he : 0 < η) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      ∀ a ∈ lineMultipliers, ∀ m ∈ menu n, ∀ p,
        |errorAt o f a X m p - drift o f (lineKernels domain a n) X m p| ≤
          η * gap (LineSpline.pr v) n m + Y ⟨n,X⟩ := by
  classical
  have single (a : ℝ) (ha : a ∈ lineMultipliers) :
      ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ m ∈ menu n, ∀ p,
        |errorAt o f a X m p - drift o f (lineKernels domain a n) X m p| ≤
          η * gap (LineSpline.pr v) n m + Y ⟨n,X⟩ := by
    obtain ⟨c,hc,h⟩ := lineKernels_valid domain a ha
    apply pilot_noise o (k := lineKernels domain a) D hc _ he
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

/-- The centered population term, uniformly over the candidate grids. -/
def DriftBound (o : ℕ → Fin (q+1) → ℝ) (f v : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop,
    ∀ᵐ X ∂sampleLaw f n, ∀ a ∈ lineMultipliers, ∃ t : ℝ, ∀ m ∈ menu n, ∀ p,
      |drift o f (lineKernels domain a n) X m p - t| ≤
        η * gap (LineSpline.pr v) n m + Y ⟨n,X⟩

theorem single_drift (D : LineSpline.Dens univ f v C) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker univ (gap4 c n) (k n)) (he : 0 < η) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, ∃ t : ℝ,
      ∀ m ∈ menu n, ∀ p, |drift o f (k n) X m p - t| ≤
        η * gap (LineSpline.pr v) n m + Y ⟨n,X⟩ := by
  have P : Pair univ univ := Or.inl ⟨rfl,rfl⟩
  obtain ⟨Y,hy,hY⟩ := Anchored.slope_remainder D P hc K
  obtain ⟨A,ha,hW⟩ := Phases.Moving.wave_gap D hc he
  let L := 2 + 1/(2*η)
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨_, hy.scale (show 0 ≤ L+A by positivity), ?_⟩
  filter_upwards [hY,hW,Anchored.drift_gap D hc he,nums D hc] with n h1 hw hd O X
  obtain ⟨d,E,R,hr,hu,hd'⟩ := h1 X
  have hs := (mul_le_mul_of_nonneg_right (show 1 ≤ R^2 by nlinarith)
    (by positivity : 0 ≤ (n:ℝ)^(-(5/6):ℝ))).trans hu
  rw [one_mul] at hs
  refine ⟨sig v d (gap4 c n)/(6 * bestCount (LineSpline.pr v) n ^ 2), ?_⟩
  intro m hm p
  have h3 := hd m hm R _ hr hd'
  dsimp only at h3
  apply (Phases.Moving.exc_le (o m p) D E O.pos O.le (O.menu m hm).1 O.Mpos).trans
  unfold L at *
  linarith only [h3,hw m hm (o m p),mul_le_mul_of_nonneg_left hs ha,
    mul_le_mul_of_nonneg_left hu hl]

theorem frozen_drift (D : LineSpline.Dens univ f v C) : DriftBound o f v := by
  classical
  intro η he
  have single (a : ℝ) (ha : a ∈ lineMultipliers) :
      ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, ∃ t : ℝ,
        ∀ m ∈ menu n, ∀ p, |drift o f (lineKernels domain a n) X m p - t| ≤
          η * gap (LineSpline.pr v) n m + Y ⟨n,X⟩ := by
    obtain ⟨c,hc,h⟩ := lineKernels_valid domain a ha
    apply single_drift o (k := lineKernels domain a) D hc _ he
    intro n hn
    have K := ker_cut (Or.inl ⟨rfl,rfl⟩ : Pair univ univ)
      (by unfold gap4; positivity) (h n hn)
    rwa [show cut univ (lineKernels domain a n) = lineKernels domain a n by
      ext x y; simp [cut]] at K
  choose! Y hy h using single
  refine ⟨_,sum_remainders lineMultipliers Y hy,?_⟩
  filter_upwards [(eventually_all_finset lineMultipliers).mpr h] with n hn
  refine ae_of_all _ fun X a ha => ?_
  obtain ⟨t,ht⟩ := hn a ha X
  refine ⟨t,fun m hm p => ?_⟩
  exact (ht m hm p).trans (add_le_add le_rfl (Finset.single_le_sum
    (f := fun i => Y i ⟨n,X⟩) (fun i hi => (hy i hi).1 _) ha))

end OracleCount.RegularSecond.Aggregate.Origins
