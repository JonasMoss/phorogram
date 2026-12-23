module

public import CountClt.Field
public import AlmostSure.Basic
public import SharpRisk.MassVar
public import Count.Oscillation
public import Count.Majorant
import Mathlib.Tactic

/-! # Tails of the guards

The compensated count, seen from a fixed point, stays in a cone with probability at least
1 - C exp(-κx), where x is the height of the cone at its tip. The law of the observations only needs
a bounded density: no grid of equal probabilities is used, but a grid of equal lengths, with the
maximal inequality for unequal rates. `guard_tail` is the version for the density f in the
compensator and another law for the observations, with a drift. It is the first step of Lemma 5 in
`oracle/notes/clt-lean.md`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open SharpRisk AlmostSure

/-- Compensated number of observations in [x,y), in units of n^{1/3}. -/
def noise (f : ℝ → ℝ) (n : ℕ) (w : Batch) (x y : ℝ) : ℝ :=
  ((cnt w x y : ℝ) - n * ∫ t in x..y, f t) / (n:ℝ)^(1/3:ℝ)

/-- Outside [c,d] the path stays in a cone. -/
def Guard (f : ℝ → ℝ) (n : ℕ) (B c d : ℝ) (w : Batch) : Prop :=
  (∀ s, 0 ≤ s → s ≤ c → |noise f n w s c| ≤ B + (n:ℝ)^(1/3:ℝ)*(c - s)) ∧
  ∀ s, d ≤ s → s ≤ 1 → |noise f n w d s| ≤ B + (n:ℝ)^(1/3:ℝ)*(s - d)

/-! ### Increasing sets -/

private theorem count_le {A B : Set ℝ} (h : A ⊆ B) (w : Batch) : countIn A w ≤ countIn B w := by
  unfold countIn
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h1 h2 <;> first | omega | exact absurd (h h1) h2

theorem countIn_step {A B : Set ℝ} (h : A ⊆ B) (w : Batch) :
    countIn B w = countIn A w + countIn (B \ A) w := by
  unfold countIn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : w.2 i ∈ A
  · simp [h1, h h1]
  · by_cases h2 : w.2 i ∈ B <;> simp [h1, h2]

/-- Sets that grow from the empty set, in steps of small mass. -/
structure Chain (ν : Measure ℝ) (δ : ℝ) (S : Set ℝ) (R : ℕ → Set ℝ) : Prop where
  zero : R 0 = ∅
  mono : Monotone R
  meas : ∀ j, MeasurableSet (R j)
  sub : ∀ j, R j ⊆ S
  step : ∀ j, ν.real (R (j+1) \ R j) ≤ δ

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {δ : ℝ} {S : Set ℝ} {R : ℕ → Set ℝ}

omit [IsProbabilityMeasure ν] in
theorem Chain.count (h : Chain ν δ S R) (w : Batch) (k : ℕ) :
    countIn (R k) w = ∑ i ∈ Finset.range k, countIn (R (i+1) \ R i) w := by
  induction k with
  | zero => simp [h.zero, countIn]
  | succ k ih => rw [Finset.sum_range_succ, ← ih, ← countIn_step (h.mono k.le_succ)]

theorem Chain.mass (h : Chain ν δ S R) (k : ℕ) :
    ν.real (R k) = ∑ i ∈ Finset.range k, ν.real (R (i+1) \ R i) := by
  induction k with
  | zero => simp [h.zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, measureReal_sdiff (h.mono k.le_succ) (h.meas k)]; ring

omit [IsProbabilityMeasure ν] in
theorem Chain.disj (h : Chain ν δ S R) :
    Pairwise fun i j => Disjoint (R (i+1) \ R i) (R (j+1) \ R j) := by
  have key {i j : ℕ} (hij : i < j) : Disjoint (R (i+1) \ R i) (R (j+1) \ R j) :=
    disjoint_left.mpr fun x h1 h2 => h2.2 (h.mono hij h1.1)
  intro i j hij
  rcases hij.lt_or_gt with h1 | h1
  · exact key h1
  · exact (key h1).symm

/-- The maximal inequality along m steps. -/
theorem Chain.max (h : Chain ν δ S R) {n m : ℕ} {ε v y : ℝ} (hε : 0 < ε) (hv : 0 < v)
    (hy : 0 < y) (hvar : m*(n*δ*ε^2) ≤ v) :
    ∃ E : Set Batch, MeasurableSet[countField S] E ∧
      (poissonSample ν n).real E ≤ 2*Real.exp (-y) ∧ ∀ w ∉ E, ∀ k ≤ m,
        |ε*((countIn (R k) w : ℝ) - n*ν.real (R k))| ≤ √(2*v*y) + 2*ε*y/3 := by
  let D (i : ℕ) : Set ℝ := R (i+1) \ R i
  have hD (i) : MeasurableSet (D i) := (h.meas _).diff (h.meas _)
  let r (i : ℕ) : ℝ≥0 := n * (ν (D i)).toNNReal
  have hr (i) : (r i : ℝ) = n*ν.real (D i) := by simp only [r]; push_cast; rfl
  have hcomp (k : ℕ) (w : Batch) : compensated r (constantJump ε) (fun i => countIn (D i)) k w =
      ε*((countIn (R k) w : ℝ) - n*ν.real (R k)) := by
    simp only [compensated, constantJump, hr]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← h.mass, ← Nat.cast_sum,
      ← h.count]
  have hvs (k : ℕ) (hk : k ≤ m) (w : Batch) :
      varianceSum r (constantJump ε) (fun i => countIn (D i)) k w ≤ v := by
    simp only [varianceSum, constantJump, hr]
    have h0 : 0 ≤ δ := measureReal_nonneg.trans (h.step 0)
    have h1 : ∑ i ∈ Finset.range k, n*ν.real (D i)*ε^2 ≤ ∑ _i ∈ Finset.range k, n*δ*ε^2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h.step i) (Nat.cast_nonneg n)) (sq_nonneg ε)
    refine h1.trans (le_trans ?_ hvar)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)
  have hP := poisson_max_bernstein (P := poissonSample ν n) (n := m) (r := r)
    (a := constantJump ε) (X := fun i => countIn (D i)) (b := ε)
    (fun i _ => measurable_countIn (hD i)) (fun i _ => countIn_law ν n (hD i))
    (countIn_independent ν n (fun i : Fin m => hD i)
      fun i j hij => h.disj fun h' => hij (Fin.ext h'))
    (fun i _ u => (abs_of_pos hε).le) hε.le hv hy
  refine ⟨⋃ k ∈ Finset.range (m+1),
    {w | boundary ε v y < |ε*((countIn (R k) w : ℝ) - n*ν.real (R k))|}, ?_, ?_, ?_⟩
  · let _ : MeasurableSpace Batch := countField S
    refine Finset.measurableSet_biUnion _ fun k _ => measurableSet_lt measurable_const ?_
    have h1 : Measurable fun w => (countIn (R k) w : ℝ) :=
      (measurable_of_countable (fun i : ℕ => (i:ℝ))).comp (countIn_field (h.meas k) (h.sub k))
    exact continuous_abs.measurable.comp ((h1.sub_const _).const_mul _)
  · refine (measureReal_mono fun w hw => ?_).trans hP
    simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq] at hw
    obtain ⟨k, hk, hw⟩ := hw
    exact ⟨k, by omega, by rw [hcomp]; exact hw.le, hvs k (by omega) w⟩
  · intro w hw k hk
    simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq, not_exists, not_lt] at hw
    exact hw k (by omega)

/-- The constants of the tail, for a density of at most Λ. -/
def tailRate (Λ : ℝ) : ℝ := 1/(64*(1+Λ))

def tailConst (Λ : ℝ) : ℝ :=
  Real.exp (tailRate Λ*(1+2*Λ)) + 2*(1-Real.exp (-tailRate Λ))⁻¹

theorem tailRate_pos {Λ : ℝ} (hΛ : 0 ≤ Λ) : 0 < tailRate Λ := by unfold tailRate; positivity

theorem tailConst_one {Λ : ℝ} (hΛ : 0 ≤ Λ) : 1 ≤ tailConst Λ := by
  have hκ := tailRate_pos hΛ
  have h1 : Real.exp (-tailRate Λ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h2 : 1 ≤ Real.exp (tailRate Λ*(1+2*Λ)) := Real.one_le_exp (by positivity)
  have h3 : 0 ≤ (1-Real.exp (-tailRate Λ))⁻¹ := inv_nonneg.mpr (by linarith)
  unfold tailConst; linarith

/-- **The cone for a chain of sets.** The steps have mass at most Λ n^{-2/3}. -/
theorem Chain.cone {Λ : ℝ} (hΛ : 0 ≤ Λ) {n : ℕ} (hn : 0 < n)
    (h : Chain ν (Λ/((n:ℝ)^(1/3:ℝ))^2) S R) (x : ℝ) :
    ∃ E : Set Batch, MeasurableSet[countField S] E ∧
      (poissonSample ν n).real E ≤ tailConst Λ*Real.exp (-(tailRate Λ*x)) ∧
      ∀ w ∉ E, ∀ (j : ℕ) (A : Set ℝ), MeasurableSet A → R j ⊆ A → A ⊆ R (j+1) →
        |((countIn A w : ℝ) - n*ν.real A)/(n:ℝ)^(1/3:ℝ)| ≤ x + j/(n:ℝ)^(1/3:ℝ)/2 := by
  set T := (n:ℝ)^(1/3:ℝ) with hTd
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hT : 1 ≤ T := Real.one_le_rpow hn1 (by norm_num)
  have h3 : (n:ℝ) = T^3 := (cube_scale n).2.1
  have hT0 : 0 < T := by linarith
  set κ := tailRate Λ with hκd
  have hκ : 0 < κ := tailRate_pos hΛ
  have hκ' : κ*(1+Λ) = 1/64 := by rw [hκd, tailRate]; field_simp
  have hκ1 : κ ≤ 1/64 := by nlinarith
  have hq : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq0 : 0 ≤ (1-Real.exp (-κ))⁻¹ := inv_nonneg.mpr (by linarith)
  rcases lt_or_ge x (1+2*Λ) with hx | hx
  · -- a small height: no claim
    refine ⟨univ, MeasurableSet.univ, ?_, fun w hw => (hw (mem_univ w)).elim⟩
    rw [probReal_univ, tailConst, add_mul, ← Real.exp_add]
    have h1 : 1 ≤ Real.exp (κ*(1+2*Λ) + -(κ*x)) := Real.one_le_exp (by nlinarith)
    have h2 := mul_nonneg (mul_nonneg zero_le_two hq0) (Real.exp_pos (-(κ*x))).le
    linarith
  have hx0 : 0 < x := by linarith
  let N : ℕ := ⌈T⌉₊
  have hN : T ≤ N := Nat.le_ceil T
  have hN2 : (N:ℝ) ≤ 2*T := by
    have := Nat.ceil_lt_add_one hT0.le
    linarith
  have hNpos : 0 < N := by
    have : (0:ℝ) < N := by linarith
    exact_mod_cast this
  have hmax (K : ℕ) := h.max (n := n) (m := (K+1)*N) (ε := 1/T) (v := 2*(1+Λ)*(K+1))
    (y := κ*(x+K)) (by positivity) (by positivity) (by positivity) (by
      have e : ((n:ℝ)*(Λ/T^2)*(1/T)^2) = Λ/T := by rw [h3]; field_simp
      rw [e]; push_cast
      have a1 : (N:ℝ)*(Λ/T) ≤ 2*Λ := by
        refine (mul_le_mul_of_nonneg_right hN2 (by positivity)).trans (le_of_eq ?_)
        field_simp
      have a2 := mul_le_mul_of_nonneg_left a1 (show (0:ℝ) ≤ K+1 by positivity)
      nlinarith)
  choose E hEm hEp hE using hmax
  have hbd (K : ℕ) : √(2*(2*(1+Λ)*(K+1))*(κ*(x+K))) + 2*(1/T)*(κ*(x+K))/3 ≤ (x+K)/2 := by
    have hs : √(2*(2*(1+Λ)*(K+1))*(κ*(x+K))) ≤ (x+K)/4 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have e : 2*(2*(1+Λ)*(K+1))*(κ*(x+K)) = 4*(κ*(1+Λ))*((K+1)*(x+K)) := by ring
      rw [e, hκ']
      have : ((K:ℝ)+1)*(x+K) ≤ (x+K)*(x+K) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have ht : 1/T ≤ 1 := (div_le_one hT0).mpr hT
    have h1 : 2*(1/T)*(κ*(x+K))/3 ≤ (x+K)/4 := by
      have a1 : (1/T)*(κ*(x+K)) ≤ 1*(1/64*(x+K)) :=
        mul_le_mul ht (mul_le_mul_of_nonneg_right hκ1 (by positivity)) (by positivity) zero_le_one
      have : 0 ≤ x+K := by positivity
      linarith
    linarith
  refine ⟨⋃ K, E K, ?_, ?_, ?_⟩
  · let _ : MeasurableSpace Batch := countField S
    exact MeasurableSet.iUnion hEm
  · have hs := (hasSum_geometric_of_lt_one (Real.exp_pos (-κ)).le hq).mul_left
      (2*Real.exp (-(κ*x)))
    have h1 : (poissonSample ν n).real (⋃ K, E K) ≤
        2*Real.exp (-(κ*x))*(1-Real.exp (-κ))⁻¹ := by
      rw [measureReal_def]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable]
      refine (measure_iUnion_le _).trans (tsum_le_tsum fun K => ?_)
      refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
        ((hEp K).trans (le_of_eq ?_))
      rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
    refine h1.trans ?_
    rw [tailConst, add_mul]
    have := mul_pos (Real.exp_pos (κ*(1+2*Λ))) (Real.exp_pos (-(κ*x)))
    linarith
  · intro w hw j A hA h1 h2
    simp only [mem_iUnion, not_exists] at hw
    have hj1 : j+1 ≤ (j/N+1)*N := by
      have := Nat.lt_div_mul_add (a := j) hNpos
      rw [add_mul, one_mul]; omega
    have hK : ((j/N : ℕ):ℝ) ≤ j/T :=
      Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg j) hT0 hN)
    have b1 := (abs_le.mp ((hE (j/N) w (hw _) j (by omega)).trans (hbd _))).1
    have b2 := (abs_le.mp ((hE (j/N) w (hw _) (j+1) hj1).trans (hbd _))).2
    have c1 : (countIn (R j) w : ℝ) ≤ countIn A w := by exact_mod_cast count_le h1 w
    have c2 : (countIn A w : ℝ) ≤ countIn (R (j+1)) w := by exact_mod_cast count_le h2 w
    have d1 : ν.real (R j) ≤ ν.real A := measureReal_mono h1
    have d2 : ν.real A ≤ ν.real (R (j+1)) := measureReal_mono h2
    have d3 : ν.real (R (j+1)) ≤ ν.real (R j) + Λ/T^2 := by
      have := h.step j
      rw [measureReal_sdiff (h.mono j.le_succ) (h.meas j)] at this
      linarith
    have e4 : (1/T)*(n*(Λ/T^2)) = Λ := by rw [h3]; field_simp
    have f1 : n*ν.real A ≤ n*ν.real (R j) + n*(Λ/T^2) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (d2.trans d3) (Nat.cast_nonneg n)
    have f2 : n*ν.real (R (j+1)) ≤ n*ν.real A + n*(Λ/T^2) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (d3.trans (by linarith)) (Nat.cast_nonneg n)
    have hTi : 0 ≤ 1/T := by positivity
    rw [div_eq_inv_mul, ← one_div, abs_le]
    constructor
    · have := mul_le_mul_of_nonneg_left (show (countIn (R j) w : ℝ) - n*ν.real (R j) ≤
        countIn A w - n*ν.real A + n*(Λ/T^2) by linarith) hTi
      rw [mul_add, e4] at this
      linarith
    · have := mul_le_mul_of_nonneg_left (show (countIn A w : ℝ) - n*ν.real A ≤
        countIn (R (j+1)) w - n*ν.real (R (j+1)) + n*(Λ/T^2) by linarith) hTi
      rw [mul_add, e4] at this
      linarith

/-! ### The two sides of a point -/

section sides
variable {Λ a b : ℝ} (hΛ : 0 ≤ Λ) (hab : a ≤ b)
  (hν : ∀ x y, a ≤ x → x ≤ y → y ≤ b → ν.real (Ico x y) ≤ Λ*(y-x))
include hΛ hab hν

omit [IsProbabilityMeasure ν] in
/-- From the left end of [a,b) to the right. -/
theorem chain_right {h : ℝ} (hh : 0 ≤ h) :
    Chain ν (Λ*h) (Ico a b) fun j => Ico a (min b (a + j*h)) := by
  have hmo : Monotone fun j : ℕ => min b (a + j*h) := fun i j hij =>
    min_le_min_left _ (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh) a)
  have hge (j : ℕ) : a ≤ min b (a + j*h) := le_min hab (by have : 0 ≤ j*h := by positivity
                                                           linarith)
  refine ⟨by simp [hab], fun i j hij => Ico_subset_Ico_right (hmo hij), fun _ => measurableSet_Ico,
    fun j => Ico_subset_Ico_right (min_le_left _ _), fun j => ?_⟩
  have e : Ico a (min b (a + (j+1:ℕ)*h)) \ Ico a (min b (a + j*h)) =
      Ico (min b (a + j*h)) (min b (a + (j+1:ℕ)*h)) := by
    ext x; simp only [Set.mem_sdiff, mem_Ico, not_and, not_lt]
    exact ⟨fun h1 => ⟨h1.2 h1.1.1, h1.1.2⟩, fun h1 => ⟨⟨(hge j).trans h1.1, h1.2⟩, fun _ => h1.1⟩⟩
  rw [e]
  refine (hν _ _ (hge j) (hmo j.le_succ) (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left ?_ hΛ)
  have : min b (a + (j+1:ℕ)*h) ≤ min b (a + j*h) + h := by
    rw [← min_add_add_right]
    refine min_le_min (by linarith) (le_of_eq ?_)
    push_cast; ring
  linarith

omit [IsProbabilityMeasure ν] in
/-- From the right end of [a,b) to the left. -/
theorem chain_left {h : ℝ} (hh : 0 ≤ h) :
    Chain ν (Λ*h) (Ico a b) fun j => Ico (max a (b - j*h)) b := by
  have hmo : Antitone fun j : ℕ => max a (b - j*h) := fun i j hij =>
    max_le_max_left _ (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh) b)
  have hge (j : ℕ) : max a (b - j*h) ≤ b := max_le hab (by have : 0 ≤ j*h := by positivity
                                                           linarith)
  refine ⟨by simp [hab], fun i j hij => Ico_subset_Ico_left (hmo hij), fun _ => measurableSet_Ico,
    fun j => Ico_subset_Ico_left (le_max_left _ _), fun j => ?_⟩
  have e : Ico (max a (b - (j+1:ℕ)*h)) b \ Ico (max a (b - j*h)) b =
      Ico (max a (b - (j+1:ℕ)*h)) (max a (b - j*h)) := by
    ext x; simp only [Set.mem_sdiff, mem_Ico, not_and, not_lt]
    constructor
    · exact fun h1 => ⟨h1.1.1, lt_of_not_ge fun h2 => (h1.2 h2).not_gt h1.1.2⟩
    · exact fun h1 => ⟨⟨h1.1, h1.2.trans_le (hge j)⟩, fun h2 => (h2.not_gt h1.2).elim⟩
  rw [e]
  refine (hν _ _ (le_max_left _ _) (hmo j.le_succ) (hge j)).trans (mul_le_mul_of_nonneg_left ?_ hΛ)
  have : max a (b - j*h) - h ≤ max a (b - (j+1:ℕ)*h) := by
    rw [← max_sub_sub_right]
    refine max_le_max (by linarith) (le_of_eq ?_)
    push_cast; ring
  linarith

/-- **The cone on both sides, for a law with bounded density.** The event uses the data in [a,b)
only. The count is compared with its own mean. -/
theorem cone_tail {n : ℕ} (hn : 0 < n) (x : ℝ) : ∃ E : Set Batch,
    MeasurableSet[countField (Ico a b)] E ∧
    (poissonSample ν n).real E ≤ 2*tailConst Λ*Real.exp (-(tailRate Λ*x)) ∧
    ∀ w ∉ E, ∀ s ∈ Icc a b,
      |((cnt w a s : ℝ) - n*ν.real (Ico a s))/(n:ℝ)^(1/3:ℝ)| ≤ x + (n:ℝ)^(1/3:ℝ)*(s-a)/2 ∧
      |((cnt w s b : ℝ) - n*ν.real (Ico s b))/(n:ℝ)^(1/3:ℝ)| ≤ x + (n:ℝ)^(1/3:ℝ)*(b-s)/2 := by
  have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have h1 := chain_right hΛ hab hν (show 0 ≤ 1/((n:ℝ)^(1/3:ℝ))^2 by positivity)
  have h2 := chain_left hΛ hab hν (show 0 ≤ 1/((n:ℝ)^(1/3:ℝ))^2 by positivity)
  rw [mul_one_div] at h1 h2
  obtain ⟨E₁, m1, p1, c1⟩ := h1.cone hΛ hn x
  obtain ⟨E₂, m2, p2, c2⟩ := h2.cone hΛ hn x
  set T := (n:ℝ)^(1/3:ℝ)
  refine ⟨E₁ ∪ E₂, m1.union m2, (measureReal_union_le _ _).trans (by linarith), ?_⟩
  intro w hw s hs
  simp only [mem_union, not_or] at hw
  -- the step of a point at distance δ
  have grid (δ : ℝ) (hδ : 0 ≤ δ) : ∃ j : ℕ, j*(1/T^2) ≤ δ ∧ δ ≤ (j+1:ℕ)*(1/T^2) ∧
      (j:ℝ)/T/2 ≤ T*δ/2 := by
    have g1 := Nat.floor_le (show 0 ≤ δ*T^2 by positivity)
    have g2 := Nat.lt_floor_add_one (δ*T^2)
    refine ⟨⌊δ*T^2⌋₊, ?_, ?_, ?_⟩
    · rw [mul_one_div, div_le_iff₀ (by positivity)]; exact g1
    · rw [mul_one_div, le_div_iff₀ (by positivity)]; push_cast; exact g2.le
    · refine div_le_div_of_nonneg_right ?_ zero_le_two
      rw [div_le_iff₀ hT0]
      linarith
  constructor
  · obtain ⟨j, g1, g2, g3⟩ := grid (s-a) (by linarith [hs.1])
    refine (c1 w hw.1 j (Ico a s) measurableSet_Ico (Ico_subset_Ico_right ?_)
      (Ico_subset_Ico_right ?_)).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
    · exact le_min hs.2 (by linarith)
  · obtain ⟨j, g1, g2, g3⟩ := grid (b-s) (by linarith [hs.2])
    refine (c2 w hw.2 j (Ico s b) measurableSet_Ico (Ico_subset_Ico_left ?_)
      (Ico_subset_Ico_left ?_)).trans (by linarith)
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact max_le hs.1 (by linarith)

end sides

/-! ### The guards -/

/-- **The tail of the guards, with a drift.** The observations have the law ν, with density at most
Λ. The compensator is that of f, and the two mean paths differ by at most D n^{1/3}. Outside an
event of small probability, both cones with tip height B hold at all distances of at least
q n^{-1/3}. The event uses the data in [a,b) only. For q = 0 this is a bound for a whole guard. -/
theorem guard_tail {f g : ℝ → ℝ} (hf : Dens f g) {Λ D a b : ℝ} (hΛ : 0 ≤ Λ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) {n : ℕ} (hn : 0 < n)
    (hν : ∀ x y, a ≤ x → x ≤ y → y ≤ b → ν.real (Ico x y) ≤ Λ*(y-x))
    (hD : ∀ x ∈ Icc (0:ℝ) 1,
      |ν.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * (n:ℝ)^(2/3:ℝ) ≤ D) (B q : ℝ) :
    ∃ E : Set Batch, MeasurableSet[countField (Ico a b)] E ∧
      (poissonSample ν n).real E ≤
        2*tailConst Λ*Real.exp (-(tailRate Λ*(B + q/2 - 2*D))) ∧
      ∀ w ∉ E, ∀ s ∈ Icc a b,
        (q ≤ (n:ℝ)^(1/3:ℝ)*(s-a) → |noise f n w a s| ≤ B + (n:ℝ)^(1/3:ℝ)*(s-a)) ∧
        (q ≤ (n:ℝ)^(1/3:ℝ)*(b-s) → |noise f n w s b| ≤ B + (n:ℝ)^(1/3:ℝ)*(b-s)) := by
  obtain ⟨E, h1, h2, h3⟩ := cone_tail hΛ hab hν hn (B + q/2 - 2*D)
  have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  obtain ⟨-, e3, e2⟩ := cube_scale n
  set T := (n:ℝ)^(1/3:ℝ)
  -- the change of the compensator
  have key (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (w : Batch) :
      |noise f n w x y| ≤ |((cnt w x y : ℝ) - n*ν.real (Ico x y))/T| + 2*D := by
    have sp (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
        ρ.real (Ico x y) = ρ.real (Ico 0 y) - ρ.real (Ico 0 x) := by
      have e : Ico x y = Ico 0 y \ Ico 0 x := by
        ext z; simp only [Set.mem_sdiff, mem_Ico, not_and, not_lt]
        exact ⟨fun h => ⟨⟨hx.trans h.1, h.2⟩, fun _ => h.1⟩, fun h => ⟨h.2 h.1.1, h.1.2⟩⟩
      rw [e, measureReal_sdiff (Ico_subset_Ico_right hxy) measurableSet_Ico]
    have ef : ∫ t in x..y, f t = (densLaw f).real (Ico x y) := by
      rw [densLaw_Ico hf hx hxy hy, prim_sub hf.cont]
    have ep (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) : (densLaw f).real (Ico 0 z) = prim f z := by
      rw [densLaw_Ico hf le_rfl hz hz1, prim_zero, sub_zero]
    have i1 := hD x ⟨hx, hxy.trans hy⟩
    have i2 := hD y ⟨hx.trans hxy, hy⟩
    rw [ep x hx (hxy.trans hy)] at i1
    rw [ep y (hx.trans hxy) hy] at i2
    rw [← e2] at i1 i2
    have e4 : noise f n w x y = ((cnt w x y : ℝ) - n*ν.real (Ico x y))/T +
        ((ν.real (Ico 0 y) - prim f y)*T^2 - (ν.real (Ico 0 x) - prim f x)*T^2) := by
      rw [noise, ef, densLaw_Ico hf hx hxy hy, sp ν]
      change _/T = _
      rw [e3]; field_simp; ring
    rw [e4]
    refine (abs_add_le _ _).trans (add_le_add_right ((abs_sub _ _).trans ?_) _)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg T)]
    linarith
  refine ⟨E, h1, h2, fun w hw s hs => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · refine (key a s ha hs.1 (hs.2.trans hb) w).trans ?_
    linarith [(h3 w hw s hs).1]
  · refine (key s b (ha.trans hs.1) hs.2 hb w).trans ?_
    linarith [(h3 w hw s hs).2]

/-- **The guard of a block**, for observations with the law ν. The event uses the data outside the
block only. -/
theorem guard_likely {f g : ℝ → ℝ} (hf : Dens f g) {Λ D c d : ℝ} (hΛ : 0 ≤ Λ) (hc : 0 ≤ c)
    (hcd : c ≤ d) (hd : d ≤ 1) {n : ℕ} (hn : 0 < n)
    (hν : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → ν.real (Ico x y) ≤ Λ*(y-x))
    (hD : ∀ x ∈ Icc (0:ℝ) 1,
      |ν.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * (n:ℝ)^(2/3:ℝ) ≤ D) (B : ℝ) :
    ∃ E : Set Batch, MeasurableSet[countField (Ico 0 1 \ Ico c d)] E ∧
      (poissonSample ν n).real E ≤ 4*tailConst Λ*Real.exp (-(tailRate Λ*(B - 2*D))) ∧
      ∀ w ∉ E, Guard f n B c d w := by
  have hT0 : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  obtain ⟨E₁, m1, p1, c1⟩ := guard_tail hf hΛ le_rfl hc (hcd.trans hd) hn
    (fun x y hx hxy hy => hν x y hx hxy (hy.trans (hcd.trans hd))) hD B 0
  obtain ⟨E₂, m2, p2, c2⟩ := guard_tail hf hΛ (hc.trans hcd) hd le_rfl hn
    (fun x y hx hxy hy => hν x y ((hc.trans hcd).trans hx) hxy hy) hD B 0
  rw [zero_div, add_zero] at p1 p2
  have s1 : Ico 0 c ⊆ Ico 0 1 \ Ico c d := fun x hx =>
    ⟨⟨hx.1, hx.2.trans_le (hcd.trans hd)⟩, fun h => (h.1.trans_lt hx.2).false⟩
  have s2 : Ico d 1 ⊆ Ico 0 1 \ Ico c d := fun x hx =>
    ⟨⟨(hc.trans hcd).trans hx.1, hx.2⟩, fun h => (hx.1.trans_lt h.2).false⟩
  refine ⟨E₁ ∪ E₂, (countField_mono s1 _ m1).union (countField_mono s2 _ m2),
    (measureReal_union_le _ _).trans (by linarith), fun w hw => ?_⟩
  simp only [mem_union, not_or] at hw
  exact ⟨fun s h0 h1 => (c1 w hw.1 s ⟨h0, h1⟩).2 (mul_nonneg hT0 (by linarith)),
    fun s h0 h1 => (c2 w hw.2 s ⟨h0, h1⟩).1 (mul_nonneg hT0 (by linarith))⟩

omit [IsProbabilityMeasure ν] in
/-- The bound for the density in the form that the contract uses. -/
theorem density_bound {f g : ℝ → ℝ} (hf : Dens f g) {L : ℝ} (hL : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ L)
    (hν : ν ≤ 2 • densLaw f) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ν.real (Ico x y) ≤ 2*L*(y-x) := by
  have h1 : (densLaw f).real (Ico x y) ≤ L*(y-x) := by
    rw [densLaw_Ico hf hx hxy hy, prim_sub hf.cont]
    have := intervalIntegral.integral_mono_on (μ := volume) hxy
      (hf.cont.intervalIntegrable x y) (intervalIntegrable_const (c := L))
      fun t ht => hL t ⟨hx.trans ht.1, ht.2.trans hy⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have h2 : ν.real (Ico x y) ≤ 2*(densLaw f).real (Ico x y) := by
    have := hf.prob
    have hfin : (densLaw f) (Ico x y) ≠ ⊤ := measure_ne_top _ _
    have e : (2 • densLaw f) (Ico x y) = densLaw f (Ico x y) + densLaw f (Ico x y) := by
      rw [two_smul, add_apply]
    have := ENNReal.toReal_mono (by rw [e]; finiteness) (hν (Ico x y))
    refine this.trans (le_of_eq ?_)
    rw [e, ENNReal.toReal_add hfin hfin, two_mul]
    rfl
  linarith

end OracleCount.CLT
