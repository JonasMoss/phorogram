module

public import TameBins.Defs
public import Information.Concentration
public import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic

/-!
# From probability one half to almost sure: a few changes of the sample

Let `A` be any set of samples that is not rare. Then all samples, off an event with probability
`C exp (-t ^ 2 / n)`, are in `A` after a change of fewer than `t` observations. So a statistic that
changes little with each observation, and that has a bound with probability one half, has almost the
same bound almost surely. The set `A` need not be measurable.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure

variable {n : ℕ} {K : Set (Fin n → ℝ)}

/-- The least number of changes that lead from `X` into `K`. -/
def dist (K : Set (Fin n → ℝ)) (X : Fin n → ℝ) : ℕ := sInf {k | ∃ Y ∈ K, hammingDist X Y = k}

theorem dist_le {X Y : Fin n → ℝ} (h : Y ∈ K) : dist K X ≤ hammingDist X Y :=
  Nat.sInf_le ⟨Y, h, rfl⟩

theorem exists_dist (hK : K.Nonempty) (X : Fin n → ℝ) : ∃ Y ∈ K, hammingDist X Y = dist K X := by
  obtain ⟨Y, hY⟩ := hK
  exact Nat.sInf_mem (s := {k | ∃ Y ∈ K, hammingDist X Y = k}) ⟨_, Y, hY, rfl⟩

theorem dist_le_card (hK : K.Nonempty) (X : Fin n → ℝ) : dist K X ≤ n := by
  obtain ⟨Y, -, h⟩ := exists_dist hK X
  rw [← h]
  exact hammingDist_le_card_fintype.trans_eq (Fintype.card_fin n)

theorem hamming_one {i : Fin n} {X Y : Fin n → ℝ} (h : ∀ j, j ≠ i → X j = Y j) :
    hammingDist X Y ≤ 1 := by
  rw [hammingDist]
  refine (Finset.card_le_card (t := {i}) fun j hj => ?_).trans_eq (Finset.card_singleton i)
  rw [Finset.mem_singleton]
  by_contra hne
  exact (Finset.mem_filter.1 hj).2 (h j hne)

theorem dist_lip (hK : K.Nonempty) (X Y : Fin n → ℝ) : dist K X ≤ hammingDist X Y + dist K Y := by
  obtain ⟨Z, hZ, h⟩ := exists_dist hK Y
  rw [← h]
  exact (dist_le hZ).trans (hammingDist_triangle X Y Z)

theorem dist_closed (hK : IsCompact K) (hne : K.Nonempty) (k : ℕ) :
    IsClosed {X | dist K X ≤ k} := by
  classical
  have h : {X | dist K X ≤ k} = ⋃ I ∈ Finset.univ.filter fun I : Finset (Fin n) => I.card ≤ k,
      (fun X (i : {i // i ∉ I}) => X i) ⁻¹' ((fun X (i : {i // i ∉ I}) => X i) '' K) := by
    ext X
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_preimage,
      mem_image, exists_prop]
    constructor
    · intro hX
      obtain ⟨Y, hY, h⟩ := exists_dist hne X
      refine ⟨Finset.univ.filter fun i => X i ≠ Y i, h.trans_le hX, Y, hY, funext fun i => ?_⟩
      have := i.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
      exact this.symm
    · rintro ⟨I, hI, Y, hY, h⟩
      refine (dist_le hY).trans ((Finset.card_le_card fun i hi => ?_).trans hI)
      by_contra hiI
      exact (Finset.mem_filter.1 hi).2 (congrFun h ⟨i, hiI⟩).symm
  rw [h]
  refine Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun I _ => ?_
  have hc : Continuous fun (X : Fin n → ℝ) (i : {i // i ∉ I}) => X i := by fun_prop
  exact (hK.image hc).isClosed.preimage hc

theorem dist_measurable (hK : IsCompact K) (hne : K.Nonempty) :
    Measurable fun X => (dist K X : ℝ) := by
  have h : Measurable (dist K) := measurable_of_Iic fun k => (dist_closed hK hne k).measurableSet
  exact (measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp h

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- **A few changes**, for a compact set. -/
theorem blow_compact (hn : 0 < n) (hK : IsCompact K) {p t : ℝ} (hp : 0 < p)
    (h : p ≤ (Measure.pi fun _ : Fin n => P).real K) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P).real {X | t ≤ dist K X} ≤ Real.exp (-(t ^ 2 / n)) / p := by
  set Q := Measure.pi fun _ : Fin n => P
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : K.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.1 h0, measureReal_empty] at h
    linarith
  have hm := dist_measurable hK hne
  have hb : ∀ X, |(dist K X : ℝ)| ≤ n := fun X => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast dist_le_card hne X
  have hl : ∀ (i : Fin n) (x y : Fin n → ℝ), (∀ j, j ≠ i → x j = y j) →
      |(dist K x : ℝ) - dist K y| ≤ 1 := fun i x y hxy => by
    have h1 := (dist_lip hne x y).trans (Nat.add_le_add_right (hamming_one hxy) _)
    have h2 := (dist_lip hne y x).trans
      (Nat.add_le_add_right (hamming_one fun j hj => (hxy j hj).symm) _)
    have h1' : (dist K x : ℝ) ≤ 1 + dist K y := by exact_mod_cast h1
    have h2' : (dist K y : ℝ) ≤ 1 + dist K x := by exact_mod_cast h2
    rw [abs_le]; constructor <;> linarith
  set m := ∫ X, (dist K X : ℝ) ∂Q
  have hmgf := fun s : ℝ => OracleCount.Information.product_mgf (P := P) hm hb zero_le_one hl s
  have hint : ∀ s : ℝ, Integrable (fun X => Real.exp (s * dist K X)) Q := fun s =>
    ProbabilityTheory.integrable_exp_mul_of_mem_Icc hm.aemeasurable (a := -n) (b := n)
      (.of_forall fun X => abs_le.1 (hb X))
  set s := 2 * t / n with hs
  have hs0 : 0 ≤ s := by positivity
  -- the mean is small, since `K` is not rare
  have h1 : p ≤ Real.exp (-s * m + n * 1 ^ 2 * (-s) ^ 2 / 8) := by
    refine h.trans (le_trans ?_ (hmgf (-s)))
    have h2 : Q.real K = ∫ X, K.indicator (fun _ => (1 : ℝ)) X ∂Q := by
      rw [integral_indicator_const _ hK.measurableSet, smul_eq_mul, mul_one]
    rw [h2]
    refine integral_mono ((integrable_const _).indicator hK.measurableSet) (hint _) fun X => ?_
    by_cases hX : X ∈ K
    · have : dist K X = 0 := Nat.le_zero.1 ((dist_le hX).trans_eq (hammingDist_self X))
      simp [indicator_of_mem hX, this]
    · rw [indicator_of_notMem hX]; positivity
  have h3 : Q.real {X | t ≤ dist K X} ≤ Real.exp (-(s * t)) *
      Real.exp (s * m + n * 1 ^ 2 * s ^ 2 / 8) := by
    have h4 := mul_meas_ge_le_integral_of_nonneg (μ := Q)
      (.of_forall fun X => (Real.exp_pos (s * dist K X)).le) (hint s) (Real.exp (s * t))
    have h5 : Q.real {X | t ≤ dist K X} ≤ Q.real {X | Real.exp (s * t) ≤ Real.exp (s * dist K X)} :=
      measureReal_mono (fun X hX => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hX hs0))
        (measure_ne_top _ _)
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le).trans (h4.trans (hmgf s))
  rw [le_div_iff₀ hp]
  refine (mul_le_mul h3 h1 hp.le (by positivity)).trans (le_of_eq ?_)
  rw [← Real.exp_add, ← Real.exp_add, hs]
  congr 1
  field_simp; ring

/-- **A few changes.** All samples are close to samples in `A`, off a rare event. -/
theorem blow_up (hn : 0 < n) {A : Set (Fin n → ℝ)} {p t : ℝ} (hp : 0 < p)
    (h : (Measure.pi fun _ : Fin n => P).real Aᶜ < 1 - p) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P).real {X | ∀ Y ∈ A, t ≤ hammingDist X Y} ≤
      Real.exp (-(t ^ 2 / n)) / p := by
  set Q := Measure.pi fun _ : Fin n => P
  set M := (toMeasurable Q Aᶜ)ᶜ
  have hM : MeasurableSet M := (measurableSet_toMeasurable _ _).compl
  have h1 : p < Q.real M := by
    rw [probReal_compl_eq_one_sub (measurableSet_toMeasurable _ _), measureReal_def,
      measure_toMeasurable, ← measureReal_def]
    linarith
  have h2 : ENNReal.ofReal p < Q M := by
    rw [← ofReal_measureReal]
    exact (ENNReal.ofReal_lt_ofReal_iff (hp.trans h1)).2 h1
  obtain ⟨K, hKM, hK, h3⟩ := hM.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) h2
  have h4 : p ≤ Q.real K := by
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h3.le
  have hne : K.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.1 h0, measureReal_empty] at h4
    linarith
  refine (measureReal_mono (fun X hX => ?_) (measure_ne_top _ _)).trans (blow_compact hn hK hp h4 ht)
  obtain ⟨Y, hY, h5⟩ := exists_dist hne X
  have hYA : Y ∈ A := by
    by_contra h6
    exact hKM hY (subset_toMeasurable _ _ h6)
  change t ≤ (dist K X : ℝ)
  rw [← h5]
  exact hX Y hYA

/-- A statistic that changes by at most `b` with each observation. -/
def Lip (b : ℝ) (S : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (i : Fin n) (X Y : Fin n → ℝ), (∀ j, j ≠ i → X j = Y j) → S X ≤ S Y + b

theorem Lip.le {b : ℝ} {S : (Fin n → ℝ) → ℝ} (h : Lip b S) (X Y : Fin n → ℝ) :
    S X ≤ S Y + hammingDist X Y * b := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, hammingDist X Y = k := ⟨_, rfl⟩
  rw [hk]
  induction k generalizing X with
  | zero => rw [eq_of_hammingDist_eq_zero hk]; simp
  | succ k ih =>
    have h1 : (Finset.univ.filter fun i => X i ≠ Y i).Nonempty := by
      rw [← Finset.card_pos]; exact (Nat.succ_pos k).trans_eq hk.symm
    obtain ⟨i, hi⟩ := h1
    have h2 : hammingDist (Function.update X i (Y i)) Y = k := by
      have h3 : (Finset.univ.filter fun j => Function.update X i (Y i) j ≠ Y j) =
          (Finset.univ.filter fun j => X j ≠ Y j).erase i := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [hammingDist, h3, Finset.card_erase_of_mem hi]
      exact Nat.sub_eq_of_eq_add hk
    have h4 := ih _ h2
    have h5 := h i X (Function.update X i (Y i)) fun j hj => by simp [hj]
    push_cast; linarith

/-- **From probability one half to a rare event**, for a statistic that changes little with each
observation. -/
theorem lift (hn : 0 < n) {S : (Fin n → ℝ) → ℝ} {a b p t : ℝ} (hb : 0 ≤ b) (hS : Lip b S)
    (hp : 0 < p) (h : (Measure.pi fun _ : Fin n => P).real {X | a < S X} < 1 - p) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P).real {X | a + t * b < S X} ≤ Real.exp (-(t ^ 2 / n)) / p := by
  have h0 := blow_up (A := {X | S X ≤ a}) hn hp
    (by rwa [show {X | S X ≤ a}ᶜ = {X | a < S X} by ext X; simp]) ht
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h0
  intro X hX Y hY
  by_contra h1
  have h2 := hS.le X Y
  have h3 := mul_le_mul_of_nonneg_right (not_le.1 h1).le hb
  have h4 : S Y ≤ a := hY
  have h5 : a + t * b < S X := hX
  linarith

end TameBins.Sure
