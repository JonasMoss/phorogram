module

public import BorelCounts.FirstReturn
public import BorelCounts.Gaps
import Mathlib.Tactic

/-! Frequencies of return lengths. The bound holds for every start and every number of
returns in a finite window at once, so it needs no conditioning on the number of returns. -/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount

theorem exp_le_quadratic {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  linarith

theorem borel_exp_weight {b : ℕ} {c : ℕ → ℝ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : ∀ j, |c j| ≤ 2)
    (hm : ∑ j ∈ Icc 1 b, borelMass j * c j ≤
      (1 - ∑ j ∈ Icc 1 b, borelMass j) - η * ∑ j ∈ Icc 1 b, borelMass j) :
    ∑ j ∈ Icc 1 b, borelMass j * Real.exp (η / 4 * c j) ≤ 1 := by
  set P := ∑ j ∈ Icc 1 b, borelMass j
  have hP : P ≤ 1 := borel_partial_le b
  have hP0 : 0 ≤ P := sum_nonneg fun j _ => borelMass_nonneg j
  have h₁ : ∑ j ∈ Icc 1 b, borelMass j * Real.exp (η / 4 * c j) ≤
      ∑ j ∈ Icc 1 b, (borelMass j + η / 4 * (borelMass j * c j) + η ^ 2 / 4 * borelMass j) := by
    refine sum_le_sum fun j _ => ?_
    have hj := abs_le.mp (hc j)
    have hx : |η / 4 * c j| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < η / 4)]
      nlinarith [hc j, abs_nonneg (c j)]
    have hsq : c j ^ 2 ≤ 4 := by nlinarith
    have := mul_le_mul_of_nonneg_left (exp_le_quadratic hx) (borelMass_nonneg j)
    nlinarith [mul_nonneg (borelMass_nonneg j) (mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hsq))]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at h₁
  nlinarith [mul_nonneg hη.le hP0, mul_nonneg hη.le (sub_nonneg.mpr hP),
    mul_nonneg (mul_nonneg hη.le hη.le) hP0]

/-- Exponential bound for a fixed number of returns. -/
theorem borel_list_tail {b m : ℕ} {c : ℕ → ℝ} {η s : ℝ} (hη : 0 < η)
    (hw : ∑ j ∈ Icc 1 b, borelMass j * Real.exp (η / 4 * c j) ≤ 1) :
    ∑ f ∈ (Fintype.piFinset fun _ : Fin m => Icc 1 b).filter (fun f => s ≤ ∑ i, c (f i)),
      ∏ i, borelMass (f i) ≤ Real.exp (-(η / 4 * s)) := by
  have hprod (f : Fin m → ℕ) : ∏ i, borelMass (f i) * Real.exp (η / 4 * c (f i)) =
      (∏ i, borelMass (f i)) * Real.exp (η / 4 * ∑ i, c (f i)) := by
    rw [prod_mul_distrib, ← Real.exp_sum, mul_sum]
  have h0 (f : Fin m → ℕ) : 0 ≤ ∏ i, borelMass (f i) := prod_nonneg fun i _ => borelMass_nonneg _
  calc
    _ ≤ ∑ f ∈ (Fintype.piFinset fun _ : Fin m => Icc 1 b).filter (fun f => s ≤ ∑ i, c (f i)),
        Real.exp (-(η / 4 * s)) * ∏ i, borelMass (f i) * Real.exp (η / 4 * c (f i)) := by
      refine sum_le_sum fun f hf => ?_
      have hs := (mem_filter.mp hf).2
      rw [hprod, mul_left_comm, ← Real.exp_add]
      refine le_mul_of_one_le_right (h0 f) (Real.one_le_exp ?_)
      nlinarith
    _ ≤ ∑ f ∈ Fintype.piFinset fun _ : Fin m => Icc 1 b,
        Real.exp (-(η / 4 * s)) * ∏ i, borelMass (f i) * Real.exp (η / 4 * c (f i)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun f _ _ =>
        mul_nonneg (Real.exp_pos _).le (prod_nonneg fun i _ =>
          mul_nonneg (borelMass_nonneg _) (Real.exp_pos _).le)
    _ = Real.exp (-(η / 4 * s)) *
        (∑ j ∈ Icc 1 b, borelMass j * Real.exp (η / 4 * c j)) ^ m := by
      rw [← mul_sum, sum_prod_piFinset (Icc 1 b) fun _ j => borelMass j * Real.exp (η / 4 * c j)]
      simp
    _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ (sum_nonneg fun j _ =>
        mul_nonneg (borelMass_nonneg _) (Real.exp_pos _).le) hw)

/-- The number of returns of length `k` deviates from its mean by more than `η` per return
plus `s`, for some start and some run of returns inside the window `[0,M]`. -/
def DevEvent (k M : ℕ) (η s : ℝ) (x : ℕ → ℕ) : Prop :=
  ∃ a ≤ M, ∃ ks : List ℕ, ks.length ≤ M ∧ a + ks.sum ≤ M ∧ ReturnList x a ks ∧
    s ≤ |(ks.count k : ℝ) - borelMass k * ks.length| - η * ks.length

theorem DevEvent.congr {k M : ℕ} {η s : ℝ} {x y : ℕ → ℕ} (h : ∀ i ∈ range M, x i = y i) :
    DevEvent k M η s x ↔ DevEvent k M η s y := by
  refine exists_congr fun a => and_congr_right fun _ => exists_congr fun ks =>
    and_congr_right fun _ => and_congr_right fun hs => and_congr_left fun _ => ?_
  exact ReturnList.congr fun i hi => h i (by simp only [mem_Ico] at hi; simp only [mem_range]; omega)

theorem returnList_pos {x : ℕ → ℕ} {ks : List ℕ} {a : ℕ} (h : ReturnList x a ks) :
    ∀ k ∈ ks, 1 ≤ k := by
  induction ks generalizing a with
  | nil => simp
  | cons j ks ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h.1.1
    · exact ih h.2 k hk

/-- Tail of the deviation event. -/
theorem dev_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℕ}
    (hi : iIndepFun ξ P) (hm : ∀ i, Measurable (ξ i))
    (hl : ∀ i, HasLaw (ξ i) (poissonMeasure 1) P) {k M : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M)
    {η s : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    P.real {ω | DevEvent k M η s fun i => ξ i ω} ≤
      2 * (M + 1) ^ 2 * Real.exp (-(η / 4 * s)) := by
  classical
  have : IsProbabilityMeasure P := hi.isProbabilityMeasure
  set p := borelMass k
  have hp0 : 0 ≤ p := borelMass_nonneg k
  have hkI : k ∈ Icc 1 M := mem_Icc.mpr ⟨hk, hkM⟩
  have hp1 : p ≤ 1 := (single_le_sum (f := borelMass) (fun j _ => borelMass_nonneg j) hkI).trans
    (borel_partial_le M)
  let c : Bool → ℕ → ℝ := fun u j =>
    if u then (if j = k then 1 else 0) - (p + η) else (p - η) - if j = k then 1 else 0
  have hPk : ∑ j ∈ Icc 1 M, borelMass j * (if j = k then (1 : ℝ) else 0) = p := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq', ite_eq_left hkI]
  have hP : ∑ j ∈ Icc 1 M, borelMass j ≤ 1 := borel_partial_le M
  have hP0 : 0 ≤ ∑ j ∈ Icc 1 M, borelMass j := sum_nonneg fun j _ => borelMass_nonneg j
  have hw (u : Bool) : ∑ j ∈ Icc 1 M, borelMass j * Real.exp (η / 4 * c u j) ≤ 1 := by
    refine borel_exp_weight hη hη1 (fun j => ?_) ?_
    · cases u <;> simp only [c, Bool.false_eq_true, ite_false, ite_true] <;> split_ifs <;>
        rw [abs_le] <;> constructor <;> linarith
    · cases u
      · simp only [c, Bool.false_eq_true, ite_false, mul_sub, sum_sub_distrib, ← sum_mul, hPk]
        nlinarith
      · simp only [c, ite_true, mul_sub, sum_sub_distrib, ← sum_mul, hPk]
        nlinarith
  let F : Bool → (m : ℕ) → Finset (Fin m → ℕ) := fun u m =>
    (Fintype.piFinset fun _ : Fin m => Icc 1 M).filter fun f => s ≤ ∑ i, c u (f i)
  have hsum (u : Bool) (ks : List ℕ) : ∑ i : Fin ks.length, c u (ks.get i) =
      if u then (ks.count k : ℝ) - (p + η) * ks.length
        else (p - η) * ks.length - ks.count k := by
    have hcount : ∑ i : Fin ks.length, (if ks.get i = k then (1 : ℝ) else 0) = ks.count k := by
      induction ks with
      | nil => simp
      | cons j ks ih =>
        have e := Fin.sum_univ_succ (n := ks.length)
          (fun i => if (j :: ks).get i = k then (1 : ℝ) else 0)
        refine e.trans ?_
        rw [List.count_cons, add_comm, Nat.cast_add]
        congr 1
        by_cases h : j = k <;> simp [h]
    cases u
    · simp only [c, Bool.false_eq_true, ite_false, sum_sub_distrib, hcount, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    · simp only [c, ite_true, sum_sub_distrib, hcount, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
  have hsub : {ω | DevEvent k M η s fun i => ξ i ω} ⊆
      ⋃ a ∈ range (M + 1), ⋃ m ∈ range (M + 1), ⋃ u ∈ (univ : Finset Bool), ⋃ f ∈ F u m,
        {ω | ReturnList (fun i => ξ i ω) a (List.ofFn f)} := by
    rintro ω ⟨a, ha, ks, hlen, hs, hR, hdev⟩
    have hks : ∀ i : Fin ks.length, ks.get i ∈ Icc 1 M := fun i => by
      have h₁ := returnList_pos hR _ (List.get_mem ks i)
      have h₂ := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.get_mem ks i)
      exact mem_Icc.mpr ⟨h₁, by omega⟩
    have hu : ∃ u, s ≤ ∑ i : Fin ks.length, c u (ks.get i) := by
      rcases le_total 0 ((ks.count k : ℝ) - p * ks.length) with h | h
      · refine ⟨true, ?_⟩
        rw [abs_of_nonneg h] at hdev
        rw [hsum]; simp only [ite_true]; linarith
      · refine ⟨false, ?_⟩
        rw [abs_of_nonpos h] at hdev
        rw [hsum]; simp only [Bool.false_eq_true, ite_false]; linarith
    obtain ⟨u, hu⟩ := hu
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨a, by simp; omega, ks.length, by simp; omega, u, mem_univ _, ks.get,
      mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hks, hu⟩, ?_⟩
    simpa only [Set.mem_ofPred_eq, List.ofFn_get] using hR
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  have hone (a m : ℕ) (u : Bool) :
      P.real (⋃ f ∈ F u m, {ω | ReturnList (fun i => ξ i ω) a (List.ofFn f)}) ≤
        Real.exp (-(η / 4 * s)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine le_trans (le_of_eq (sum_congr rfl fun f _ => ?_)) (borel_list_tail hη (hw u))
    rw [return_list_prob hi hm hl, List.map_ofFn, List.prod_ofFn]
    rfl
  calc
    _ ≤ ∑ a ∈ range (M + 1), ∑ m ∈ range (M + 1), ∑ u ∈ (univ : Finset Bool),
        Real.exp (-(η / 4 * s)) := by
      refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun a _ => ?_)
      refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun m _ => ?_)
      exact (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun u _ => hone a m u)
    _ = _ := by
      simp only [sum_const, card_range, card_univ, Fintype.card_bool, nsmul_eq_mul]
      push_cast; ring

/-- The same bound for a finite vector of increments. -/
theorem dev_prob_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {ζ : Fin M → Ω → ℕ} (hi : iIndepFun ζ P) (hm : ∀ i, Measurable (ζ i))
    (hl : ∀ i, HasLaw (ζ i) (poissonMeasure 1) P) {k : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M)
    {η s : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    MeasurableSet {ω | DevEvent k M η s fun i => if h : i < M then ζ ⟨i, h⟩ ω else 0} ∧
    P.real {ω | DevEvent k M η s fun i => if h : i < M then ζ ⟨i, h⟩ ω else 0} ≤
      2 * (M + 1) ^ 2 * Real.exp (-(η / 4 * s)) := by
  let μ := Measure.infinitePi fun _ : ℕ => poissonMeasure 1
  let ξ : ℕ → (ℕ → ℕ) → ℕ := fun i x => x i
  have hi' : iIndepFun ξ μ := iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id
  have hm' (i : ℕ) : Measurable (ξ i) := measurable_pi_apply i
  have hl' (i : ℕ) : HasLaw (ξ i) (poissonMeasure 1) μ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => poissonMeasure 1) i).hasLaw
  let E : Set (Fin M → ℕ) := {v | DevEvent k M η s fun i => if h : i < M then v ⟨i, h⟩ else 0}
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  have h₁ : HasLaw (fun ω i => ζ i ω) (Measure.pi fun _ : Fin M => poissonMeasure 1) P :=
    hi.hasLaw_pi hl
  have h₂ : HasLaw (fun ω (i : Fin M) => ξ i ω) (Measure.pi fun _ : Fin M => poissonMeasure 1) μ :=
    (hi'.precomp Fin.val_injective).hasLaw_pi fun i => hl' i
  refine ⟨(Measurable.of_eval hm) hE, ?_⟩
  have e₁ := h₁.measureReal_eq (p := fun v => v ∈ E) hE
  have e₂ := h₂.measureReal_eq (p := fun v => v ∈ E) hE
  refine (e₁.trans e₂.symm).trans_le (le_trans (le_of_eq ?_)
    (dev_prob (s := s) hi' hm' hl' hk hkM hη hη1))
  congr 1
  ext ω
  exact DevEvent.congr fun i hi => by simp only [mem_range] at hi; simp [hi, ξ]

end OracleCount
