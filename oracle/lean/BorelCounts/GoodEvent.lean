module

public import BorelCounts.BlockRanks
public import Count.FixedSample
public import Count.Blocks
import Mathlib.Tactic

/-! The regular sample event. All blocks, lattice phases and starts are controlled at once
for the Poisson sample. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount

/-- Exponential tail of a Poisson count, both signs. -/
theorem count_tail (r : ℝ≥0) {S : Set ℝ} (hS : MeasurableSet S) {θ : ℝ} (hθ : |θ| ≤ 1) (x : ℝ) :
    (poissonSample uniformTime r).real
      {w | x ≤ θ * ((countIn S w : ℝ) - r * uniformTime.real S)} ≤
      Real.exp (θ ^ 2 * (r * uniformTime.real S) - x) := by
  set m : ℝ≥0 := r * (uniformTime S).toNNReal
  have hm : (m : ℝ) = r * uniformTime.real S := by
    simp only [m, NNReal.coe_mul, measureReal_def]; rfl
  have h := poisson_log_tail (P := poissonSample uniformTime r) (r := fun _ => m)
    (X := fun _ => countIn S) (n := 1) (fun _ _ => θ) (fun _ _ => measurable_countIn hS)
    (fun _ _ => countIn_law uniformTime r hS) iIndepFun.of_subsingleton (x - θ ^ 2 * m)
  rw [← hm]
  rw [show θ ^ 2 * (m : ℝ) - x = -(x - θ ^ 2 * m) by ring]
  refine le_trans (measureReal_mono fun w hw => ?_) h
  simp only [mem_ofPred_eq] at hw
  simp only [mem_ofPred_eq, logWeight, Finset.sum_range_one]
  have he := exp_le_quadratic hθ
  nlinarith [mul_le_mul_of_nonneg_left he m.2]

def window (n : ℕ) (a c : ℝ) : Set ℝ := Ioc (a / n) (c / n)

theorem window_measurable (n : ℕ) (a c : ℝ) : MeasurableSet (window n a c) := measurableSet_Ioc

theorem window_le {n : ℕ} (hn : 0 < n) {a c : ℝ} (hac : a ≤ c) :
    ((n : ℝ≥0) : ℝ) * uniformTime.real (window n a c) ≤ c - a := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : uniformTime.real (window n a c) ≤ volume.real (window n a c) :=
    ENNReal.toReal_mono (by simp [window]) (Measure.restrict_apply_le _ _)
  rw [window, Real.volume_real_Ioc_of_le (div_le_div_of_nonneg_right hac hn'.le), ← sub_div,
    le_div_iff₀ hn'] at h
  rw [NNReal.coe_natCast, mul_comm]; exact h

theorem window_eq {n : ℕ} (hn : 0 < n) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ n) :
    ((n : ℝ≥0) : ℝ) * uniformTime.real (window n a c) = c - a := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : window n a c ⊆ Ioc 0 1 :=
    Ioc_subset_Ioc (div_nonneg ha hn'.le) ((div_le_one hn').mpr hc)
  have h : uniformTime.real (window n a c) = volume.real (window n a c) := by
    rw [uniformTime, measureReal_restrict_apply (window_measurable _ _ _),
      inter_eq_self_of_subset_left hsub]
  rw [h, window, Real.volume_real_Ioc_of_le (div_le_div_of_nonneg_right hac hn'.le), ← sub_div,
    NNReal.coe_natCast, mul_div_cancel₀ _ hn'.ne']

/-- Times close to a lattice time. -/
def closeSet (n b : ℕ) (z₀ φ d : ℝ) : Set ℝ :=
  ⋃ j ∈ Finset.Icc (1 : ℤ) b, Icc ((latticeTime z₀ φ j - d) / n) ((latticeTime z₀ φ j + d) / n)

theorem closeSet_measurable (n b : ℕ) (z₀ φ d : ℝ) : MeasurableSet (closeSet n b z₀ φ d) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc

theorem closeSet_le {n b : ℕ} (hn : 0 < n) {z₀ φ d : ℝ} (hd : 0 ≤ d) :
    ((n : ℝ≥0) : ℝ) * uniformTime.real (closeSet n b z₀ φ d) ≤ b * (2 * d) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : uniformTime.real (closeSet n b z₀ φ d) ≤ ∑ j ∈ Finset.Icc (1 : ℤ) b, 2 * d / n := by
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have h : uniformTime.real (Icc ((latticeTime z₀ φ j - d) / n) ((latticeTime z₀ φ j + d) / n))
        ≤ volume.real (Icc ((latticeTime z₀ φ j - d) / n) ((latticeTime z₀ φ j + d) / n)) :=
      ENNReal.toReal_mono (by simp) (Measure.restrict_apply_le _ _)
    refine h.trans_eq ?_
    rw [Real.volume_real_Icc_of_le (div_le_div_of_nonneg_right (by linarith) hn'.le), ← sub_div]
    ring
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, show ((b : ℤ) + 1 - 1).toNat = b by omega,
    ← mul_div_assoc, le_div_iff₀ hn'] at h₁
  rw [NNReal.coe_natCast, mul_comm]; exact h₁

/-- Increments of the sample along a lattice level. -/
def batchSteps (n : ℕ) (z₀ φ : ℝ) (w : Batch) (i : ℕ) : ℕ :=
  countIn (window n (latticeTime z₀ φ (i + 1)) (latticeTime z₀ φ (i + 1 + 1))) w

theorem devEvent_tail {n b k : ℕ} (hn : 0 < n) {z₀ φ : ℝ} (hz : 0 ≤ z₀) (hφ : φ ∈ Ico (0 : ℝ) 1)
    (hend : z₀ + b ≤ n) (hk : 1 ≤ k) (hkb : k < b) {η s : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    MeasurableSet {w | DevEvent k (b - 1) η s (batchSteps n z₀ φ w)} ∧
    (poissonSample uniformTime n).real {w | DevEvent k (b - 1) η s (batchSteps n z₀ φ w)} ≤
      2 * (b : ℝ) ^ 2 * Real.exp (-(η / 4 * s)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let ζ : Fin (b - 1) → Batch → ℕ := fun i w => batchSteps n z₀ φ w i
  let A : Fin (b - 1) → Set ℝ := fun i =>
    window n (latticeTime z₀ φ ((i : ℕ) + 1)) (latticeTime z₀ φ ((i : ℕ) + 1 + 1))
  have hdis : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    have key (i j : Fin (b - 1)) (hij : i < j) : Disjoint (A i) (A j) := by
      refine Set.disjoint_left.mpr fun x hx hx' => ?_
      have h₁ := (hx'.1.trans_le hx.2)
      rw [div_lt_div_iff_of_pos_right hn'] at h₁
      have h₂ : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast (show (i : ℕ) + 1 ≤ j from hij)
      unfold latticeTime at h₁; push_cast at h₁; linarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  have hi : iIndepFun ζ (poissonSample uniformTime n) := by
    have h := independent_regions uniformTime n (κ := Unit) (S := fun i _ => A i) hdis
      (fun i _ => window_measurable _ _ _) (fun _ _ => Subset.rfl)
    exact h.comp (fun _ f => f ()) (fun _ => measurable_pi_apply ())
  have hm (i) : Measurable (ζ i) := measurable_countIn (window_measurable _ _ _)
  have hl (i) : HasLaw (ζ i) (poissonMeasure 1) (poissonSample uniformTime n) := by
    refine ⟨(hm i).aemeasurable, ?_⟩
    change (poissonSample uniformTime n).map (countIn (A i)) = _
    rw [countIn_law _ _ (window_measurable _ _ _)]
    congr 1
    apply NNReal.coe_injective
    have hib : ((i : ℕ) : ℝ) + 2 ≤ b := by
      have := i.isLt
      exact_mod_cast (show (i : ℕ) + 2 ≤ b by omega)
    have h := window_eq hn (a := latticeTime z₀ φ ((i : ℕ) + 1))
      (c := latticeTime z₀ φ ((i : ℕ) + 1 + 1))
      (by unfold latticeTime; push_cast; linarith [hφ.2, (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ _)])
      (by unfold latticeTime; push_cast; linarith)
      (by unfold latticeTime; push_cast; linarith [hφ.1])
    rw [NNReal.coe_mul, NNReal.coe_one]
    refine h.trans ?_
    unfold latticeTime; push_cast; ring
  have h := dev_prob_fin hi hm hl hk (by omega : k ≤ b - 1) (s := s) hη hη1
  have he : {w | DevEvent k (b - 1) η s (batchSteps n z₀ φ w)} =
      {w | DevEvent k (b - 1) η s fun i => if h : i < b - 1 then ζ ⟨i, h⟩ w else 0} := by
    ext w
    exact DevEvent.congr fun i hi => by simp only [Finset.mem_range] at hi; simp [hi, ζ]
  rw [he]
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [show ((b - 1 : ℕ) : ℝ) + 1 = b by exact_mod_cast (show b - 1 + 1 = b by omega)]

/-- Samples with an irregular block. `q` is the scale of the errors, `b = q⁸`. -/
def BadSample (n q k : ℕ) (η : ℝ) : Set Batch :=
  (⋃ j ∈ Finset.range (n / q ^ 8 + 1), {w | (3 * (q ^ 8 : ℕ) : ℝ) ≤
      countIn (window n (j * (q ^ 8 : ℕ)) (j * (q ^ 8 : ℕ) + (q ^ 8 : ℕ))) w}) ∪
  ((⋃ j ∈ Finset.range (n / q ^ 8), ⋃ i ∈ Finset.range (q ^ 8 + 1), {w | (q : ℝ) ^ 5 ≤
      |(countIn (window n (j * (q ^ 8 : ℕ)) (j * (q ^ 8 : ℕ) + i)) w : ℝ) - i|}) ∪
  ((⋃ j ∈ Finset.range (n / q ^ 8), ⋃ p ∈ Finset.range (q ^ 8), {w | (q : ℝ) ≤
      countIn (closeSet n (q ^ 8) (j * (q ^ 8 : ℕ)) (p / (q ^ 8 : ℕ))
        (3 * (1 / (q ^ 8 : ℕ)))) w}) ∪
  ⋃ j ∈ Finset.range (n / q ^ 8), ⋃ p ∈ Finset.range (q ^ 8),
    {w | DevEvent k (q ^ 8 - 1) η q (batchSteps n (j * (q ^ 8 : ℕ)) (p / (q ^ 8 : ℕ)) w)}))

theorem union_two {P : Measure Batch} (J K : ℕ) {E : ℕ → ℕ → Set Batch} {c : ℝ}
    (h : ∀ j < J, ∀ i < K, P.real (E j i) ≤ c) :
    P.real (⋃ j ∈ Finset.range J, ⋃ i ∈ Finset.range K, E j i) ≤ J * (K * c) := by
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K * c)
    fun j hj => ?_).trans_eq (by simp))
  exact (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ c
    fun i hi => h j (Finset.mem_range.mp hj) i (Finset.mem_range.mp hi)).trans_eq (by simp))

theorem badSample_prob {n q k : ℕ} (hn : 0 < n) (hq : 1 ≤ q) (hk : 1 ≤ k) (hkq : k < q ^ 8)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    MeasurableSet (BadSample n q k η) ∧ (poissonSample uniformTime n).real (BadSample n q k η) ≤
      8 * Real.exp 12 * (n + 1) * ((q : ℝ) ^ 8 + 1) ^ 3 * Real.exp (-(η / 4 * q)) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  unfold BadSample
  have hbe : ((q ^ 8 : ℕ) : ℝ) = (q : ℝ) ^ 8 := by push_cast; rfl
  have hb1 : (1 : ℝ) ≤ (q ^ 8 : ℕ) := by rw [hbe]; exact one_le_pow₀ hq'
  have hbq : (q : ℝ) ≤ (q ^ 8 : ℕ) := by rw [hbe]; exact le_self_pow₀ hq' (by norm_num)
  rw [← hbe]
  generalize hb : q ^ 8 = b at *
  have hb0 : (0 : ℝ) < b := by linarith
  have hsq : ((q : ℝ) ^ 4) ^ 2 = b := by rw [hbe]; ring
  set P := poissonSample uniformTime n
  set e := Real.exp (-(η / 4 * q))
  have he0 : 0 < e := Real.exp_pos _
  have hE0 : 1 ≤ Real.exp 12 := Real.one_le_exp (by norm_num)
  have hηq : η / 4 * q ≤ q := by nlinarith
  have hexp {x : ℝ} (hx : x ≤ 12 - q) : Real.exp x ≤ Real.exp 12 * e := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hfull (j : ℕ) (hj : j < n / b) : (j : ℝ) * b + b ≤ n := by
    have : (j + 1) * b ≤ n := (Nat.mul_le_mul_right b hj).trans (Nat.div_mul_le_self n b)
    have : ((j : ℝ) + 1) * b ≤ n := by exact_mod_cast this
    linarith
  -- block mass
  have t₁ (j : ℕ) : P.real {w | (3 * b : ℝ) ≤ countIn (window n (j * b) (j * b + b)) w} ≤
      Real.exp 12 * e := by
    have hl := window_le hn (show (j * b : ℝ) ≤ j * b + b by linarith)
    set l := ((n : ℝ≥0) : ℝ) * uniformTime.real (window n (j * b) (j * b + b))
    have h := count_tail (n : ℝ≥0) (window_measurable n (j * b) (j * b + b)) (θ := 1) (by simp)
      (3 * b - l)
    refine (measureReal_mono fun w hw => ?_).trans (h.trans (hexp ?_))
    · simp only [mem_ofPred_eq] at hw ⊢; linarith
    · linarith
  -- oscillation
  have t₂ (j : ℕ) (hj : j < n / b) (i : ℕ) (hi : i < b + 1) :
      P.real {w | (q : ℝ) ^ 5 ≤ |(countIn (window n (j * b) (j * b + i)) w : ℝ) - i|} ≤
        2 * (Real.exp 12 * e) := by
    have hib : (i : ℝ) ≤ b := by exact_mod_cast Nat.lt_succ_iff.mp hi
    have hl := window_eq hn (show (0 : ℝ) ≤ j * b by positivity)
      (show (j * b : ℝ) ≤ j * b + i by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
      (by linarith [hfull j hj])
    rw [add_sub_cancel_left] at hl
    have hq4 : 1 ≤ (q : ℝ) ^ 4 := one_le_pow₀ hq'
    have hq40 : 0 < (q : ℝ) ^ 4 := by linarith
    have hθ : |1 / (q : ℝ) ^ 4| ≤ 1 := by
      rw [abs_of_pos (by positivity)]; exact (div_le_one hq40).mpr hq4
    have hθi : (1 / (q : ℝ) ^ 4) ^ 2 * i ≤ 1 := by
      rw [div_pow, one_pow, hsq, one_div, inv_mul_le_iff₀ hb0]; linarith
    have hx : 1 / (q : ℝ) ^ 4 * (q : ℝ) ^ 5 = q := by field_simp
    have h₁ := count_tail (n : ℝ≥0) (window_measurable n (j * b) (j * b + i)) hθ q
    have h₂ := count_tail (n : ℝ≥0) (window_measurable n (j * b) (j * b + i))
      (θ := -(1 / (q : ℝ) ^ 4)) (by rwa [abs_neg]) q
    rw [hl] at h₁ h₂
    rw [neg_sq] at h₂
    refine (measureReal_mono (s₂ := {w | (q : ℝ) ≤ 1 / (q : ℝ) ^ 4 *
      ((countIn (window n (j * b) (j * b + i)) w : ℝ) - i)} ∪ {w | (q : ℝ) ≤ -(1 / (q : ℝ) ^ 4) *
      ((countIn (window n (j * b) (j * b + i)) w : ℝ) - i)}) fun w hw => ?_).trans
      ((measureReal_union_le _ _).trans ?_)
    · simp only [mem_ofPred_eq] at hw
      rcases le_abs'.mp hw with h | h
      · right
        have := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 / (q : ℝ) ^ 4 by positivity)
        simp only [mem_ofPred_eq]; rw [mul_neg, hx] at this; linarith
      · left
        have := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 / (q : ℝ) ^ 4 by positivity)
        simp only [mem_ofPred_eq]; rwa [hx] at this
    · linarith [h₁.trans (hexp (by linarith)), h₂.trans (hexp (by linarith))]
  -- observations close to the lattice
  have t₃ (j p : ℕ) : P.real {w | (q : ℝ) ≤
      countIn (closeSet n b (j * b) (p / b) (3 * (1 / b))) w} ≤ Real.exp 12 * e := by
    have hl := closeSet_le (b := b) hn (z₀ := (j * b : ℝ)) (φ := (p / b : ℝ))
      (show (0 : ℝ) ≤ 3 * (1 / b) by positivity)
    rw [show (b : ℝ) * (2 * (3 * (1 / b))) = 6 by field_simp; norm_num] at hl
    set l := ((n : ℝ≥0) : ℝ) * uniformTime.real (closeSet n b (j * b) (p / b) (3 * (1 / b)))
    have h := count_tail (n : ℝ≥0) (closeSet_measurable n b (j * b) (p / b) (3 * (1 / b)))
      (θ := 1) (by simp) (q - l)
    refine (measureReal_mono fun w hw => ?_).trans (h.trans (hexp ?_))
    · simp only [mem_ofPred_eq] at hw ⊢; linarith
    · linarith
  have t₄ (j : ℕ) (hj : j < n / b) (p : ℕ) (hp : p < b) :=
    devEvent_tail (k := k) (b := b) hn (z₀ := (j * b : ℝ)) (φ := (p / b : ℝ)) (by positivity)
      ⟨by positivity, (div_lt_one hb0).mpr (by exact_mod_cast hp)⟩ (hfull j hj) hk hkq
      (s := q) hη hη1
  constructor
  · refine .union ?_ (.union ?_ (.union ?_ ?_))
    · exact Finset.measurableSet_biUnion _ fun j _ => measurableSet_le measurable_const
        (measurable_from_nat.comp (measurable_countIn (window_measurable _ _ _)))
    · exact Finset.measurableSet_biUnion _ fun j _ => Finset.measurableSet_biUnion _ fun i _ =>
        (measurable_countIn (window_measurable _ _ _))
          (MeasurableSet.of_discrete (s := {m : ℕ | (q : ℝ) ^ 5 ≤ |(m : ℝ) - i|}))
    · exact Finset.measurableSet_biUnion _ fun j _ => Finset.measurableSet_biUnion _ fun i _ =>
        measurableSet_le measurable_const
          (measurable_from_nat.comp (measurable_countIn (closeSet_measurable _ _ _ _ _)))
    · exact Finset.measurableSet_biUnion _ fun j hj => Finset.measurableSet_biUnion _ fun p hp =>
        (t₄ j (Finset.mem_range.mp hj) p (Finset.mem_range.mp hp)).1
  have hJ : ((n / b : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n b
  have hJ0 : (0 : ℝ) ≤ (n / b : ℕ) := by positivity
  have hn0 : (0 : ℝ) ≤ n := by positivity
  set F := Real.exp 12 * e
  have hF : 0 < F := by positivity
  have hF' : e ≤ F := le_mul_of_one_le_left he0.le hE0
  have u₁ : P.real (⋃ j ∈ Finset.range (n / b + 1),
      {w | (3 * b : ℝ) ≤ countIn (window n (j * b) (j * b + b)) w}) ≤ (n + 1) * F := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ F
      fun j _ => t₁ j).trans ?_)
    rw [Finset.card_range, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hF.le
  have u₂ := union_two (n / b) (b + 1) (P := P) t₂
  have u₃ := union_two (n / b) b (P := P) (fun j _ p _ => t₃ j p)
  have u₄ := union_two (n / b) b (P := P) (fun j hj p hp => (t₄ j hj p hp).2)
  refine (measureReal_union_le _ _).trans ((add_le_add u₁ ((measureReal_union_le _ _).trans
    (add_le_add u₂ ((measureReal_union_le _ _).trans (add_le_add u₃ u₄))))).trans ?_)
  have hc : 1 ≤ (b + 1 : ℝ) := by linarith
  have p₁ : (1 : ℝ) ≤ (b + 1) ^ 3 := one_le_pow₀ hc
  have p₂ : (b + 1 : ℝ) ≤ (b + 1) ^ 3 := le_self_pow₀ hc (by norm_num)
  have p₃ : (b : ℝ) * b ^ 2 ≤ (b + 1) ^ 3 := by nlinarith [sq_nonneg (b : ℝ)]
  have v₁ : (n + 1 : ℝ) * F ≤ (n + 1) * ((b + 1) ^ 3 * F) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hF.le p₁) (by linarith)
  have v₂ : ((n / b : ℕ) : ℝ) * (((b + 1 : ℕ) : ℝ) * (2 * F)) ≤ (n + 1) * (2 * ((b + 1) ^ 3 * F)) := by
    refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
    push_cast; linarith [mul_le_mul_of_nonneg_right p₂ hF.le]
  have v₃ : ((n / b : ℕ) : ℝ) * (b * F) ≤ (n + 1) * ((b + 1) ^ 3 * F) := by
    refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) hF.le
  have v₄ : ((n / b : ℕ) : ℝ) * (b * (2 * b ^ 2 * e)) ≤ (n + 1) * (2 * ((b + 1) ^ 3 * F)) := by
    refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
    have := mul_le_mul p₃ hF' he0.le (by positivity)
    linarith
  have hfin : 0 ≤ (n + 1 : ℝ) * ((b + 1) ^ 3 * F) := by positivity
  calc
    _ ≤ (n + 1 : ℝ) * ((b + 1) ^ 3 * F) + ((n + 1) * (2 * ((b + 1) ^ 3 * F)) +
        ((n + 1) * ((b + 1) ^ 3 * F) + (n + 1) * (2 * ((b + 1) ^ 3 * F)))) :=
      add_le_add v₁ (add_le_add v₂ (add_le_add v₃ v₄))
    _ ≤ 8 * ((n + 1 : ℝ) * ((b + 1) ^ 3 * F)) := by linarith
    _ = _ := by simp only [F]; ring

end OracleCount
