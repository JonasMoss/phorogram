module

public import TameBins.NearLaw
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-!
# Independent windows

Given which observations are in which window, the observations of different windows are independent.
So a sum of bounded functions of the observations in disjoint windows satisfies Hoeffding's
inequality, with the conditional means given the numbers of observations (`window_hoeffding`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount

variable {f : ℝ → ℝ} {n K : ℕ} {u w q : Fin K → ℝ} {φ γ : Fin K → ℝ → ℝ}

/-- The law of one observation, given that it is in the set `B`. -/
def given (ν : Measure ℝ) (B : Set ℝ) : Measure ℝ := (ν B)⁻¹ • ν.restrict B

theorem given_prob {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : Set ℝ} (h : ν B ≠ 0) :
    IsProbabilityMeasure (given ν B) := ⟨by
  rw [given, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩

/-- A product law on a product set. -/
theorem restrict_pi {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : Fin n → Set ℝ}
    (h : ∀ j, ν (B j) ≠ 0) : (OracleCount.sampleLaw n ν).restrict (univ.pi B) =
      (∏ j, ν (B j)) • Measure.pi fun j => given ν (B j) := by
  have := fun j => given_prob (h j)
  rw [OracleCount.sampleLaw, Measure.restrict_pi_pi]
  refine Measure.pi_eq fun s hs => ?_
  rw [smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [given, smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (h j)
    (measure_ne_top _ _), one_mul]

/-- The observations with index in `A` are iid with the conditional density. -/
theorem sub_given {u w q : ℝ} {φ γ : ℝ → ℝ} (hP : OracleCount.Piece f u w q φ γ) (hf : Density f)
    {B : Fin n → Set ℝ} (h : ∀ j, tailLaw f (B j) ≠ 0) {A : Finset (Fin n)}
    (hA : ∀ j ∈ A, B j = Ico u (u + w)) :
    (Measure.pi fun j => given (tailLaw f) (B j)).map (sub u w A) = iidLaw (densLaw φ) A.card := by
  have := hf.tail
  have := hP.dens.prob
  have := fun j => given_prob (h j)
  have hm : Measurable fun x : ℝ => (x - u) / w := by fun_prop
  set e := A.orderEmbOfFin rfl
  have hq : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hP.hq).ne'
  have h0 : tailLaw f (Ico u (u + w)) = ENNReal.ofReal q := by
    simpa using hP.law (t := univ) .univ
  refine (Measure.pi_eq fun t ht => ?_).symm
  classical
  have h1 : sub u w A ⁻¹' univ.pi t =
      univ.pi fun j => {x | ∀ k, e k = j → (x - u) / w ∈ t k} := by
    ext X
    simp only [mem_preimage, mem_univ_pi, mem_ofPred_eq]
    exact ⟨fun h j k hk => hk ▸ h k, fun h k => h _ k rfl⟩
  rw [Measure.map_apply (sub_meas u w A) (.univ_pi ht), h1, Measure.pi_pi,
    ← Finset.prod_mul_prod_compl A, Finset.prod_eq_one (s := Aᶜ) fun j hj => ?_, mul_one]
  · have hre (H : Fin n → ℝ≥0∞) : ∏ i ∈ A, H i = ∏ j, H (e j) := by
      conv_lhs => rw [← Finset.map_orderEmbOfFin_univ A rfl]
      rw [Finset.prod_map]; rfl
    rw [hre]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h2 : {x | ∀ k', e k' = e k → (x - u) / w ∈ t k'} = (fun x => (x - u) / w) ⁻¹' t k := by
      ext x
      exact ⟨fun h => h k rfl, fun h k' hk => by rwa [e.injective hk]⟩
    rw [h2, given, smul_apply, Measure.restrict_apply (hm (ht k)),
      hA _ (A.orderEmbOfFin_mem rfl k), inter_comm, hP.law (ht k), h0, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel hq ENNReal.ofReal_ne_top, one_mul]
  · have h2 : {x : ℝ | ∀ k, e k = j → (x - u) / w ∈ t k} = univ := by
      refine eq_univ_of_forall fun x k hk => ?_
      exact (Finset.mem_compl.1 hj (hk ▸ A.orderEmbOfFin_mem rfl k)).elim
    rw [h2, measure_univ]

/-- A point with zeros at the other places. -/
def fill {A : Finset (Fin n)} (y : A → ℝ) (j : Fin n) : ℝ := if h : j ∈ A then y ⟨j, h⟩ else 0

theorem fill_measurable (A : Finset (Fin n)) : Measurable (fill (A := A)) := by
  refine measurable_pi_iff.2 fun j => ?_
  unfold fill
  split_ifs with h
  exacts [measurable_pi_apply _, measurable_const]

theorem sub_fill {u w : ℝ} {A A' : Finset (Fin n)} (h : A ⊆ A') (X : Fin n → ℝ) :
    sub u w A (fill fun j : A' => X j) = sub u w A X := by
  funext k
  have h1 : A.orderEmbOfFin rfl k ∈ A' := h (A.orderEmbOfFin_mem rfl k)
  simp only [sub, fill, h1, dite_true]

/-- **Hoeffding's inequality** for functions of the observations in different windows. -/
theorem sub_gauss {P : Fin n → Measure ℝ} [∀ j, IsProbabilityMeasure (P j)]
    {A : Fin K → Finset (Fin n)} (hA : Pairwise fun i j => Disjoint (A i) (A j))
    {V : ∀ i : Fin K, (Fin (A i).card → ℝ) → ℝ} (hV : ∀ i, Measurable (V i)) {b : ℝ≥0}
    (hb : ∀ i y, V i y ∈ Icc (0 : ℝ) b) (s : Finset (Fin K)) :
    HasSubgaussianMGF (fun X => ∑ i ∈ s, (V i (sub (u i) (w i) (A i) X) -
      ∫ X, V i (sub (u i) (w i) (A i) X) ∂Measure.pi P)) (s.card * (b / 2) ^ 2)
        (Measure.pi P) := by
  classical
  have hc : iIndepFun (fun (j : Fin n) (X : Fin n → ℝ) => X j) (Measure.pi P) :=
    iIndepFun_pi (X := fun _ x => x) fun j => aemeasurable_id
  have hm : ∀ i, Measurable fun X : Fin n → ℝ => V i (sub (u i) (w i) (A i) X) -
      ∫ X, V i (sub (u i) (w i) (A i) X) ∂Measure.pi P := fun i =>
    ((hV i).comp (sub_meas _ _ _)).sub_const _
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have h1 : HasSubgaussianMGF (fun X => V k (sub (u k) (w k) (A k) X) -
        ∫ X, V k (sub (u k) (w k) (A k) X) ∂Measure.pi P) ((b / 2) ^ 2) (Measure.pi P) := by
      have h2 := hasSubgaussianMGF_of_mem_Icc (μ := Measure.pi P)
        ((hV k).comp (sub_meas (u k) (w k) (A k))).aemeasurable (.of_forall fun X => hb k _)
      simpa using h2
    have h3 : Disjoint (A k) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2
      fun i hi => hA fun h => hk (h ▸ hi)
    have h4 := (hc.indepFun_finset _ _ h3 fun j => measurable_pi_apply j).comp
      ((hm k).comp (fill_measurable _))
      ((Finset.measurable_sum s fun i _ => hm i).comp (fill_measurable _))
    have h5 := h1.add_of_indepFun ih (h4.congr (.of_forall fun X => ?_) (.of_forall fun X => ?_))
    · simp only [Finset.sum_insert hk, Finset.card_insert_of_notMem hk]
      convert h5 using 1
      push_cast; ring
    · simp only [Function.comp]
      rw [sub_fill subset_rfl X]
    · simp only [Function.comp]
      exact Finset.sum_congr rfl fun i hi => by rw [sub_fill (Finset.subset_biUnion_of_mem A hi) X]

/-- The samples with given sets of indices in the windows. -/
theorem slices_eq (S : Fin K → Set ℝ) (A : Fin K → Finset (Fin n)) :
    {X : Fin n → ℝ | ∀ i, inside X (S i) = A i} = univ.pi fun j => {x | ∀ i, x ∈ S i ↔ j ∈ A i} := by
  ext X
  simp only [mem_ofPred_eq, Finset.ext_iff, mem_inside, mem_univ_pi]
  exact forall_comm

/-- **Independent windows, given the numbers of observations**, with measurable functions. -/
theorem window_measurable (hf : Density f)
    (hP : ∀ i, OracleCount.Piece f (u i) (w i) (q i) (φ i) (γ i))
    (hd : Pairwise fun i j => Disjoint (Ico (u i) (u i + w i)) (Ico (u j) (u j + w j)))
    {V : Fin K → ∀ k, (Fin k → ℝ) → ℝ} (hV : ∀ i k, Measurable (V i k)) {b : ℝ≥0}
    (hb : ∀ i k y, V i k y ∈ Icc (0 : ℝ) b) {m : Fin K → ℕ → ℝ}
    (hm : ∀ i k, (∫ y, V i k y ∂iidLaw (densLaw (φ i)) k) ≤ m i k) {t : ℝ} (ht : 0 ≤ t) :
    (OracleCount.sampleLaw n (tailLaw f)).real {X |
      ∑ i, m i (tally X (Ico (u i) (u i + w i))) + t ≤
        ∑ i, V i _ (sub (u i) (w i) (inside X (Ico (u i) (u i + w i))) X)} ≤
          Real.exp (-t ^ 2 / (2 * (K * (b / 2) ^ 2 : ℝ≥0))) := by
  classical
  have := hf.tail
  set ν := tailLaw f
  set μ := OracleCount.sampleLaw n ν
  let S (i : Fin K) : Set ℝ := Ico (u i) (u i + w i)
  have hSm : ∀ i, MeasurableSet (S i) := fun i => measurableSet_Ico
  set E := {X : Fin n → ℝ | ∑ i, m i (tally X (S i)) + t ≤
    ∑ i, V i _ (sub (u i) (w i) (inside X (S i)) X)}
  let T (A : Fin K → Finset (Fin n)) := {X : Fin n → ℝ | ∀ i, inside X (S i) = A i}
  set e := Real.exp (-t ^ 2 / (2 * (K * (b / 2) ^ 2 : ℝ≥0)))
  have hBm : ∀ (A : Fin K → Finset (Fin n)) (j : Fin n),
      MeasurableSet {x | ∀ i, x ∈ S i ↔ j ∈ A i} := fun A j => by
    rw [show {x | ∀ i, x ∈ S i ↔ j ∈ A i} = ⋂ i, {x | x ∈ S i ↔ j ∈ A i} by ext; simp]
    refine .iInter fun i => ?_
    by_cases h : j ∈ A i
    · simpa [h] using hSm i
    · rw [show {x | x ∈ S i ↔ j ∈ A i} = (S i)ᶜ by ext; simp [h]]
      exact (hSm i).compl
  have hTm : ∀ A, MeasurableSet (T A) := fun A => by
    rw [show T A = _ from slices_eq S A]; exact .univ_pi fun j => hBm A j
  have key : ∀ A, μ.real (E ∩ T A) ≤ e * μ.real (T A) := fun A => by
    by_cases h0 : μ (T A) = 0
    · have h1 : μ (E ∩ T A) = 0 := measure_mono_null inter_subset_right h0
      simp [measureReal_def, h0, h1]
    obtain ⟨X₀, hX₀⟩ := nonempty_of_measure_ne_zero h0
    have hA : Pairwise fun i j => Disjoint (A i) (A j) := fun i j hij => by
      refine Finset.disjoint_left.2 fun k hk hk' => ?_
      rw [← hX₀ i, mem_inside] at hk
      rw [← hX₀ j, mem_inside] at hk'
      exact disjoint_left.1 (hd hij) hk hk'
    have hB : ∀ j, ν {x | ∀ i, x ∈ S i ↔ j ∈ A i} ≠ 0 := fun j h1 => h0 (by
      rw [show T A = _ from slices_eq S A]
      change (Measure.pi fun _ => ν) _ = 0
      rw [Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ j) h1)
    have hBS : ∀ i, ∀ j ∈ A i, {x | ∀ i, x ∈ S i ↔ j ∈ A i} = Ico (u i) (u i + w i) := by
      refine fun i j hj => ext fun x => ⟨fun h => (h i).2 hj, fun h i' => ?_⟩
      by_cases h1 : i' = i
      · subst h1; exact iff_of_true h hj
      · exact iff_of_false (fun h2 => disjoint_left.1 (hd h1) h2 h) fun h2 =>
          Finset.disjoint_left.1 (hA h1) h2 hj
    have := fun j => given_prob (hB j)
    set Q := Measure.pi fun j => given ν {x | ∀ i, x ∈ S i ↔ j ∈ A i}
    have h1 : μ.restrict (T A) = μ (T A) • Q := by
      rw [show T A = _ from slices_eq S A, restrict_pi hB]
      congr 1
      exact (Measure.pi_pi _ _).symm
    have hmean : ∀ i, (∫ X, V i _ (sub (u i) (w i) (A i) X) ∂Q) ≤ m i (A i).card := fun i => by
      have h2 := integral_map (μ := Q) (sub_meas (u i) (w i) (A i)).aemeasurable
        (hV i (A i).card).aestronglyMeasurable
      rw [sub_given (hP i) hf hB (hBS i)] at h2
      rw [← h2]; exact hm i _
    have h3 := (sub_gauss (P := fun j => given ν {x | ∀ i, x ∈ S i ↔ j ∈ A i}) (u := u) (w := w) hA
      (V := fun i => V i (A i).card) (fun i => hV i _) (b := b) (fun i y => hb i _ y)
        Finset.univ).measure_ge_le ht
    rw [Finset.card_univ, Fintype.card_fin] at h3
    set E' := {X : Fin n → ℝ | t ≤ ∑ i, (V i (A i).card (sub (u i) (w i) (A i) X) -
      ∫ X, V i (A i).card (sub (u i) (w i) (A i) X) ∂Q)}
    have h4 : E ∩ T A ⊆ E' ∩ T A := by
      rintro X ⟨hX, hXA⟩
      refine ⟨?_, hXA⟩
      have hX : ∑ i, m i (inside X (S i)).card + t ≤
        ∑ i, V i _ (sub (u i) (w i) (inside X (S i)) X) := hX
      have h7 : ∀ i, m i (inside X (S i)).card = m i (A i).card := fun i => by rw [hXA i]
      have h8 : ∀ i, V i _ (sub (u i) (w i) (inside X (S i)) X) =
        V i _ (sub (u i) (w i) (A i) X) := fun i => by rw [hXA i]
      simp only [h7, h8] at hX
      change t ≤ _
      rw [Finset.sum_sub_distrib]
      linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hmean i]
    have h5 : μ.real (E' ∩ T A) = μ.real (T A) * Q.real E' := by
      rw [measureReal_def, ← Measure.restrict_apply' (hTm A), h1, smul_apply, smul_eq_mul,
        ENNReal.toReal_mul]; rfl
    refine (measureReal_mono h4 (measure_ne_top _ _)).trans ?_
    rw [h5, mul_comm]
    exact mul_le_mul_of_nonneg_right h3 measureReal_nonneg
  have hcov : E ⊆ ⋃ A, E ∩ T A := fun X hX => mem_iUnion.2 ⟨fun i => inside X (S i), hX, fun _ => rfl⟩
  have hTd : Pairwise fun A A' => Disjoint (T A) (T A') := fun A A' h => disjoint_left.2
    fun X h1 h2 => h (funext fun i => (h1 i).symm.trans (h2 i))
  have hsum : ∑ A, μ.real (T A) ≤ 1 := by
    rw [← measureReal_iUnion_fintype hTd hTm]
    exact measureReal_le_one
  refine (measureReal_mono hcov (measure_ne_top _ _)).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun A _ => key A).trans ?_))
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hsum

/-- **Independent windows, given the numbers of observations.** -/
theorem window_hoeffding (hf : Density f)
    (hP : ∀ i, OracleCount.Piece f (u i) (w i) (q i) (φ i) (γ i))
    (hd : Pairwise fun i j => Disjoint (Ico (u i) (u i + w i)) (Ico (u j) (u j + w j)))
    {V : Fin K → ∀ k, (Fin k → ℝ) → ℝ}
    (hV : ∀ i k, AEStronglyMeasurable (V i k) (iidLaw (densLaw (φ i)) k)) {b : ℝ≥0}
    (hb : ∀ i k, ∀ᵐ y ∂iidLaw (densLaw (φ i)) k, V i k y ∈ Icc (0 : ℝ) b) {m : Fin K → ℕ → ℝ}
    (hm : ∀ i k, (∫ y, V i k y ∂iidLaw (densLaw (φ i)) k) ≤ m i k) {t : ℝ} (ht : 0 ≤ t) :
    (OracleCount.sampleLaw n (tailLaw f)).real {X |
      ∑ i, m i (tally X (Ico (u i) (u i + w i))) + t ≤
        ∑ i, V i _ (sub (u i) (w i) (inside X (Ico (u i) (u i + w i))) X)} ≤
          Real.exp (-t ^ 2 / (2 * (K * (b / 2) ^ 2 : ℝ≥0))) := by
  have := hf.tail
  let V' (i : Fin K) (k : ℕ) (y : Fin k → ℝ) : ℝ := max 0 (min ((hV i k).mk _ y) b)
  have h1 : ∀ i k, ∀ᵐ y ∂iidLaw (densLaw (φ i)) k, V i k y = V' i k y := fun i k => by
    filter_upwards [(hV i k).ae_eq_mk, hb i k] with y h2 h3
    simp only [V']
    rw [← h2, min_eq_left h3.2, max_eq_right h3.1]
  have h2 := window_measurable (n := n) hf hP hd (V := V') (fun i k => measurable_const.max
    ((hV i k).stronglyMeasurable_mk.measurable.min measurable_const)) (b := b)
    (fun i k y => ⟨le_max_left _ _, max_le b.2 (min_le_right _ _)⟩) (m := m)
    (fun i k => (integral_congr_ae (h1 i k)).symm.trans_le (hm i k)) ht
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) h2
  filter_upwards [ae_all_iff.2 fun i => sub_ae (n := n) (hP i) hf (h1 i)] with X hX h3
  have h3 : _ ≤ _ := h3
  simp only [hX] at h3
  exact h3

end TameBins.Sure
