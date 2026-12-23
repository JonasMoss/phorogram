module

public import PhiFinite.IncreaseTools
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! # Points of increase are rare

The claim in (7.7) of `oracle/notes/phi-law-finite.md`. Let |μ|√(2n) ≤ 1 and a ≥ 1. A normal walk
has with probability at most K(1+a)³/log n an a-point of increase at scale n near n
(`increase_rare`).

The proof does not scan the walk as the note does. The condition `Cand` for q uses only the steps
before q: the n values before q are at most S_q + a, and since each earlier candidate q' the walk
fell below S_q' - 2a. Let E_q say that q is a candidate and the next n values are at least
S_q - 2a. The events E_q are disjoint, and an a-point of increase gives one of them (`Cand_cover`).
Let B_k be the event of a point of increase at k at the scale n/2. Given E_q, B_(q+i) has
probability at least c/(i(1+a)) by (7.8) (`near_low`). The sum over i is of order log n/(1+a), and
the mean number of k with B_k is at most K(1+a)² by (4.3). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess SharpCount.Mesh

/-! ### Candidates -/

/-- The n values before q are at most S_q + a, and the walk fell below S_q' - 2a after each earlier
candidate q' ≥ n. -/
def Cand (μ a : ℝ) (n : ℕ) (g : ℕ → ℝ) (q : ℕ) : Prop :=
  g ∈ Back μ a n q ∧ ∀ q' < q, n ≤ q' → Cand μ a n g q' →
    ∃ j, q' < j ∧ j ≤ q ∧ drift μ g j < drift μ g q' - 2*a
termination_by q

/-- The walk after q. -/
def After (A : Set (ℕ → ℝ)) (q : ℕ) : Set (ℕ → ℝ) := {g | (fun l => g (q+l)) ∈ A}

theorem mem_After_Up {μ y : ℝ} {J q : ℕ} {g : ℕ → ℝ} :
    g ∈ After (Up μ y J) q ↔ ∀ j, 1 ≤ j → j ≤ J → drift μ g q - y ≤ drift μ g (q+j) := by
  rw [After, mem_ofPred_eq, mem_Up]
  refine forall_congr' fun j => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [drift_add]
  constructor <;> intro h <;> linarith

theorem Back_sig (μ y : ℝ) {J q : ℕ} (hJ : J ≤ q) : MeasurableSet[sig (Iio q)] (Back μ y J q) := by
  have e : Back μ y J q = {g | ∀ j, (1 ≤ j ∧ j ≤ J) →
      g ∈ {g | 0 ≤ (y + drift μ g q) + -drift μ g (q-j)}} := by
    ext g
    rw [mem_Back hJ]
    simp only [mem_ofPred_eq, and_imp]
    refine forall_congr' fun j => forall_congr' fun _ => forall_congr' fun _ => ?_
    constructor <;> intro h <;> linarith
  rw [e]
  exact sig_forall fun j _ => sig_nonneg (((measurable_const_add y).comp
    (sig_drift μ fun l hl => hl)).add (measurable_neg.comp
      (sig_drift μ fun l hl => show l < q by omega)))

theorem Cand_sig (μ a : ℝ) {n : ℕ} (q : ℕ) (hq : n ≤ q) :
    MeasurableSet[sig (Iio q)] {g | Cand μ a n g q} := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    have e : {g | Cand μ a n g q} = Back μ a n q ∩ {g | ∀ q', (q' < q ∧ n ≤ q') →
        g ∈ ({g | Cand μ a n g q'} ∩ {g | ∀ j, (q' < j ∧ j ≤ q) →
          g ∈ {g | 0 ≤ drift μ g j + (2*a + -drift μ g q')}})ᶜ} := by
      ext g
      rw [mem_ofPred_eq, Cand]
      simp only [mem_inter_iff, mem_ofPred_eq, mem_compl_iff, not_and, not_forall, not_le, and_imp]
      refine and_congr_right fun _ => forall_congr' fun q' => forall_congr' fun _ =>
        forall_congr' fun _ => forall_congr' fun _ => exists_congr fun j => ?_
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by linarith⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by linarith⟩
    rw [e]
    refine MeasurableSet.inter (Back_sig μ a hq) (sig_forall fun q' h => ?_)
    refine MeasurableSet.compl (MeasurableSet.inter
      (sig_mono (Iio_subset_Iio h.1.le) _ (ih q' h.1 h.2)) (sig_forall fun j hj => ?_))
    exact sig_nonneg ((sig_drift μ fun l hl => show l < q by omega).add
      ((measurable_const_add (2*a)).comp (measurable_neg.comp
        (sig_drift μ fun l hl => show l < q by omega))))

/-- A candidate from which the walk does not fall below S_q - 2a in the next n steps. -/
def Good (μ a : ℝ) (n q : ℕ) : Set (ℕ → ℝ) := {g | Cand μ a n g q} ∩ After (Up μ (2*a) n) q

theorem Good_meas (μ a : ℝ) {n q : ℕ} (hq : n ≤ q) : MeasurableSet (Good μ a n q) :=
  (sig_le _ _ (Cand_sig μ a q hq)).inter (sig_le _ _ (shift_sig q (Up_meas μ (2*a) n)))

/-- An a-point of increase gives a good candidate. -/
theorem Cand_cover {μ a : ℝ} (ha : 0 ≤ a) {n k : ℕ} (h1 : n ≤ k) {g : ℕ → ℝ}
    (hg : IncAt μ a n g k) : ∃ q, n ≤ q ∧ q ≤ k ∧ g ∈ Good μ a n q := by
  have hB : g ∈ Back μ a n k := (mem_Back h1).mpr fun j h3 h4 =>
    (hg j (Finset.mem_Icc.mpr ⟨h3, h4⟩)).1
  have hF (j : ℕ) (h3 : 1 ≤ j) (h4 : j ≤ n) : drift μ g k - a ≤ drift μ g (k+j) :=
    (hg j (Finset.mem_Icc.mpr ⟨h3, h4⟩)).2
  by_cases hc : Cand μ a n g k
  · exact ⟨k, h1, le_rfl, hc, mem_After_Up.mpr fun j h3 h4 => by linarith [hF j h3 h4]⟩
  · rw [Cand] at hc
    push Not at hc
    obtain ⟨q, h3, h4, h5, h6⟩ := hc hB
    refine ⟨q, h4, h3.le, h5, mem_After_Up.mpr fun j h7 h8 => ?_⟩
    rcases le_or_gt (q+j) k with h | h
    · exact h6 (q+j) (by omega) h
    · have h9 := (mem_Back h1).mp hB (k-q) (by omega) (by omega)
      rw [Nat.sub_sub_self h3.le] at h9
      have h10 := hF (q+j-k) (by omega) (by omega)
      rw [Nat.add_sub_cancel' h.le] at h10
      linarith

/-- Two candidates at a distance of at most n are not both good. -/
theorem Good_disjoint {μ a : ℝ} {n q q' : ℕ} (h1 : n ≤ q') (h2 : q' < q) (h3 : q ≤ q'+n) :
    Disjoint (Good μ a n q') (Good μ a n q) := by
  rw [Set.disjoint_left]
  rintro g ⟨h4, h5⟩ ⟨h6, _⟩
  rw [mem_ofPred_eq, Cand] at h6
  obtain ⟨j, h7, h8, h9⟩ := h6.2 q' h2 h1 h4
  have h10 := mem_After_Up.mp h5 (j-q') (by omega) (by omega)
  rw [Nat.add_sub_cancel' h7.le] at h10
  linarith

/-! ### Points of increase at half the scale -/

/-- An a-point of increase at k at the scale m. -/
def Near (μ a : ℝ) (m k : ℕ) : Set (ℕ → ℝ) := Back μ a m k ∩ After (Up μ a m) k

theorem past_future {A B : Set (ℕ → ℝ)} {q : ℕ} (hA : MeasurableSet[sig (Iio q)] A)
    (hB : MeasurableSet B) :
    gaussLaw.real (A ∩ After B q) = gaussLaw.real A*gaussLaw.real B := by
  have h : Disjoint (Iio q) (Ici q) := Set.disjoint_left.mpr fun l h1 h2 =>
    absurd (show l < q from h1) (not_lt.mpr h2)
  rw [After, sig_indep h hA (shift_sig q hB), comp_prob (add_right_injective q) hB]

theorem Near_prob (μ a : ℝ) {m k : ℕ} (h : m ≤ k) :
    gaussLaw.real (Near μ a m k) = gaussLaw.real (Up μ a m)^2 := by
  rw [Near, past_future (Back_sig μ a h) (Up_meas μ a m), Back_prob, sq]

theorem Near_meas (μ a : ℝ) (m k : ℕ) : MeasurableSet (Near μ a m k) :=
  (Back_meas μ a m k).inter (sig_le _ _ (shift_sig k (Up_meas μ a m)))

/-- After a candidate q the walk stays between S_q and S_(q+i) for i steps and then above
S_(q+i). -/
def Rise (μ : ℝ) (n i : ℕ) : Set (ℕ → ℝ) := (Up μ 0 i ∩ Back μ 0 i i) ∩ After (Up μ 0 n) i

theorem Rise_meas (μ : ℝ) (n i : ℕ) : MeasurableSet (Rise μ n i) :=
  ((Up_meas μ 0 i).inter (Back_meas μ 0 i i)).inter (sig_le _ _ (shift_sig i (Up_meas μ 0 n)))

theorem Rise_prob (μ : ℝ) (n i : ℕ) : gaussLaw.real (Rise μ n i) =
    gaussLaw.real (Up μ 0 i ∩ Back μ 0 i i)*gaussLaw.real (Up μ 0 n) :=
  past_future (MeasurableSet.inter (Up_sig μ 0 fun _ hl => hl) (Back_sig μ 0 le_rfl))
    (Up_meas μ 0 n)

theorem Rise_sub {μ a : ℝ} (ha : 0 ≤ a) {m n q i : ℕ} (hm : m ≤ n) (hq : n ≤ q) (hi : 1 ≤ i) :
    {g | Cand μ a n g q} ∩ After (Rise μ n i) q ⊆ Good μ a n q ∩ Near μ a m (q+i) := by
  rintro g ⟨h1, ⟨h2, h3⟩, h4⟩
  have h1' := h1
  rw [mem_ofPred_eq, Cand] at h1'
  have hB := (mem_Back hq).mp h1'.1
  -- the walk after q
  have hU (j : ℕ) (h5 : 1 ≤ j) (h6 : j ≤ i) : drift μ g q ≤ drift μ g (q+j) := by
    rw [drift_add]; linarith [mem_Up.mp h2 j h5 h6]
  have hE (j : ℕ) (h5 : 1 ≤ j) (h6 : j ≤ i) : drift μ g (q+(i-j)) ≤ drift μ g (q+i) := by
    rw [drift_add, drift_add]; linarith [(mem_Back le_rfl).mp h3 j h5 h6]
  have hL (j : ℕ) (h5 : 1 ≤ j) (h6 : j ≤ n) : drift μ g (q+i) ≤ drift μ g (q+i+j) := by
    rw [add_assoc, drift_add, drift_add]; linarith [mem_After_Up.mp h4 j h5 h6]
  have hi' := hU i hi le_rfl
  refine ⟨⟨h1, mem_After_Up.mpr fun j h5 h6 => ?_⟩, (mem_Back (by omega)).mpr fun j h5 h6 => ?_,
    mem_After_Up.mpr fun j h5 h6 => ?_⟩
  · rcases le_or_gt j i with h | h
    · linarith [hU j h5 h]
    · have h7 := hL (j-i) (by omega) (by omega)
      rw [show q+i+(j-i) = q+j by omega] at h7
      linarith
  · rcases le_or_gt j i with h | h
    · have h7 := hE j h5 h
      rw [show q+(i-j) = q+i-j by omega] at h7
      linarith
    · have h7 := hB (j-i) (by omega) (by omega)
      rw [show q-(j-i) = q+i-j by omega] at h7
      linarith
  · linarith [hL j h5 (h6.trans hm)]

/-- After a good candidate q there is a point of increase at q+i with probability at least
c/(i(1+a)). -/
theorem near_low : ∃ c : ℝ, 0 < c ∧ ∀ (n m q i : ℕ) (μ a : ℝ), m ≤ n → n ≤ q → 1 ≤ i → i ≤ n →
    |μ| * √n ≤ 1 → 0 ≤ a →
    c/(1+a)*gaussLaw.real (Good μ a n q)*(1/i) ≤
      gaussLaw.real (Good μ a n q ∩ Near μ a m (q+i)) := by
  obtain ⟨c₁, hc₁, h₁⟩ := between_low
  obtain ⟨c₂, hc₂, h₂⟩ := up_low
  obtain ⟨K, hK, h₃⟩ := stay_side
  refine ⟨c₁*c₂/(2*K), by positivity, fun n m q i μ a hm hq hi hin hμ ha => ?_⟩
  have hn : 1 ≤ n := hi.trans hin
  have hr : 0 < √(n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hμi : |μ| * √i ≤ 1 := (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast hin)) (abs_nonneg μ)).trans hμ
  have hC := Cand_sig μ a (n := n) q hq
  refine le_trans ?_ (measureReal_mono (Rise_sub ha hm hq hi))
  rw [past_future hC (Rise_meas μ n i), Rise_prob, Good, past_future hC (Up_meas μ (2*a) n)]
  set P := gaussLaw.real {g | Cand μ a n g q}
  have hP : 0 ≤ P := measureReal_nonneg
  have h4 : gaussLaw.real (Up μ (2*a) n) ≤ K*(1+2*a)/√n := h₃ n μ (2*a) hn hμ (by linarith)
  calc c₁*c₂/(2*K)/(1+a)*(P*gaussLaw.real (Up μ (2*a) n))*(1/i) ≤
        c₁*c₂/(2*K)/(1+a)*(P*(K*(2*(1+a))/√n))*(1/i) := by
        gcongr
        refine h4.trans ?_
        gcongr
        linarith
    _ = P*(c₁/i*(c₂/√n)) := by field_simp
    _ ≤ _ := by
        gcongr
        exacts [h₁ i μ hi hμi, h₂ n μ hn hμ]

/-! ### The claim -/

theorem harm_low {n : ℕ} (hn : 16 ≤ n) :
    Real.log n/2 ≤ ∑ i ∈ Finset.Icc 1 (n/4), (1:ℝ)/i := by
  have hn' : (16:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ((harmonic (n/4) : ℚ) : ℝ) = ∑ i ∈ Finset.Icc 1 (n/4), (1:ℝ)/i := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp only [one_div]
  rw [← h1]
  refine le_trans ?_ (log_add_one_le_harmonic (n/4))
  have h2 : (n:ℝ)/4 ≤ (n/4 : ℕ) + 1 := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : n ≤ (n/4+1)*4)
  rw [← Real.log_sqrt (by linarith)]
  refine Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) ?_
  push_cast at h2 ⊢
  refine le_trans ?_ h2
  rw [Real.sqrt_le_iff]
  constructor <;> nlinarith

/-- **The claim in (7.7).** -/
theorem increase_rare : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (μ a : ℝ), 2 ≤ n → |μ| * √(2 * n) ≤ 1 → 1 ≤ a →
    gaussLaw.real {g | ∃ k, n ≤ k ∧ 4 * (k - n) < n ∧ IncAt μ a n g k} ≤
      K * (1 + a)^3 / Real.log n := by
  obtain ⟨c, hc, hlow⟩ := near_low
  obtain ⟨K, hK, hside⟩ := stay_side
  have h16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  refine ⟨6*K^2/c + Real.log 16, by positivity, fun n μ a hn hμ ha => ?_⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have ha1 : 0 < 1+a := by linarith
  rcases Nat.lt_or_ge n 16 with h | h
  · refine measureReal_le_one.trans ?_
    rw [le_div_iff₀ hlog, one_mul]
    have h1 : Real.log n ≤ Real.log 16 :=
      Real.log_le_log (by linarith) (by exact_mod_cast h.le)
    calc Real.log n ≤ (6*K^2/c + Real.log 16)*1 := by
          rw [mul_one]; exact h1.trans (le_add_of_nonneg_left (by positivity))
      _ ≤ _ := by gcongr; exact one_le_pow₀ (by linarith)
  have hμn : |μ| * √n ≤ 1 := (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by linarith)) (abs_nonneg μ)).trans hμ
  let m := n/2
  have hm : m ≤ n := Nat.div_le_self n 2
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  have hμm : |μ| * √m ≤ 1 := (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast hm)) (abs_nonneg μ)).trans hμn
  let Q := (Finset.Ico n (2*n)).filter fun k => 4*(k-n) < n
  have hQ {q : ℕ} (hq : q ∈ Q) : n ≤ q ∧ 4*(q-n) < n := by
    have h1 := Finset.mem_filter.mp hq
    exact ⟨(Finset.mem_Ico.mp h1.1).1, h1.2⟩
  let p (q : ℕ) : ℝ := gaussLaw.real (Good μ a n q)
  -- a point of increase gives a good candidate
  have h1 : gaussLaw.real {g | ∃ k, n ≤ k ∧ 4 * (k - n) < n ∧ IncAt μ a n g k} ≤
      ∑ q ∈ Q, p q := by
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le Q (Good μ a n))
    rintro g ⟨k, h2, h3, h4⟩
    obtain ⟨q, h5, h6, h7⟩ := Cand_cover (by linarith) h2 h4
    refine mem_iUnion₂.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ?_, ?_⟩, h7⟩ <;> omega
  -- the number of points at half the scale
  have h2 : ∑ k ∈ Finset.Ico n (2*n), gaussLaw.real (Near μ a m k) ≤ 3*K^2*(1+a)^2 := by
    have h3 : gaussLaw.real (Up μ a m) ≤ K*(1+a)/√m := hside m μ a hm1 hμm (by linarith)
    have h4 : (n:ℝ) ≤ 3*m := by exact_mod_cast (by omega : n ≤ 3*m)
    calc _ ≤ ∑ k ∈ Finset.Ico n (2*n), (K*(1+a)/√m)^2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Near_prob μ a (hm.trans (Finset.mem_Ico.mp hk).1)]
          gcongr
      _ = n*((K*(1+a))^2/m) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, div_pow, Real.sq_sqrt hm0.le]
          congr 2; omega
      _ ≤ 3*m*((K*(1+a))^2/m) := by gcongr
      _ = _ := by field_simp
  have h3 (k : ℕ) : ∑ q ∈ Q, gaussLaw.real (Good μ a n q ∩ Near μ a m k) ≤
      gaussLaw.real (Near μ a m k) := by
    rw [← measureReal_biUnion_finset]
    · exact measureReal_mono (iUnion₂_subset fun q _ => inter_subset_right)
    · intro q hq q' hq' hne
      have h4 := hQ (Finset.mem_coe.mp hq)
      have h5 := hQ (Finset.mem_coe.mp hq')
      refine Disjoint.mono inter_subset_left inter_subset_left ?_
      rcases lt_or_gt_of_ne hne with h6 | h6
      · exact Good_disjoint h4.1 h6 (by omega)
      · exact (Good_disjoint h5.1 h6 (by omega)).symm
    · exact fun q hq => (Good_meas μ a (hQ hq).1).inter (Near_meas μ a m k)
  -- the points after a good candidate
  have h4 (q : ℕ) (hq : q ∈ Q) : c/(1+a)*p q*(Real.log n/2) ≤
      ∑ k ∈ Finset.Ico n (2*n), gaussLaw.real (Good μ a n q ∩ Near μ a m k) := by
    have h5 := hQ hq
    have hp : 0 ≤ p q := measureReal_nonneg
    calc _ ≤ c/(1+a)*p q*∑ i ∈ Finset.Icc 1 (n/4), (1:ℝ)/i := by gcongr; exact harm_low h
      _ ≤ ∑ i ∈ Finset.Icc 1 (n/4), gaussLaw.real (Good μ a n q ∩ Near μ a m (q+i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi => ?_
          have h6 := Finset.mem_Icc.mp hi
          exact hlow n m q i μ a hm h5.1 h6.1 (by omega) hμn (by linarith)
      _ = ∑ k ∈ (Finset.Icc 1 (n/4)).image (q + ·),
            gaussLaw.real (Good μ a n q ∩ Near μ a m k) :=
          (Finset.sum_image (f := fun k => gaussLaw.real (Good μ a n q ∩ Near μ a m k))
            fun i _ j _ hij => Nat.add_left_cancel hij).symm
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
            fun _ _ _ => measureReal_nonneg
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
          have h6 := Finset.mem_Icc.mp hi
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have h5 : c/(1+a)*(Real.log n/2)*∑ q ∈ Q, p q ≤ 3*K^2*(1+a)^2 := by
    calc _ = ∑ q ∈ Q, c/(1+a)*p q*(Real.log n/2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
      _ ≤ ∑ q ∈ Q, ∑ k ∈ Finset.Ico n (2*n), gaussLaw.real (Good μ a n q ∩ Near μ a m k) :=
          Finset.sum_le_sum h4
      _ ≤ _ := by
          rw [Finset.sum_comm]
          exact (Finset.sum_le_sum fun k _ => h3 k).trans h2
  refine h1.trans ?_
  have h6 : 0 < c/(1+a)*(Real.log n/2) := by positivity
  rw [mul_comm, ← le_div_iff₀ h6] at h5
  refine h5.trans ?_
  calc 3*K^2*(1+a)^2/(c/(1+a)*(Real.log n/2)) = 6*K^2/c*(1+a)^3/Real.log n := by
        field_simp; ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right h16

end OracleCount.PhiFinite
