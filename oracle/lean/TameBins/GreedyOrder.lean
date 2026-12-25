module

public import TameBins.GreedyPoints

/-!
# The observations in `(0, T]` are ordered with the uniform volume

If the gaps are independent and exponential, then the event that there are `n` observations in
`(0, T]`, at the places `x 0 < … < x (n - 1)`, has the density `e^(-T)`. Given these, the process
after `T` starts afresh.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Greedy

variable {s T : ℝ} {n : ℕ} {w : ℕ → ℝ}

/-- With a start at `s`, the first `n` observations are at most `T`, and the next one is not. -/
def Chain (s T : ℝ) (n : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ i < n, s + time w (i + 1) ≤ T) ∧ T < s + time w (n + 1)

/-- The increasing sequences of `n` places in `(s, T]`. -/
def Ord (s T : ℝ) (n : ℕ) : Set (Fin n → ℝ) := {x | StrictMono x ∧ ∀ i, x i ∈ Ioc s T}

/-- The gaps, with a start at `s`, of the observations `x` up to `T`, followed by a process with the
gaps `w` that starts at `T`. -/
def join : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → (ℕ → ℝ) → ℕ → ℝ
  | 0, s, T, _, w => push (T - s + w 0) (drop 1 w)
  | n + 1, s, T, x, w => push (x 0 - s) (join n (x 0) T (fun i => x i.succ) w)

theorem chain_push {x : ℝ} :
    Chain s T (n + 1) (push x w) ↔ s + x ≤ T ∧ Chain (s + x) T n w := by
  unfold Chain
  simp only [time_push]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa using h1 0 (by omega), fun i hi => by linarith [h1 (i + 1) (by omega)],
      by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun i hi => ?_, by linarith⟩
    cases i with
    | zero => simpa using h0
    | succ i => linarith [h1 i (by omega)]

theorem measurableSet_chain (s T : ℝ) (n : ℕ) : MeasurableSet {w | Chain s T n w} := by
  simp only [Chain, ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun i => .iInter fun _ =>
    measurableSet_le ((measurable_time _).const_add _) measurable_const).inter
    (measurableSet_lt measurable_const ((measurable_time _).const_add _))

theorem measurableSet_ord (T : ℝ) (n : ℕ) :
    MeasurableSet {p : ℝ × (Fin n → ℝ) | p.2 ∈ Ord p.1 T n} := by
  have hc : ∀ i, Measurable fun p : ℝ × (Fin n → ℝ) => p.2 i := fun i => by fun_prop
  have h1 : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ i j, i < j → p.2 i < p.2 j} := by
    simp only [ofPred_forall]
    exact .iInter fun i => .iInter fun j => .iInter fun _ => measurableSet_lt (hc i) (hc j)
  have h2 : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ i, p.1 < p.2 i ∧ p.2 i ≤ T} := by
    simp only [ofPred_forall]
    exact .iInter fun i => (measurableSet_lt measurable_fst (hc i)).inter
      (measurableSet_le (hc i) measurable_const)
  exact h1.inter h2

theorem measurable_join (T : ℝ) (n : ℕ) :
    Measurable fun p : ℝ × (Fin n → ℝ) × (ℕ → ℝ) => join n p.1 T p.2.1 p.2.2 := by
  induction n with
  | zero =>
    simp only [join]
    exact (by fun_prop : Measurable fun p : ℝ × (Fin 0 → ℝ) × (ℕ → ℝ) => T - p.1 + p.2.2 0).push
      (by fun_prop)
  | succ n ih =>
    simp only [join]
    refine (by fun_prop : Measurable fun p : ℝ × (Fin (n + 1) → ℝ) × (ℕ → ℝ) =>
      p.2.1 0 - p.1).push ?_
    have h : Measurable fun p : ℝ × (Fin (n + 1) → ℝ) × (ℕ → ℝ) =>
      (p.2.1 0, (fun i : Fin n => p.2.1 i.succ), p.2.2) := by fun_prop
    exact ih.comp h

theorem cons_mem_ord {y : ℝ} {x : Fin n → ℝ} :
    (Fin.cons y x : Fin (n + 1) → ℝ) ∈ Ord s T (n + 1) ↔ y ∈ Ioc s T ∧ x ∈ Ord y T n := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h2 0, fun i j hij => ?_, fun i => ⟨?_, ?_⟩⟩
    · simpa using h1 (Fin.succ_lt_succ_iff.2 hij)
    · simpa using h1 (Fin.succ_pos i)
    · simpa using (h2 i.succ).2
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · induction j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero i)
      | succ j =>
        induction i using Fin.cases with
        | zero => simpa using (h2 j).1
        | succ i => simpa using h1 (Fin.succ_lt_succ_iff.1 hij)
    · induction i using Fin.cases with
      | zero => simpa using h0
      | succ i => simpa using ⟨h0.1.trans (h2 i).1, (h2 i).2⟩

theorem lintegral_cons {H : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H x = ∫⁻ y, ∫⁻ x : Fin n → ℝ, H (Fin.cons y x) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  rw [← h.lintegral_comp hH]
  have hm : Measurable fun p : ℝ × (Fin n → ℝ) =>
      H ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p) :=
    hH.comp (MeasurableEquiv.measurable _)
  refine (lintegral_prod _ hm.aemeasurable).trans ?_
  refine lintegral_congr fun y => lintegral_congr fun x => ?_
  congr 1
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

/-- The mean of `h` if the observations in `(s, T]` are `x` and the process goes on after `T`. -/
def fresh (h : (ℕ → ℝ) → ℝ≥0∞) (n : ℕ) (s T : ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ∫⁻ w, h (join n s T x w) ∂gapLaw

theorem measurable_fresh {h : (ℕ → ℝ) → ℝ≥0∞} (hh : Measurable h) (n : ℕ) (s T : ℝ) :
    Measurable (fresh h n s T) := by
  have h0 : Measurable fun p : (Fin n → ℝ) × (ℕ → ℝ) => (s, p.1, p.2) := by fun_prop
  have h1 : Measurable fun p : (Fin n → ℝ) × (ℕ → ℝ) => h (join n s T p.1 p.2) :=
    hh.comp ((measurable_join T n).comp h0)
  exact h1.lintegral_prod_right'

theorem measurableSet_ord' (s T : ℝ) (n : ℕ) : MeasurableSet (Ord s T n) :=
  (measurableSet_ord T n).preimage (f := fun x => (s, x)) (by fun_prop)

/-- **The law of the observations in `(s, T]`.** They have the density `e^(-(T - s))` on the
increasing sequences, and after `T` the process starts afresh. -/
theorem lintegral_chain (T : ℝ) (n : ℕ) : ∀ (s : ℝ) (_ : s ≤ T) (h : (ℕ → ℝ) → ℝ≥0∞)
    (_ : Measurable h), ∫⁻ w, {w | Chain s T n w}.indicator h w ∂gapLaw =
      ENNReal.ofReal (exp (-(T - s))) * ∫⁻ x, (Ord s T n).indicator (fresh h n s T) x := by
  induction n with
  | zero =>
    intro s hs h hh
    have hm := hh.indicator (measurableSet_chain s T 0)
    have hg : Measurable fun x => ∫⁻ w, h (push (T - s + x) w) ∂gapLaw :=
      (hh.comp (by fun_prop : Measurable fun p : ℝ × (ℕ → ℝ) =>
        push (T - s + p.1) p.2)).lintegral_prod_right'
    have h1 : ∫⁻ x, (Ord s T 0).indicator (fresh h 0 s T) x =
        ∫⁻ x, ∫⁻ w, h (push (T - s + x) w) ∂gapLaw ∂expMeasure 1 := by
      have h2 : ∀ x : Fin 0 → ℝ, (Ord s T 0).indicator (fresh h 0 s T) x =
          ∫⁻ w, h (push (T - s + w 0) (drop 1 w)) ∂gapLaw := fun x =>
        indicator_of_mem (show x ∈ Ord s T 0 from ⟨fun i => i.elim0, fun i => i.elim0⟩) _
      have h3 : Measurable fun w : ℕ → ℝ => h (push (T - s + w 0) (drop 1 w)) :=
        hh.comp (by fun_prop)
      simp only [h2, lintegral_const]
      rw [show (volume : Measure (Fin 0 → ℝ)) univ = 1 by simp [volume_pi], mul_one,
        lintegral_gapLaw h3]
      simp only [push_zero, drop_push, drop_zero]
    rw [h1, lintegral_gapLaw hm, ← lintegral_memoryless hg (sub_nonneg.2 hs)]
    refine lintegral_congr fun x => ?_
    have h4 : ∀ w, Chain s T 0 (push x w) ↔ T - s < x := fun w => by
      simp only [Chain, time_push, time_zero, Nat.not_lt_zero, false_imp_iff, implies_true,
        true_and]
      constructor <;> intro H <;> linarith
    by_cases hx : T - s < x
    · rw [indicator_of_mem (show x ∈ Ioi _ from hx)]
      refine lintegral_congr fun w => ?_
      rw [indicator_of_mem (show push x w ∈ {w | Chain s T 0 w} from (h4 w).2 hx),
        add_sub_cancel]
    · rw [indicator_of_notMem (show x ∉ Ioi _ from hx)]
      exact (lintegral_congr fun w => indicator_of_notMem (fun H => hx ((h4 w).1 H)) _).trans
        lintegral_zero
  | succ n ih =>
    intro s hs h hh
    have hm := hh.indicator (measurableSet_chain s T (n + 1))
    have hp : ∀ x, Measurable fun w => h (push x w) := fun x => hh.comp (by fun_prop)
    let J (y : ℝ) : ℝ≥0∞ :=
      ∫⁻ x, (Ord y T n).indicator (fresh (fun w => h (push (y - s) w)) n y T) x
    have h1 : ∀ x, 0 < x → ENNReal.ofReal (exp (-x)) *
        ∫⁻ w, {w | Chain s T (n + 1) w}.indicator h (push x w) ∂gapLaw =
        ENNReal.ofReal (exp (-(T - s))) * (Ioc s T).indicator J (x + s) := fun x hx => by
      by_cases hT : s + x ≤ T
      · rw [indicator_of_mem (show x + s ∈ Ioc s T from ⟨by linarith, by linarith⟩)]
        have h2 : ∀ w, {w | Chain s T (n + 1) w}.indicator h (push x w) =
            {w | Chain (x + s) T n w}.indicator (fun w => h (push x w)) w := fun w => by
          by_cases hw : Chain (x + s) T n w
          · rw [indicator_of_mem (show w ∈ {w | Chain (x + s) T n w} from hw), indicator_of_mem
              (show push x w ∈ {w | Chain s T (n + 1) w} from
                chain_push.2 ⟨hT, by rwa [add_comm s]⟩)]
          · rw [indicator_of_notMem (show w ∉ {w | Chain (x + s) T n w} from hw),
              indicator_of_notMem (show push x w ∉ {w | Chain s T (n + 1) w} from
                fun H => hw (by rw [add_comm x]; exact (chain_push.1 H).2))]
        simp only [h2]
        rw [ih (x + s) (by linarith) _ (hp x), ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le,
          ← exp_add]
        simp only [J, add_sub_cancel_right]
        congr 3; ring
      · rw [indicator_of_notMem (show x + s ∉ Ioc s T from fun H => hT (by linarith [H.2])),
          mul_zero]
        have h2 : ∀ w, {w | Chain s T (n + 1) w}.indicator h (push x w) = 0 := fun w =>
          indicator_of_notMem (fun H => hT (chain_push.1 H).1) _
        simp [h2]
    have hR : ∫⁻ x, (Ord s T (n + 1)).indicator (fresh h (n + 1) s T) x =
        ∫⁻ y, (Ioc s T).indicator J y := by
      rw [lintegral_cons ((measurable_fresh hh _ _ _).indicator (measurableSet_ord' _ _ _))]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Ioc s T
      · rw [indicator_of_mem hy]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ Ord y T n
        · rw [indicator_of_mem hx, indicator_of_mem (cons_mem_ord.2 ⟨hy, hx⟩)]
          simp [fresh, join]
        · rw [indicator_of_notMem hx, indicator_of_notMem fun H => hx (cons_mem_ord.1 H).2]
      · rw [indicator_of_notMem hy]
        exact (lintegral_congr fun x =>
          indicator_of_notMem (fun H => hy (cons_mem_ord.1 H).1) _).trans lintegral_zero
    have hq : Measurable fun x => ∫⁻ w, {w | Chain s T (n + 1) w}.indicator h (push x w) ∂gapLaw :=
      (hm.comp measurable_push).lintegral_prod_right'
    rw [lintegral_gapLaw hm, lintegral_expMeasure hq,
      setLIntegral_congr_fun measurableSet_Ioi h1, hR,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_add_right_eq_self ((Ioc s T).indicator J) s]
    congr 1
    refine lintegral_congr fun x => ?_
    by_cases hx : 0 < x
    · rw [indicator_of_mem (show x ∈ Ioi _ from hx)]
    · rw [indicator_of_notMem (show x ∉ Ioi _ from hx),
        indicator_of_notMem fun H => hx (by linarith [H.1])]

/-! ### The points of a joined sequence -/

theorem join_facts (hw : ∀ n, 0 < w n) (n : ℕ) : ∀ (s : ℝ) (_ : s ≤ T) (x : Fin n → ℝ),
    x ∈ Ord s T n → (∀ i, 0 < join n s T x w i) ∧
      (∀ i : Fin n, s + time (join n s T x w) (i + 1) = x i) ∧
      T < s + time (join n s T x w) (n + 1) := by
  induction n with
  | zero =>
    intro s hs x _
    refine ⟨fun i => ?_, fun i => i.elim0, ?_⟩
    · cases i with
      | zero => simp only [join, push_zero]; linarith [hw 0]
      | succ i => exact hw _
    · simp only [join, time_push, time_zero]; linarith [hw 0]
  | succ n ih =>
    intro s hs x hx
    have h0 : x 0 ∈ Ioc s T ∧ (fun i : Fin n => x i.succ) ∈ Ord (x 0) T n :=
      cons_mem_ord.1 ((Fin.cons_self_tail x).symm ▸ hx)
    obtain ⟨h1, h2, h3⟩ := ih (x 0) h0.1.2 _ h0.2
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · cases i with
      | zero => exact sub_pos.2 h0.1.1
      | succ i => exact h1 i
    · simp only [join, time_push]
      induction i using Fin.cases with
      | zero => simp
      | succ i => have := h2 i; simp only [Fin.val_succ]; linarith
    · simp only [join, time_push]
      linarith

/-- The observations in `(0, T]` of the joined sequence are the given ones. -/
theorem points_join (hw : ∀ n, 0 < w n) (hT : 0 ≤ T) {x : Fin n → ℝ} (hx : x ∈ Ord 0 T n) :
    points (join n 0 T x w) ∩ Ioc 0 T = range x := by
  obtain ⟨h1, h2, h3⟩ := join_facts hw n 0 hT x hx
  simp only [zero_add] at h2 h3
  ext y
  constructor
  · rintro ⟨⟨i, rfl⟩, hi⟩
    have := (time_strictMono h1).lt_iff_lt.1 (hi.2.trans_lt h3)
    exact ⟨⟨i, by omega⟩, (h2 ⟨i, by omega⟩).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i, h2 i⟩, hx.2 i⟩

end TameBins.Greedy
