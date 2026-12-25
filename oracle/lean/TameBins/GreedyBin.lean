module

public import TameBins.GreedyGaps

/-!
# The greedy rule: one bin

The size and the length of the greedy bin that starts at `0`, and the gaps that are seen from its
end. The size has the law `sparse`, and the new gaps are independent of the size and the length and
have the same law as the old ones.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Greedy

variable {w : ℕ → ℝ} {r x : ℝ} {j k : ℕ}

/-- The sum of the first `n` gaps. The observations are `time w (n + 1)`. -/
def time (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, w i

@[simp] theorem time_zero (w : ℕ → ℝ) : time w 0 = 0 := by simp [time]

theorem time_succ (w : ℕ → ℝ) (n : ℕ) : time w (n + 1) = time w n + w n := by
  simp [time, Finset.sum_range_succ]

theorem time_push (x : ℝ) (w : ℕ → ℝ) (n : ℕ) : time (push x w) (n + 1) = x + time w n := by
  simp [time, Finset.sum_range_succ', add_comm]

@[fun_prop] theorem measurable_time (n : ℕ) : Measurable fun w => time w n := by
  unfold time; fun_prop

/-- From the state `r` on, the bin ends after exactly `j` more observations. -/
def Ends (r : ℝ) (w : ℕ → ℝ) (j : ℕ) : Prop :=
  (∀ i < j, time w (i + 1) ≤ r + i / 2) ∧ r + j / 2 < time w (j + 1)

/-- The gaps seen from the place `L`, when `k` observations come before it. The first of them is
what is left of the present gap. -/
def after (L : ℝ) (k : ℕ) (w : ℕ → ℝ) : ℕ → ℝ := push (time w (k + 1) - L) (drop (k + 1) w)

theorem ends_zero : Ends r w 0 ↔ r < w 0 := by simp [Ends, time_succ]

theorem ends_push_succ : Ends r (push x w) (j + 1) ↔ x ≤ r ∧ Ends (r - x + 1 / 2) w j := by
  unfold Ends
  rw [time_push]
  constructor
  · rintro ⟨h1, h2⟩
    have h0 := h1 0 (by omega)
    rw [time_push] at h0
    refine ⟨by simpa using h0, fun i hi => ?_, ?_⟩
    · have := h1 (i + 1) (by omega)
      rw [time_push] at this; push_cast at this; linarith
    · push_cast at h2; linarith
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun i hi => ?_, by push_cast; linarith⟩
    rw [time_push]
    cases i with
    | zero => simpa using h0
    | succ i => have := h1 i (by omega); push_cast; linarith

theorem after_push (L : ℝ) : after L (k + 1) (push x w) = after (L - x) k w := by
  simp only [after, drop_push, time_push]; congr 1; ring

theorem measurableSet_ends {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → ℕ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (j : ℕ) : MeasurableSet {a | Ends (f a) (g a) j} := by
  have ht : ∀ n, Measurable fun a => time (g a) n := fun n => (measurable_time n).comp hg
  simp only [Ends, ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun i => .iInter fun _ => measurableSet_le (ht _) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (ht _))

@[fun_prop] theorem measurable_after {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → ℕ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (k : ℕ) : Measurable fun a => after (f a) k (g a) :=
  ((((measurable_time _).comp hg)).sub hf).push ((measurable_drop _).comp hg)

/-- **The renewal step.** From the state `r` on, `j` more observations come with probability
`stop j r`, and the gaps after the end of the bin are independent of this, with the old law. -/
theorem lintegral_ends {h : (ℕ → ℝ) → ℝ≥0∞} (hh : Measurable h) (j : ℕ) : ∀ r : ℝ, 0 ≤ r →
    ∫⁻ w, {w | Ends r w j}.indicator (fun w => h (after (r + j / 2) j w)) w ∂gapLaw =
      ENNReal.ofReal (stop j r) * ∫⁻ w, h w ∂gapLaw := by
  induction j with
  | zero =>
    intro r hr
    have hm : Measurable ({w | Ends r w 0}.indicator fun w => h (after (r + (0:ℕ) / 2) 0 w)) :=
      (hh.comp (measurable_after measurable_const measurable_id 0)).indicator
        (measurableSet_ends measurable_const measurable_id 0)
    rw [lintegral_gapLaw hm, lintegral_gapLaw hh, stop_zero, ← lintegral_memoryless _ hr]
    · refine lintegral_congr fun x => ?_
      by_cases hx : r < x
      · rw [indicator_of_mem (show x ∈ Ioi r from hx)]
        refine lintegral_congr fun w => ?_
        rw [indicator_of_mem (show push x w ∈ {w | Ends r w 0} from ends_zero.2 hx)]
        simp [after, time_succ, drop_push, drop_zero]
      · rw [indicator_of_notMem (show x ∉ Ioi r from hx)]
        refine (lintegral_congr fun w => ?_).trans lintegral_zero
        exact indicator_of_notMem (fun H => hx (ends_zero.1 H)) _
    · exact (hh.comp measurable_push).lintegral_prod_right'
  | succ j ih =>
    intro r hr
    have hm : Measurable ({w | Ends r w (j + 1)}.indicator
        fun w => h (after (r + (j + 1 : ℕ) / 2) (j + 1) w)) :=
      (hh.comp (measurable_after measurable_const measurable_id _)).indicator
        (measurableSet_ends measurable_const measurable_id _)
    rw [lintegral_gapLaw hm, stop_succ, ← lintegral_step (continuous_stop j)
      (fun x hx => stop_nonneg j hx) hr, ← lintegral_mul_const _
        ((by fun_prop : Measurable _).indicator measurableSet_Iic)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ≤ r
    · rw [indicator_of_mem (show x ∈ Iic r from hx), ← ih _ (by linarith)]
      refine lintegral_congr fun w => ?_
      by_cases hw : Ends (r - x + 1 / 2) w j
      · rw [indicator_of_mem (show push x w ∈ {w | Ends r w (j + 1)} from
          ends_push_succ.2 ⟨hx, hw⟩), indicator_of_mem (show w ∈ {w | Ends _ w j} from hw),
          after_push]
        congr 2; push_cast; ring
      · rw [indicator_of_notMem fun H => hw (ends_push_succ.1 H).2, indicator_of_notMem hw]
    · rw [indicator_of_notMem (show x ∉ Iic r from hx), zero_mul]
      refine (lintegral_congr fun w => ?_).trans lintegral_zero
      exact indicator_of_notMem (fun H => hx (ends_push_succ.1 H).1) _

/-! ### The bin that starts at `0` -/

/-- The state of the bin after its first observation. -/
def state (w : ℕ → ℝ) : ℝ := max 0 (1 / 2 - w 0)

/-- The bin that starts at `0` ends with `j + 1` observations. -/
def Closes (w : ℕ → ℝ) (j : ℕ) : Prop := Ends (state w) (drop 1 w) j

open Classical in
/-- The number of observations of the greedy bin that starts at `0`. (It is `0` if the bin does not
end, which has probability zero.) -/
def size (w : ℕ → ℝ) : ℕ := if h : ∃ j, Closes w j then Nat.find h + 1 else 0

/-- The length of a bin that starts at `0` and ends with `k` observations. -/
def lenOf (k : ℕ) (w : ℕ → ℝ) : ℝ := max (w 0) (1 / 2) + (k - 1 : ℕ) / 2

/-- The length of the greedy bin that starts at `0`. -/
def len (w : ℕ → ℝ) : ℝ := lenOf (size w) w

/-- The gaps that are seen from the end of the greedy bin that starts at `0`. -/
def rest (w : ℕ → ℝ) : ℕ → ℝ := after (len w) (size w) w

theorem Closes.unique {i : ℕ} (hi : Closes w i) (hj : Closes w j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (hj.1 i h) (not_le.2 hi.2)
  · exact h
  · exact absurd (hi.1 j h) (not_le.2 hj.2)

theorem size_eq_succ : size w = j + 1 ↔ Closes w j := by
  classical
  unfold size
  split_ifs with h
  · rw [Nat.add_right_cancel_iff]
    exact ⟨fun e => e ▸ Nat.find_spec h, fun hj => (Nat.find_spec h).unique hj⟩
  · exact ⟨fun e => absurd e (by simp), fun hj => absurd ⟨j, hj⟩ h⟩

theorem state_nonneg (w : ℕ → ℝ) : 0 ≤ state w := le_max_left _ _

theorem add_state (w : ℕ → ℝ) : w 0 + state w = max (w 0) (1 / 2) := by
  rw [state, ← max_add_add_left]; simp

theorem half_le_len (w : ℕ → ℝ) : 1 / 2 ≤ len w :=
  (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))

@[fun_prop] theorem measurable_state : Measurable state := by unfold state; fun_prop

theorem measurableSet_closes (j : ℕ) : MeasurableSet {w | Closes w j} :=
  measurableSet_ends measurable_state (measurable_drop 1) j

@[fun_prop] theorem measurable_size : Measurable size := by
  have h : ∀ j, MeasurableSet (size ⁻¹' {j + 1}) := fun j => by
    have : size ⁻¹' {j + 1} = {w | Closes w j} := by ext w; exact size_eq_succ
    rw [this]; exact measurableSet_closes j
  refine measurable_to_countable' fun k => ?_
  cases k with
  | succ j => exact h j
  | zero =>
    have : size ⁻¹' {0} = (⋃ j, size ⁻¹' {j + 1})ᶜ := by
      ext w
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, not_exists]
      refine ⟨fun e j => by omega, fun H => ?_⟩
      by_contra h0
      exact H (size w - 1) (by omega)
    rw [this]; exact (MeasurableSet.iUnion h).compl

@[fun_prop] theorem measurable_lenOf (k : ℕ) : Measurable (lenOf k) := by unfold lenOf; fun_prop

@[fun_prop] theorem measurable_len : Measurable len :=
  (measurable_from_prod_countable_right (f := fun p : ℕ × (ℕ → ℝ) => lenOf p.1 p.2)
    measurable_lenOf).comp (measurable_size.prodMk measurable_id)

@[fun_prop] theorem measurable_rest : Measurable rest :=
  (measurable_from_prod_countable_right (f := fun p : ℕ × (ℕ → ℝ) => after (lenOf p.1 p.2) p.1 p.2)
    fun k => measurable_after (measurable_lenOf k) measurable_id k).comp
      (measurable_size.prodMk measurable_id)

/-- The renewal step for the bin that starts at `0`, with a function `g` of the first gap. -/
theorem lintegral_closes {g : ℝ → ℝ≥0∞} (hg : Measurable g) {h : (ℕ → ℝ) → ℝ≥0∞}
    (hh : Measurable h) (j : ℕ) :
    ∫⁻ w, {w | size w = j + 1}.indicator (fun w => g (w 0) * h (rest w)) w ∂gapLaw =
      (∫⁻ x, g x * ENNReal.ofReal (stop j (max 0 (1 / 2 - x))) ∂expMeasure 1) *
        ∫⁻ w, h w ∂gapLaw := by
  have hm : Measurable ({w | size w = j + 1}.indicator fun w => g (w 0) * h (rest w)) :=
    ((hg.comp (measurable_pi_apply 0)).mul (hh.comp measurable_rest)).indicator
      (measurable_size (measurableSet_singleton _))
  rw [lintegral_gapLaw hm, ← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  have hm2 : Measurable ({w | Ends (max 0 (1 / 2 - x)) w j}.indicator
      fun w => h (after (max 0 (1 / 2 - x) + j / 2) j w)) :=
    (hh.comp (measurable_after measurable_const measurable_id _)).indicator
      (measurableSet_ends measurable_const measurable_id _)
  rw [mul_assoc, ← lintegral_ends hh j _ (le_max_left _ _), ← lintegral_const_mul _ hm2]
  refine lintegral_congr fun w => ?_
  have hs : size (push x w) = j + 1 ↔ Ends (max 0 (1 / 2 - x)) w j := by
    rw [size_eq_succ, Closes, drop_push, drop_zero]; rfl
  by_cases hw : Ends (max 0 (1 / 2 - x)) w j
  · rw [indicator_of_mem (show push x w ∈ {w | size w = j + 1} from hs.2 hw),
      indicator_of_mem (show w ∈ {w | Ends _ w j} from hw), rest, len, hs.2 hw, after_push]
    congr 3
    have := add_state (push x w)
    simp only [push_zero, state] at this
    simp only [lenOf, push_zero, ← this, Nat.add_sub_cancel]; ring
  · rw [indicator_of_notMem fun H => hw (hs.1 H), indicator_of_notMem hw, mul_zero]

/-- **The law of the size.** -/
theorem gapLaw_size (j : ℕ) : gapLaw {w | size w = j + 1} = ENNReal.ofReal (sparse (j + 1)) := by
  have h := lintegral_closes (g := fun _ => 1) measurable_const (h := fun _ => 1) measurable_const j
  have hs : MeasurableSet {w | size w = j + 1} := measurable_size (measurableSet_singleton _)
  simp only [mul_one, one_mul, lintegral_const, measure_univ] at h
  rw [lintegral_first (continuous_stop j) fun x hx => stop_nonneg j hx, first_stop] at h
  rw [← h, ← lintegral_indicator_one hs]; rfl

/-- The bin is almost surely finite. -/
theorem ae_size_ne_zero : ∀ᵐ w ∂gapLaw, size w ≠ 0 := by
  have hm : ∀ j : ℕ, MeasurableSet {w | size w = j + 1} :=
    fun j => measurable_size (measurableSet_singleton _)
  have h1 : gapLaw (⋃ j : ℕ, {w | size w = j + 1}) = 1 := by
    rw [measure_iUnion (fun i j hij => ?_) hm]
    · simp only [gapLaw_size]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => sparse_nonneg _) hasSum_sparse.summable,
        hasSum_sparse.tsum_eq, ENNReal.ofReal_one]
    · refine Set.disjoint_left.2 fun w (hi : size w = i + 1) (hj : size w = j + 1) => hij (by omega)
  have h2 : ∀ᵐ w ∂gapLaw, w ∈ ⋃ j : ℕ, {w | size w = j + 1} :=
    (mem_ae_iff_prob_eq_one (.iUnion hm)).2 h1
  filter_upwards [h2] with w hw
  obtain ⟨j, hj⟩ := mem_iUnion.1 hw
  have : size w = j + 1 := hj
  omega

end TameBins.Greedy
