module

public import TameBins.GreedySample
public import TameBins.ProfileInterface
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.Tactic

/-!
# The points of exponential gaps: finitely many in `(0, L]`, with a density

`ae_chain`: a property of almost all vectors of `n` places holds almost surely for the points in
`(0, L]` if there are `n` of them.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Gaps
open Greedy

variable {L : ℝ} {n : ℕ} {w : ℕ → ℝ}

theorem finite_points (h : Good w) (n : ℕ) : (points w ∩ Ioc 0 (cut n w)).Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (points w ∩ Ioc (cut n w) (cut (n + 1) w)).Finite :=
      finite_of_ncard_pos (h.isBin n).fits.1
    refine (ih.union h1).subset ?_
    rintro x ⟨h2, h3, h4⟩
    rcases le_or_gt x (cut n w) with h5 | h5
    · exact Or.inl ⟨h2, h3, h5⟩
    · exact Or.inr ⟨h2, h5, h4⟩

/-- There are finitely many points in `(0, L]`. -/
theorem exists_chain (h : Good w) (L : ℝ) : ∃ n, Greedy.Chain 0 L n w := by
  classical
  have hm := time_strictMono h.1
  have hex : ∃ n, L < time w (n + 1) := by
    by_contra! H
    obtain ⟨n, hn⟩ := exists_nat_ge (2 * L)
    refine (infinite_range_of_injective (f := fun n => time w (n + 1))
      fun i j hij => by simpa using hm.injective hij) ((finite_points h n).subset ?_)
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨i, rfl⟩, ?_, (H i).trans (by linarith [half_mul_le_cut n w])⟩
    rw [← time_zero w]; exact hm (Nat.succ_pos i)
  refine ⟨Nat.find hex, fun i hi => ?_, ?_⟩
  · rw [zero_add]; exact not_lt.1 (Nat.find_min hex hi)
  · rw [zero_add]; exact Nat.find_spec hex

/-- The first `n` points. -/
def head (n : ℕ) (w : ℕ → ℝ) : Fin n → ℝ := fun i => time w (i + 1)

theorem measurable_head (n : ℕ) : Measurable (head n) :=
  measurable_pi_iff.2 fun _ => measurable_time _

/-- The points in `(0, L]` have a density if their number is given. -/
theorem ae_chain (hL : 0 ≤ L) {p : (Fin n → ℝ) → Prop} (h : ∀ᵐ x, p x) :
    ∀ᵐ w ∂gapLaw, Greedy.Chain 0 L n w → p (head n w) := by
  set Z := toMeasurable volume {x : Fin n → ℝ | ¬p x} with hZ
  have hZm : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZ0 : volume Z = 0 := by rw [hZ, measure_toMeasurable]; exact h
  have hm : MeasurableSet (head n ⁻¹' Z) := measurable_head n hZm
  have hf : Measurable ((head n ⁻¹' Z).indicator (1 : (ℕ → ℝ) → ℝ≥0∞)) :=
    (measurable_const (a := (1 : ℝ≥0∞))).indicator hm
  have h1 := lintegral_chain L n 0 hL _ hf
  have h2 : ∫⁻ x, (Ord 0 L n).indicator
      (fresh ((head n ⁻¹' Z).indicator (1 : (ℕ → ℝ) → ℝ≥0∞)) n 0 L) x = 0 := by
    rw [lintegral_eq_zero_iff ((measurable_fresh hf _ _ _).indicator (measurableSet_ord' _ _ _))]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with x hx
    by_cases hx' : x ∈ Ord 0 L n
    · rw [indicator_of_mem hx', fresh, Pi.zero_apply]
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [ae_pos_gapLaw] with w hw
      refine indicator_of_notMem (fun h3 => hx ?_) _
      have : head n (join n 0 L x w) = x := funext fun i => by
        have := (join_facts hw n 0 hL x hx').2.1 i
        rwa [zero_add] at this
      rw [← this]; exact h3
    · rw [indicator_of_notMem hx']; rfl
  rw [h2, mul_zero, indicator_indicator, lintegral_indicator_one
    ((measurableSet_chain _ _ _).inter hm)] at h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with w hw hc
  by_contra hp
  exact hw ⟨hc, subset_toMeasurable _ _ hp⟩

/-- Some of the coordinates of almost all vectors are almost all vectors. -/
theorem ae_comp {m : ℕ} (e : Fin m → Fin n) (he : Function.Injective e) {p : (Fin m → ℝ) → Prop}
    (h : ∀ᵐ y, p y) : ∀ᵐ x : Fin n → ℝ, p (x ∘ e) := by
  set Z := toMeasurable volume {y : Fin m → ℝ | ¬p y} with hZ
  have hZm : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZ0 : volume Z = 0 := by rw [hZ, measure_toMeasurable]; exact h
  have h1 := (ae_comp_linearMap_mem_iff (LinearMap.funLeft ℝ ℝ e) volume volume
    (LinearMap.funLeft_surjective_of_injective ℝ ℝ e he) hZm.compl).2
      (measure_eq_zero_iff_ae_notMem.1 hZ0)
  filter_upwards [h1] with x hx
  by_contra hp
  exact hx (subset_toMeasurable _ _ hp)

/-- The points number `a`, ..., `a + N`. -/
def part (a N : ℕ) (w : ℕ → ℝ) : Fin (N + 1) → ℝ := fun i => time w (a + i + 1)

theorem measurable_part (a N : ℕ) : Measurable (part a N) :=
  measurable_pi_iff.2 fun _ => measurable_time _

/-- A property of almost all vectors holds almost surely for all blocks of points in `(0, L]`. -/
theorem ae_part (hL : 0 ≤ L) {p : ∀ N : ℕ, (Fin (N + 1) → ℝ) → Prop}
    (h : ∀ N, 1 ≤ N → ∀ᵐ x, p N x) : ∀ᵐ w ∂gapLaw, ∀ a N, 1 ≤ N → time w (a + N + 1) ≤ L →
      p N (part a N w) := by
  have h1 : ∀ n, ∀ᵐ w ∂gapLaw, Greedy.Chain 0 L n w → ∀ a N, 1 ≤ N → a + N < n →
      p N (part a N w) := by
    intro n
    have h2 : ∀ a N, ∀ᵐ x : Fin n → ℝ, ∀ (_ : 1 ≤ N) (h2 : a + N < n),
        p N (x ∘ fun i : Fin (N + 1) => (⟨a + i, by omega⟩ : Fin n)) := fun a N => by
      by_cases h3 : 1 ≤ N ∧ a + N < n
      · filter_upwards [ae_comp (fun i : Fin (N + 1) => (⟨a + i, by omega⟩ : Fin n))
          (fun i j hij => by simpa [Fin.ext_iff] using hij) (h N h3.1)] with x hx _ _ using hx
      · exact Eventually.of_forall fun x h4 h5 => absurd ⟨h4, h5⟩ h3
    filter_upwards [ae_chain (n := n) hL (ae_all_iff.2 fun a => ae_all_iff.2 (h2 a))]
      with w hw hc a N hN haN
    exact hw hc a N hN haN
  filter_upwards [ae_all_iff.2 h1, ae_good] with w hw hg a N hN hT
  obtain ⟨n, hn⟩ := exists_chain hg L
  refine hw n hn a N hN ?_
  have h3 := hn.2
  rw [zero_add] at h3
  have := (time_strictMono hg.1).lt_iff_lt.1 (hT.trans_lt h3)
  omega

end TameBins.Profile.Gaps
