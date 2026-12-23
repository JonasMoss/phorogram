module

public import PhiFinite.Defs
public import SharpCount.Flat
import Mathlib.Tactic

/-! # The rotation lemma

Lemma 6 of `oracle/notes/phi-law-finite.md`. The positive parts of the least partial sums of the
cyclic shifts of a sequence add up to the positive part of its sum. So for a normal walk with
drift the mean of the positive part of the least value at the times 1, …, k is the mean of the
positive part of the value at the time k, divided by k. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- The least value of a function at the times 1, …, k. -/
abbrev least (S : ℕ → ℝ) {k : ℕ} (hk : 0 < k) : ℝ :=
  (Finset.Icc 1 k).inf' ⟨1, by simp; omega⟩ S

theorem le_least {S : ℕ → ℝ} {k : ℕ} (hk : 0 < k) {c : ℝ} (h : ∀ j, 1 ≤ j → j ≤ k → c ≤ S j) :
    c ≤ least S hk :=
  Finset.le_inf' _ _ fun j hj => h j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2

theorem least_le (S : ℕ → ℝ) {k : ℕ} (hk : 0 < k) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ k) :
    least S hk ≤ S j := Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨h1, h2⟩)

/-- Lemma 6, for one sequence. -/
theorem rotation (x : ℕ → ℝ) {k : ℕ} (hk : 0 < k) :
    ∑ i ∈ Finset.range k, max 0 ((Finset.Icc 1 k).inf' ⟨1, by simp; omega⟩
      fun j => ∑ l ∈ Finset.range j, x ((i + l) % k)) = max 0 (∑ l ∈ Finset.range k, x l) := by
  -- the partial sums of the periodic sequence
  let S (m : ℕ) : ℝ := ∑ l ∈ Finset.range m, x (l % k)
  set T := ∑ l ∈ Finset.range k, x l
  have hT : S k = T := Finset.sum_congr rfl fun l hl => by
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hl)]
  have hS (i j : ℕ) : ∑ l ∈ Finset.range j, x ((i + l) % k) = S (i+j) - S i := by
    simp only [S]; rw [Finset.sum_range_add]; ring
  have hper (m : ℕ) : S (m+k) = S m + T := by
    rw [add_comm m k, ← hT]
    simp only [S]
    rw [Finset.sum_range_add]
    simp only [Nat.add_mod_left]
    ring
  let R (i : ℕ) : ℝ := least (fun j => S (i+j)) hk
  have hR (i : ℕ) : (Finset.Icc 1 k).inf' ⟨1, by simp; omega⟩
      (fun j => ∑ l ∈ Finset.range j, x ((i + l) % k)) = R i - S i := by
    simp only [hS]
    change least (fun j => S (i+j) - S i) hk = _
    refine le_antisymm ?_ ?_
    · refine le_sub_iff_add_le.mpr (le_least hk fun j h1 h2 => ?_)
      have := least_le (fun j => S (i+j) - S i) hk h1 h2
      linarith
    · refine le_least hk fun j h1 h2 => ?_
      have := least_le (fun j => S (i+j)) hk h1 h2
      simp only [R]; linarith
  simp only [hR]
  rcases le_or_gt T 0 with h0 | h0
  · rw [max_eq_left h0]
    refine Finset.sum_eq_zero fun i _ => max_eq_left ?_
    have := least_le (fun j => S (i+j)) hk hk le_rfl
    rw [hper] at this
    simp only [R]; linarith
  · rw [max_eq_right h0.le]
    let I (i : ℕ) : ℝ := min (S i) (R i)
    have hI (i : ℕ) : I (i+1) = R i := by
      refine le_antisymm (le_least hk fun j h1 h2 => ?_) (le_min ?_ (le_least hk fun j h1 h2 => ?_))
      · obtain rfl | h3 := h1.eq_or_lt
        · exact min_le_left _ _
        · have h4 := least_le (fun l => S (i+1+l)) hk (j := j-1) (by omega) (by omega)
          rw [show i+1+(j-1) = i+j by omega] at h4
          exact (min_le_right _ _).trans h4
      · exact least_le (fun j => S (i+j)) hk le_rfl hk
      · rcases h2.lt_or_eq with h3 | rfl
        · have h4 := least_le (fun l => S (i+l)) hk (j := j+1) (by omega) (by omega)
          rwa [show i+1+j = i+(j+1) by ring]
        · have h4 := least_le (fun l => S (i+l)) hk (j := 1) le_rfl hk
          rw [hper]
          linarith
    have hstep (i : ℕ) : max 0 (R i - S i) = I (i+1) - I i := by
      rw [hI]
      simp only [I]
      rcases le_total (S i) (R i) with h1 | h1
      · rw [min_eq_left h1, max_eq_right (by linarith)]
      · rw [min_eq_right h1, max_eq_left (by linarith)]; ring
    simp only [hstep]
    rw [Finset.sum_range_sub I]
    have h1 : R (0+k) = R 0 + T := by
      refine le_antisymm ?_ ?_
      · rw [← sub_le_iff_le_add]
        refine le_least hk fun j h1 h2 => ?_
        have := least_le (fun j => S (0+k+j)) hk h1 h2
        rw [show 0+k+j = 0+j+k by ring, hper] at this
        simp only [R]; linarith
      · refine le_least hk fun j h1 h2 => ?_
        have := least_le (fun j => S (0+j)) hk h1 h2
        rw [show 0+k+j = 0+j+k by ring, hper]
        simp only [R]; linarith
    have h2 := hper 0
    simp only [I]
    rw [zero_add] at h1 h2
    rw [h1, h2, min_add_add_right]
    ring

/-! ### The walk -/

theorem drift_eq (μ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    drift μ g k = ∑ l ∈ Finset.range k, (μ + g l) := by
  rw [drift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, psum]
  ring

theorem drift_zero (μ : ℝ) (g : ℕ → ℝ) : drift μ g 0 = 0 := by simp [drift, psum]

theorem drift_meas (μ : ℝ) (k : ℕ) : Measurable fun g => drift μ g k :=
  (psum_measurable k).const_add _

theorem drift_sq_int (μ : ℝ) (k : ℕ) : MemLp (fun g => drift μ g k) 2 gaussLaw := by
  refine (memLp_const _).add ((memLp_two_iff_integrable_sq ?_).mpr ?_)
  · exact (psum_measurable k).aestronglyMeasurable
  · exact gaussLaw_sum_sq_integrable (Finset.range k)

theorem least_meas (μ : ℝ) {k : ℕ} (hk : 0 < k) : Measurable fun g => least (drift μ g) hk := by
  refine measurable_of_Ici fun c => ?_
  have e : (fun g => least (drift μ g) hk) ⁻¹' Ici c =
      ⋂ j ∈ Finset.Icc 1 k, {g | c ≤ drift μ g j} := by
    ext g; simp only [mem_iInter]; exact Finset.le_inf'_iff _ _
  rw [e]
  exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le measurable_const (drift_meas μ j)

/-- The rotation of the first k places by i. -/
def rot (k i l : ℕ) : ℕ := if l < k then (i+l) % k else l

theorem rot_injective {k : ℕ} (i : ℕ) : Function.Injective (rot k i) := by
  intro a b h
  unfold rot at h
  split_ifs at h with h1 h2 h2
  · have h3 : i + a ≡ i + b [MOD k] := h
    exact (Nat.ModEq.add_left_cancel' i h3).eq_of_lt_of_lt h1 h2
  · have := Nat.mod_lt (i+a) (by omega : 0 < k); omega
  · have := Nat.mod_lt (i+b) (by omega : 0 < k); omega
  · exact h

/-- Lemma 6, for the normal walk with drift. -/
theorem mean_min (μ : ℝ) {k : ℕ} (hk : 0 < k) :
    ∫ g, max 0 ((Finset.Icc 1 k).inf' ⟨1, by simp; omega⟩ fun j => drift μ g j) ∂gaussLaw =
      (∫ g, max 0 (drift μ g k) ∂gaussLaw) / k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let F (g : ℕ → ℝ) : ℝ := max 0 (least (drift μ g) hk)
  have hF : Measurable F := measurable_const.max (least_meas μ hk)
  have hi : Integrable F gaussLaw := by
    refine ((drift_sq_int μ k).integrable one_le_two).abs.mono' hF.aestronglyMeasurable
      (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) ((least_le (drift μ g) hk hk le_rfl).trans (le_abs_self _))
  have key (g : ℕ → ℝ) : ∑ i ∈ Finset.range k, F (fun l => g (rot k i l)) =
      max 0 (drift μ g k) := by
    rw [drift_eq, ← rotation (fun l => μ + g l) hk]
    refine Finset.sum_congr rfl fun i _ => congrArg (max 0) ?_
    refine Finset.inf'_congr _ rfl fun j hj => ?_
    rw [drift_eq]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [rot, ite_eq_left ((Finset.mem_range.mp hl).trans_le (Finset.mem_Icc.mp hj).2)]
  have h1 (i : ℕ) := SharpCount.Mesh.comp_moment (rot_injective (k := k) i) hF hi
  rw [eq_div_iff hk'.ne']
  simp only [← key]
  rw [integral_finsetSum _ fun i _ => (h1 i).1]
  simp only [(h1 _).2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [mul_comm]

end OracleCount.PhiFinite
