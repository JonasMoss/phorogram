module
public import HaarRisk.CartAudit
import Mathlib.Tactic

/-! A deterministic lower sum indexed by prefixes of the branch containing
a uniform location. The Brownian prefix probabilities are inputs.
See cart-spine.md. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Spine

open Depth MeasureTheory Long

/-- Only the child visited by the location needs to be searched. -/
def one {α : Type*} (G : Growth α) (i j : α) :=
  min (G.noise i ^ 2) (Branch.gain G i + Branch.saving G j)

theorem one_bounds {α : Type*} (G : Growth α) {i j : α}
    (hj : j = G.left i ∨ j = G.right i) :
    0 ≤ one G i j ∧ one G i j ≤ charge G 1 i := by
  have hs (k : α) : 0 ≤ Branch.saving G k := le_max_left _ _
  constructor
  · apply le_min (sq_nonneg _) (add_nonneg _ (hs _))
    unfold Branch.gain
    linarith [G.shrink i, G.nonneg i]
  · rw [Branch.charge_one]
    apply min_le_min le_rfl
    rcases hj with rfl | rfl <;> linarith [hs (G.left i), hs (G.right i)]

/-- A charged node in the starting octave has depth at most 55.
Counting its child requires at most 57 cuts from the root. -/
theorem cutoff {l : ℕ → ℝ} (h0 : l 0 ≤ 2097152)
    (hs : ∀ i, l (i+1) ≤ 3/4 * l i) {n : ℕ} (hn : 56 ≤ n) :
    l n < 3.63 / 16 := by
  have hl (i : ℕ) : l i ≤ (3/4)^i * 2097152 := by
    induction i with
    | zero => simpa
    | succ i ih => rw [pow_succ]; linarith [hs i]
  have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) hn
  have h := mul_le_mul_of_nonneg_right hp (by norm_num : (0:ℝ) ≤ 2097152)
  exact (hl n).trans_lt (h.trans_lt (by norm_num))

/-- Covariance of a bridge from 0 to 0 over [0,d] at x ≤ y.
Dividing by linear widths and changing time gives a standard bridge
times the effective duration d / (a*b). -/
theorem squeeze {a b d x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ d) :
    let w := fun t => ((d-t)*a + t*b)/d
    let v := fun t => t*b/(d*w t)
    x*(d-y)/d/(w x*w y) = d/(a*b)*v x*(1-v y) := by
  have h (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ d) : 0 < (d-t)*a + t*b := by
    rcases ht'.eq_or_lt with rfl | h
    · simp [mul_pos hd hb]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha) (mul_nonneg ht hb.le)
  have hx' := h x hx (hxy.trans hy)
  have hy' := h y (hx.trans hxy) hy
  dsimp
  field_simp
  ring

/-- Contribution credited when the next cut becomes known. -/
def credit (w : ℕ → ℝ) (j : ℕ) :=
  min (w j) (max 0 (8 - ∑ i ∈ Finset.range j, w i))

theorem credit_sum (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (d : ℕ) :
    (∑ j ∈ Finset.range d, credit w j) = min 8 (∑ j ∈ Finset.range d, w j) := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, credit]
    have := hw n
    simp only [min_def, max_def]
    split_ifs <;> linarith

theorem credit_lower {w : ℕ → ℝ} {j : ℕ} {pay spent : ℝ}
    (hp : pay ≤ w j) (hs : (∑ i ∈ Finset.range j, w i) ≤ spent) :
    min pay (max 0 (8-spent)) ≤ credit w j :=
  min_le_min hp (max_le_max le_rfl (sub_le_sub_left hs _))

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ]

/-- Boxes can overlap across depths. At each depth they must be
disjoint, and need only contain a part of that depth's probability. -/
theorem prefix_sum {d : ℕ} {w : Ω → ℕ → ℝ} {Z : Ω → ℝ}
    (hw : ∀ ω i, 0 ≤ w ω i)
    (hz : ∀ ω, min 8 (∑ i ∈ Finset.range d, w ω i) ≤ Z ω) (hi : Integrable Z μ)
    (A : ℕ → ι → Set Ω) (m v : ℕ → ι → ℝ)
    (ha : ∀ j i, MeasurableSet (A j i))
    (hd : ∀ j ω i k, ω ∈ A j i → ω ∈ A j k → i = k)
    (hm : ∀ j i, m j i ≤ μ.real (A j i)) (hv : ∀ j i, 0 ≤ v j i)
    (hb : ∀ j i ω, ω ∈ A j i → v j i ≤ credit (w ω) j) :
    (∑ j ∈ Finset.range d, ∑ i, m j i * v j i) ≤ ∫ ω, Z ω ∂μ := by
  let f := fun j i => (A j i).indicator (fun _ => v j i)
  have hfi (j : ℕ) (i : ι) : Integrable (f j i) μ :=
    (integrable_const _).indicator (ha j i)
  have hgi (j : ℕ) : Integrable (fun ω => ∑ i, f j i ω) μ :=
    integrable_finsetSum _ (fun i _ => hfi j i)
  have hj (j : ℕ) (ω : Ω) : ∑ i, f j i ω ≤ credit (w ω) j := by
    by_cases h : ∃ i, ω ∈ A j i
    · obtain ⟨i,h⟩ := h
      rw [Finset.sum_eq_single i]
      · simpa [f, h] using hb j i ω h
      · intro b _ hne
        exact Set.indicator_of_notMem (fun h' => hne (hd j ω b i h' h)) _
      simp
    · push Not at h
      simp only [f, Set.indicator_of_notMem (h _), Finset.sum_const_zero]
      exact le_min (hw ω _) (le_max_left _ _)
  calc
    _ ≤ ∫ ω, ∑ j ∈ Finset.range d, ∑ i, f j i ω ∂μ := by
      rw [integral_finsetSum _ (fun j _ => hgi j)]
      apply Finset.sum_le_sum
      intro j _
      rw [integral_finsetSum _ (fun i _ => hfi j i)]
      apply Finset.sum_le_sum
      intro i _
      dsimp [f]
      rw [integral_indicator_const _ (ha j i), smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hm j i) (hv j i)
    _ ≤ _ := by
      apply integral_mono (integrable_finsetSum _ (fun j _ => hgi j)) hi
      intro ω
      exact (Finset.sum_le_sum (fun j _ => hj j ω)).trans
        ((credit_sum (w ω) (hw ω) d).le.trans (hz ω))

/-- For the sign alone, 3.040 at the starting octave suffices.
The hypotheses on B are deterministic. -/
theorem gap {B C : ℕ → Phase → ℝ}
    (hstart : ∀ s, 3.040 ≤ B 0 s)
    (hdrop : ∀ k s, ∃ d : Audit.Scale k, B k s - B (k+1) s ≤ d.loss)
    (hcost : ∀ k s, B k s ≤ C k s) :
    ∀ k s, 3.000117 ≤ C k s := by
  intro k s
  have h : 3.040 - Audit.reserve 0 + Audit.reserve k ≤ B k s := by
    induction k with
    | zero => linarith [hstart s]
    | succ k ih =>
      obtain ⟨d,hd⟩ := hdrop k s
      linarith [hd.trans d.loss_le, Audit.telescope k]
  have ht : 0 ≤ Audit.reserve k := by unfold Audit.reserve; positivity
  have hr : Audit.reserve 0 < 0.039883 := by norm_num [Audit.reserve]
  linarith [hcost k s]

end OracleCount.Cart.Spine
