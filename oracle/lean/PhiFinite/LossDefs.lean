module

public import PhiFinite.OneSide
import Mathlib.Tactic

/-! # The loss at a maximum: definitions

Section 4 of `oracle/notes/phi-law-finite.md`. Everything is about steps s : ℕ → ℝ and their sums
`psum s j`. The drift is the sequence μ + g, the fixed end x after n steps is `bridge n x g`. Both
are functions of the free path g, so no conditional law is needed. `loss r m s n` has the coarse
times j ≡ r mod 2 and the floor m. The even start of the note is r = 0. The odd start at the height
o ≥ 0 over the level is r = 1 with the floor m = -o. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- The steps of g with the end moved to x after n steps. -/
def bridge (n : ℕ) (x : ℝ) (g : ℕ → ℝ) (l : ℕ) : ℝ := g l + (x - psum g n) / n

/-- The path g outside the window [a, a+n), the same increment over the window, and inside the
bridge made from the new path h. `bend a n g 0` is the straight inside. -/
def bend (a n : ℕ) (g h : ℕ → ℝ) (l : ℕ) : ℝ :=
  if a ≤ l ∧ l < a + n then bridge n (psum g (a+n) - psum g a) h (l - a) else g l

/-- The maximum of m and of the sums at all times j ≤ n. -/
def top (m : ℝ) (s : ℕ → ℝ) (n : ℕ) : ℝ := (Finset.range (n+1)).fold max m (psum s)

/-- The maximum of m and of the sums at the times j ≤ n with j % 2 = r. -/
def topPar (r : ℕ) (m : ℝ) (s : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((Finset.range (n+1)).filter fun j => j % 2 = r).fold max m (psum s)

/-- The loss if only the times j % 2 = r are allowed. -/
def loss (r : ℕ) (m : ℝ) (s : ℕ → ℝ) (n : ℕ) : ℝ := top m s n - topPar r m s n

/-- γ₂ = (2π)^(-1/2) Σ (-1)^(k+1)/√k, in pairs, since the series does not converge absolutely. -/
def gammaTwo : ℝ := (∑' j : ℕ, (1 / √(2*j+1) - 1 / √(2*j+2))) / √(2 * Real.pi)

/-- The walk is above m at some time j ≤ n. -/
def Live (m : ℝ) (s : ℕ → ℝ) (n : ℕ) : Prop := ∃ j ≤ n, m < psum s j

/-- The first time above m. It is used only if there is one. -/
def firstUp (m : ℝ) (s : ℕ → ℝ) : ℕ := sInf {j | m < psum s j}

/-- The error q(n, y) of (4.2) without its constant, also for n = 0. The minimum in the note is not
needed, since the second term there is the smaller one for n ≥ 1. -/
def gapErr (n : ℕ) (y : ℝ) : ℝ := (1 + |y| / √(max n 1 : ℕ)) / √(max n 1 : ℕ)

/-- The mean error after the first passage: q(n-τ, x-S_τ) on the event that there is one. -/
def passErr (m x : ℝ) (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  open scoped Classical in
  let s := bridge n x g
  if Live m s n then gapErr (n - firstUp m s) (x - psum s (firstUp m s)) else 0

/-- The overshoot x - m, if the first passage is at the last time n and n is odd. Then there is no
later even time. -/
def lastErr (m x : ℝ) (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  open scoped Classical in
  let s := bridge n x g
  if Odd n ∧ Live m s n ∧ firstUp m s = n then x - m else 0

/-! ## Maxima -/

variable {r n j : ℕ} {m c : ℝ} {s : ℕ → ℝ}

theorem top_le_iff : top m s n ≤ c ↔ m ≤ c ∧ ∀ j ≤ n, psum s j ≤ c := by
  simp only [top, Finset.fold_max_le, Finset.mem_range, Nat.lt_succ_iff]

theorem topPar_le_iff : topPar r m s n ≤ c ↔ m ≤ c ∧ ∀ j ≤ n, j % 2 = r → psum s j ≤ c := by
  simp only [topPar, Finset.fold_max_le, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    and_imp]

theorem floor_le_top (m : ℝ) (s : ℕ → ℝ) (n : ℕ) : m ≤ top m s n := (top_le_iff.mp le_rfl).1

theorem le_top (h : j ≤ n) : psum s j ≤ top m s n := (top_le_iff.mp le_rfl).2 j h

theorem floor_le_topPar (r : ℕ) (m : ℝ) (s : ℕ → ℝ) (n : ℕ) : m ≤ topPar r m s n :=
  (topPar_le_iff.mp le_rfl).1

theorem le_topPar (h : j ≤ n) (hr : j % 2 = r) : psum s j ≤ topPar r m s n :=
  (topPar_le_iff.mp le_rfl).2 j h hr

theorem topPar_le_top (r : ℕ) (m : ℝ) (s : ℕ → ℝ) (n : ℕ) : topPar r m s n ≤ top m s n :=
  topPar_le_iff.mpr ⟨floor_le_top m s n, fun _ h _ => le_top h⟩

/-- The maximum is the floor or the value at some time. -/
theorem top_cases (m : ℝ) (s : ℕ → ℝ) (n : ℕ) : top m s n = m ∨ ∃ j ≤ n, top m s n = psum s j := by
  by_contra! h
  have h1 : m < top m s n := lt_of_le_of_ne (floor_le_top m s n) (Ne.symm h.1)
  have h2 : top m s n < top m s n := by
    refine (Finset.fold_max_lt _).mpr ⟨h1, fun j hj => ?_⟩
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact lt_of_le_of_ne (le_top hj') (Ne.symm (h.2 j hj'))
  exact h2.false

/-- The maximum over the floor and some times, as a function of both. -/
theorem fold_measurable (I : Finset ℕ) :
    Measurable fun p : ℝ × (ℕ → ℝ) => I.fold max p.1 (psum p.2) := by
  induction I using Finset.induction_on with
  | empty => simpa using measurable_fst
  | insert j I hj ih =>
    simp only [Finset.fold_insert hj]
    exact ((MeshExcess.psum_measurable j).comp measurable_snd).max ih

theorem top_measurable (m : ℝ) (n : ℕ) : Measurable fun s => top m s n :=
  (fold_measurable _).comp (measurable_const.prodMk measurable_id)

theorem topPar_measurable (r : ℕ) (m : ℝ) (n : ℕ) : Measurable fun s => topPar r m s n :=
  (fold_measurable _).comp (measurable_const.prodMk measurable_id)

theorem loss_nonneg (r : ℕ) (m : ℝ) (s : ℕ → ℝ) (n : ℕ) : 0 ≤ loss r m s n :=
  sub_nonneg.mpr (topPar_le_top r m s n)

theorem loss_measurable (r n : ℕ) : Measurable fun p : ℝ × (ℕ → ℝ) => loss r p.1 p.2 n :=
  (fold_measurable _).sub (fold_measurable _)

theorem loss_meas (r : ℕ) (m : ℝ) (n : ℕ) : Measurable fun s => loss r m s n :=
  (loss_measurable r n).comp (measurable_const.prodMk measurable_id)

/-- The loss is at most c if the coarse maximum with c is above all sums. -/
theorem loss_le (hc : 0 ≤ c) (h : ∀ j ≤ n, psum s j ≤ topPar r m s n + c) : loss r m s n ≤ c :=
  sub_le_iff_le_add'.mpr (top_le_iff.mpr ⟨by linarith [floor_le_topPar r m s n], h⟩)

/-- A higher floor lowers the loss. -/
theorem loss_anti (r : ℕ) {m m' : ℝ} (h : m ≤ m') (s : ℕ → ℝ) (n : ℕ) :
    loss r m' s n ≤ loss r m s n := by
  refine loss_le (loss_nonneg r m s n) fun j hj => ?_
  have h1 : topPar r m s n ≤ topPar r m' s n :=
    topPar_le_iff.mpr ⟨h.trans (floor_le_topPar r m' s n), fun _ => le_topPar⟩
  have h2 : psum s j ≤ top m s n := le_top hj
  rw [loss]; linarith

/-- The sums up to n depend on the first n steps only. -/
theorem psum_congr {s s' : ℕ → ℝ} (h : ∀ l < n, s l = s' l) (hj : j ≤ n) : psum s j = psum s' j :=
  Finset.sum_congr rfl fun l hl => h l ((Finset.mem_range.mp hl).trans_le hj)

theorem topPar_congr (r : ℕ) (m : ℝ) {s s' : ℕ → ℝ} (h : ∀ l < n, s l = s' l) :
    topPar r m s n = topPar r m s' n :=
  Finset.fold_congr fun _ hj => psum_congr h
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))

theorem top_congr (m : ℝ) {s s' : ℕ → ℝ} (h : ∀ l < n, s l = s' l) : top m s n = top m s' n :=
  Finset.fold_congr fun _ hj => psum_congr h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- A floor below 0 has no effect on the maximum over all times. -/
theorem top_floor (hm : m ≤ 0) (s : ℕ → ℝ) (n : ℕ) : top m s n = top 0 s n := by
  have h0 : (0:ℝ) = psum s 0 := (MeshExcess.psum_zero s).symm
  refine le_antisymm (top_le_iff.mpr ⟨hm.trans (floor_le_top 0 s n), fun _ => le_top⟩)
    (top_le_iff.mpr ⟨?_, fun _ => le_top⟩)
  rw [h0]; exact le_top n.zero_le

theorem topPar_floor (hm : m ≤ 0) (s : ℕ → ℝ) (n : ℕ) : topPar 0 m s n = topPar 0 0 s n := by
  have h0 : (0:ℝ) = psum s 0 := (MeshExcess.psum_zero s).symm
  refine le_antisymm
    (topPar_le_iff.mpr ⟨hm.trans (floor_le_topPar 0 0 s n), fun _ => le_topPar⟩)
    (topPar_le_iff.mpr ⟨?_, fun _ => le_topPar⟩)
  rw [h0]; exact le_topPar n.zero_le rfl

theorem loss_floor (hm : m ≤ 0) (s : ℕ → ℝ) (n : ℕ) : loss 0 m s n = loss 0 0 s n := by
  rw [loss, loss, top_floor hm, topPar_floor hm]

/-- The loss depends on the first n steps only. -/
theorem loss_congr (r : ℕ) (m : ℝ) {s s' : ℕ → ℝ} (h : ∀ l < n, s l = s' l) :
    loss r m s n = loss r m s' n := by rw [loss, loss, top_congr m h, topPar_congr r m h]

/-! ## The bridge and the inside of a window -/

theorem psum_add (s : ℕ → ℝ) (i j : ℕ) : psum s (i+j) = psum s i + psum (fun l => s (i+l)) j :=
  Finset.sum_range_add _ _ _

theorem bridge_psum (n : ℕ) (x : ℝ) (g : ℕ → ℝ) (j : ℕ) :
    psum (bridge n x g) j = psum g j + j * ((x - psum g n) / n) := by
  simp only [psum, bridge, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]

theorem bridge_end {n : ℕ} (hn : 0 < n) (x : ℝ) (g : ℕ → ℝ) : psum (bridge n x g) n = x := by
  have : (n:ℝ) ≠ 0 := by positivity
  rw [bridge_psum]; field_simp; ring

theorem bridge_measurable (n : ℕ) (x : ℝ) : Measurable (bridge n x) := by
  have := MeshExcess.psum_measurable n
  unfold bridge; fun_prop

/-- Inside of the window the path is the bridge. -/
theorem bend_in (a n : ℕ) (g h : ℕ → ℝ) {j : ℕ} (hj : j ≤ n) :
    psum (bend a n g h) (a+j) = psum g a + psum (bridge n (psum g (a+n) - psum g a) h) j := by
  rw [psum_add]
  congr 1
  · refine Finset.sum_congr rfl fun l hl => ?_
    have := Finset.mem_range.mp hl
    exact ite_eq_right (by omega)
  · refine Finset.sum_congr rfl fun l hl => ?_
    have := Finset.mem_range.mp hl
    exact (ite_eq_left (by omega)).trans (by rw [Nat.add_sub_cancel_left])

/-- The path outside the window does not change. -/
theorem bend_out (a n : ℕ) (g h : ℕ → ℝ) {j : ℕ} (hj : j ≤ a ∨ a + n ≤ j) :
    psum (bend a n g h) j = psum g j := by
  have h1 (j : ℕ) (hj : j ≤ a) : psum (bend a n g h) j = psum g j := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have := Finset.mem_range.mp hl
    exact ite_eq_right (by omega)
  rcases hj with hj | hj
  · exact h1 j hj
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine Finset.sum_congr rfl fun l hl => ?_
      exact ite_eq_right (by omega)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [psum_add, psum_add g, bend_in a n g h le_rfl, bridge_end hn, add_sub_cancel]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      exact ite_eq_right (by omega)

/-- A bend of a bridge at the time k is a bridge from the height at k to the end. -/
theorem bridge_bend {k n : ℕ} (hk : k ≤ n) (x : ℝ) (g h : ℕ → ℝ) {j : ℕ} (hj : j ≤ n - k) :
    psum (bridge n x (bend k (n-k) g h)) (k+j) = psum (bridge n x g) k +
      psum (bridge (n-k) (x - psum (bridge n x g) k) h) j := by
  rcases Nat.eq_zero_or_pos (n-k) with h0 | h0
  · obtain rfl : j = 0 := by omega
    rw [add_zero, MeshExcess.psum_zero, add_zero, bridge_psum, bridge_psum,
      bend_out _ _ _ _ (.inl le_rfl), bend_out _ _ _ _ (.inr (by omega))]
  · have h1 : ((n-k : ℕ):ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    have h2 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h3 : ((n-k : ℕ):ℝ) = n - k := Nat.cast_sub hk
    have h4 : (n:ℝ) - k ≠ 0 := h3 ▸ h1
    rw [bridge_psum, bend_in _ _ _ _ hj, bend_out _ _ _ _ (.inr (by omega))]
    simp only [bridge_psum]
    rw [show k + (n-k) = n by omega, h3]
    push_cast
    field_simp
    ring

end OracleCount.PhiFinite
