module

public import CantorBins.SmoothBest
import Mathlib.Tactic

/-!
# Two best histograms with the same contents are close

`top_close`: for densities with a small slope and the distance `δ`, the knots of two best histograms
with the same contents have distances at most `3 δ`. The histograms between two histograms with the
same contents are histograms of the same sample, so the loss does not fall if we move from the
first to the second one, and also not in the other direction (`top_drive`). Then use `close_rows`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace CantorBins.Bumps
open TameBins
open FreeCuts (Knot below upto loss binLoss height)

variable {n : ℕ} {X : Fin n → ℝ} {g g' : ℝ → ℝ} {δ : ℝ} {s s' : List Knot} {z : Knot}
  {T T' : ℕ → ℝ} {m m' : ℕ → ℕ} {r r' : ℕ}

theorem Mild.prim_deriv (hg : Mild g) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (prim g) (g x) x := by
  refine intervalIntegral.integral_hasDerivAt_right hg.integrable.intervalIntegrable
    hg.integrable.aestronglyMeasurable.stronglyMeasurableAtFilter ?_
  have h1 : Tendsto (fun y => 1 / 100 * |y - x|) (𝓝 x) (𝓝 0) := by
    have : Continuous fun y : ℝ => 1 / 100 * |y - x| := by fun_prop
    simpa using this.tendsto x
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
    (.of_forall fun _ => norm_nonneg _) ?_ h1)
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact hg.slope y (Ioo_subset_Icc_self hy) x (Ioo_subset_Icc_self hx)

theorem prim_sub (hg : Integrable g) (a b : ℝ) : ∫ x in a..b, g x = prim g b - prim g a := by
  rw [prim, prim, intervalIntegral.integral_interval_sub_left hg.intervalIntegrable
    hg.intervalIntegrable]

/-- The derivative of the loss of a bin, if the ends move. -/
theorem push_deriv {a b c d q : ℝ} (hab : a < b)
    (ha : HasDerivAt (fun t => prim g (a + t * c)) (g a * c) 0)
    (hb : HasDerivAt (fun t => prim g (b + t * d)) (g b * d) 0) (hg : Integrable g) :
    HasDerivAt (fun t : ℝ => (b + t * d - (a + t * c))⁻¹ *
      (q * (q - 2 * (prim g (b + t * d) - prim g (a + t * c))))) (push g a b q c d) 0 := by
  have hl : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have line (a c : ℝ) : HasDerivAt (fun t : ℝ => a + t * c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add a
  have h1 := ((line b d).fun_sub (line a c)).fun_inv (by simpa using hl)
  have h2 := h1.fun_mul ((((hb.fun_sub ha).const_mul 2).const_sub q).const_mul q)
  convert h2 using 1
  simp only [zero_mul, add_zero, push, mean, prim_sub hg]
  field_simp
  ring

theorem top_drive (h : Top g X (row T m r)) (h' : IsHist (Icc 0 1) X (row T' m r)) (hg : Mild g)
    (h0 : T 0 = 0) (h1 : T r = 1) (h0' : T' 0 = 0) (h1' : T' r = 1) :
    0 ≤ drive g T T' (part n m) r := by
  obtain ⟨a0, a1, a2, a3⟩ := hist_row.1 h.1
  obtain ⟨-, -, b2, b3⟩ := hist_row.1 h'
  have mono {i j : ℕ} (hij : i < j) (hj : j ≤ r) : T i < T j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with k | rfl
      exacts [(ih k (by omega)).trans (a2 j (by omega)).1, (a2 i (by omega)).1]
  set d : ℕ → ℝ := fun i => T' i - T i with hd
  set φ : ℝ → ℝ := fun t => ∑ i ∈ Finset.range r,
    (T (i + 1) + t * d (i + 1) - (T i + t * d i))⁻¹ * (part n m i * (part n m i -
      2 * (prim g (T (i + 1) + t * d (i + 1)) - prim g (T i + t * d i))))
  -- between two histograms with the same counts are histograms
  have path {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : loss g n (row T m r) ≤ φ t := by
    have e (i : ℕ) : T i + t * d i = (1 - t) * T i + t * T' i := by rw [hd]; ring
    have lt (i : ℕ) (hi : i < r) : T i + t * d i < T (i + 1) + t * d (i + 1) := by
      rw [e, e]
      have k1 := (a2 i hi).1
      have k2 := (b2 i hi).1
      rcases ht.1.eq_or_lt with rfl | h
      · linarith
      · nlinarith [mul_le_mul_of_nonneg_left k1.le (sub_nonneg.2 ht.2), mul_lt_mul_of_pos_left k2 h]
    have hh : IsHist (Icc 0 1) X (row (fun i => T i + t * d i) m r) := by
      refine hist_row.2 ⟨a0, a1, fun i hi => ⟨lt i hi, (a2 i hi).2⟩, fun i hi => ?_⟩
      obtain ⟨⟨k1, k2⟩, k3, k4⟩ := a3 i hi
      obtain ⟨⟨l1, l2⟩, l3, l4⟩ := b3 i hi
      have hs := sub_nonneg.2 ht.2
      have u : T i + t * d i ≤ max (T i) (T' i) := by
        rw [e]
        nlinarith [mul_le_mul_of_nonneg_left (le_max_left (T i) (T' i)) hs,
          mul_le_mul_of_nonneg_left (le_max_right (T i) (T' i)) ht.1]
      have l : min (T i) (T' i) ≤ T i + t * d i := by
        rw [e]
        nlinarith [mul_le_mul_of_nonneg_left (min_le_left (T i) (T' i)) hs,
          mul_le_mul_of_nonneg_left (min_le_right (T i) (T' i)) ht.1]
      have um {x y : ℝ} (h : x ≤ y) : upto X x ≤ upto X y :=
        Finset.card_le_card fun _ => by simp; exact fun hi => hi.trans h
      refine ⟨⟨(le_min k1 l1).trans l, u.trans (max_le k2 l2)⟩, (FreeCuts.below_mono X u).trans ?_,
        le_trans ?_ (um l)⟩
      · rcases max_choice (T i) (T' i) with h | h <;> rw [h] <;> assumption
      · rcases min_choice (T i) (T' i) with h | h <;> rw [h] <;> assumption
    refine (h.2 _ hh).trans_eq ?_
    rw [loss_row]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Gap.bin_eq _ _ _ _ (lt i (Finset.mem_range.1 hi)), prim_sub hg.integrable]
    rfl
  have e0 : φ 0 = loss g n (row T m r) := by
    rw [loss_row]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Gap.bin_eq _ _ _ _ (a2 i (Finset.mem_range.1 hi)).1, prim_sub hg.integrable]
    simp only [zero_mul, add_zero]; rfl
  have hP (i : ℕ) (hi : i ≤ r) :
      HasDerivAt (fun t => prim g (T i + t * d i)) (g (T i) * d i) 0 := by
    by_cases hz : d i = 0
    · simp only [hz, mul_zero, add_zero]; exact hasDerivAt_const _ _
    · have hi0 : 0 < i := Nat.pos_of_ne_zero fun k => hz (by rw [hd, k]; simp [h0, h0'])
      have hir : i < r := lt_of_le_of_ne hi fun k => hz (by rw [hd, k]; simp [h1, h1'])
      have k := hg.prim_deriv (x := T i) ⟨h0 ▸ mono hi0 hi, h1 ▸ mono hir le_rfl⟩
      have l : HasDerivAt (fun t : ℝ => T i + t * d i) (d i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d i)).const_add (T i)
      exact HasDerivAt.comp (h₂ := prim g) (0 : ℝ) (by simpa using k) l
  have hφ : HasDerivAt φ (drive g T T' (part n m) r) 0 := HasDerivAt.fun_sum fun i hi =>
    have hi := Finset.mem_range.1 hi
    push_deriv (a2 i hi).1 (hP i hi.le) (hP (i + 1) hi) hg.integrable
  have hs : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 (drive g T T' (part n m) r)) :=
    hφ.tendsto_slope.mono_left (nhdsWithin_mono _ fun x (hx : 0 < x) => hx.ne')
  refine ge_of_tendsto hs ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [slope_def_field, sub_zero]
  exact div_nonneg (sub_nonneg.2 (e0.trans_le (path (Ioo_subset_Icc_self ht)))) ht.1.le

/-- **Two best histograms with the same contents are close.** -/
theorem top_close (hg : Mild g) (hg' : Mild g') (hn : 0 < n) (hδ : 0 ≤ δ)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, |g' x - g x| ≤ δ) (h : Top g X s) (h' : Top g' X s')
    (hc : contents s = contents s') : ∀ z ∈ s', ∃ y ∈ s, |z.1 - y.1| ≤ 3 * δ := by
  obtain ⟨p, t, rfl, -⟩ := h.1.exists_cons
  obtain ⟨p', t', rfl, -⟩ := h'.1.exists_cons
  obtain ⟨T, m, r, e⟩ := exists_row t p
  obtain ⟨T', m', r', e'⟩ := exists_row t' p'
  rw [e] at h hc ⊢
  rw [e'] at h' hc ⊢
  obtain ⟨rfl, hm⟩ := counts_eq (m := m) (m' := m')
    (by rw [(hist_row.1 h.1).1, (hist_row.1 h'.1).1])
    (fun i hi => h.strict hg hn hi) (fun i hi => h'.strict hg' hn hi) hc
  have er : row T' m' r = row T' m r := by
    have key : ∀ (r : ℕ) (T : ℕ → ℝ) (m m' : ℕ → ℕ), (∀ i ≤ r, m i = m' i) →
        row T m' r = row T m r := by
      intro r
      induction r with
      | zero => intro T m m' h; rw [row, row, h 0 le_rfl]
      | succ r ih =>
        intro T m m' h
        rw [row, row, h 0 (Nat.zero_le _), ih (fun i => T (i + 1)) (fun i => m (i + 1))
          (fun i => m' (i + 1)) fun i hi => h (i + 1) (by omega)]
    exact key r T' m m' hm
  rw [er] at h' ⊢
  obtain ⟨a0, a1⟩ := h.ends hg hn
  obtain ⟨b0, b1⟩ := h'.ends hg' hn
  have k := close_rows hg hg' hδ hd (h.isRow hg hn) (h'.isRow hg' hn)
    (top_drive h h'.1 hg a0 a1 b0 b1) (top_drive h' h.1 hg' b0 b1 a0 a1)
  intro z hz
  obtain ⟨i, hi, rfl⟩ := mem_row.1 hz
  exact ⟨(T i, m i), mem_row.2 ⟨i, hi, rfl⟩, k i hi⟩

/-- A best histogram has at most `n + 1` knots. -/
theorem Top.length_le (h : Top g X s) (hg : Mild g) (hn : 0 < n) : s.length ≤ n + 1 := by
  obtain ⟨p, t, rfl, -⟩ := h.1.exists_cons
  obtain ⟨T, m, r, e⟩ := exists_row t p
  rw [e] at h ⊢
  have l : ∀ (r : ℕ) (T : ℕ → ℝ) (m : ℕ → ℕ), (row T m r).length = r + 1 := by
    intro r
    induction r with
    | zero => exact fun _ _ => rfl
    | succ r ih => exact fun T m => by rw [row, List.length_cons, ih]
  have k : ∀ i ≤ r, i ≤ m i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => exact fun hi => (Nat.succ_le_succ (ih (by omega))).trans (h.strict hg hn hi)
  rw [l]
  have := k r le_rfl
  rw [(hist_row.1 h.1).2.1] at this
  omega

end CantorBins.Bumps
