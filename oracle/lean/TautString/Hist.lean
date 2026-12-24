module

public import TautString.Tube
public import TautString.NoiseDefs

/-! # The histogram and the string

On a bin with length l the taut string histogram is the slope plus k ε/l. Here k is the sum of a
term for each end: 0 at 0 and 1, +1 if the bin is taller than its neighbour there, and -1 if it is
lower. So k = 2 at a peak and k = -2 at a dip. Interior vertices are observations. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString

variable {n m : ℕ} {X : Fin n → ℝ} {B : Bins} {v : ℝ × ℝ → ℝ} {ε x : ℝ} {t w : ℕ → ℝ} {S : ℝ → ℝ}

/-- The term of the right end of the bin i of m bins with slopes w. -/
def topR (w : ℕ → ℝ) (m i : ℕ) : ℝ := if i+1 = m then 0 else if w (i+1) < w i then 1 else -1

/-- The term of the left end. -/
def topL (w : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else if w (i-1) < w i then 1 else -1

theorem Taut.bin_eq {L U : ℝ → ℝ} (h : Taut L U S ε m t w) {i k : ℕ} (hi : i < m) (hk : k < m)
    (hx : x ∈ Icc (t i) (t (i+1))) (hy : x ∈ Icc (t k) (t (k+1))) :
    k = i ∨ (k = i+1 ∧ x = t (i+1)) ∨ (i = k+1 ∧ x = t i) := by
  rcases lt_trichotomy k i with h1 | h1 | h1
  · right; right
    have h2 := h.mono (show k+1 ≤ i by omega)
    have h3 : k + 1 = i := by
      by_contra h4
      have := h.strict (show k+1 < i by omega) (by omega)
      linarith [hx.1, hy.2]
    exact ⟨h3.symm, le_antisymm (hy.2.trans h2) hx.1⟩
  · exact .inl h1
  · right; left
    have h2 := h.mono (show i+1 ≤ k by omega)
    have h3 : i + 1 = k := by
      by_contra h4
      have := h.strict (show i+1 < k by omega) (by omega)
      linarith [hy.1, hx.2]
    exact ⟨h3.symm, le_antisymm hx.2 (h2.trans hy.1)⟩

/-- Sums over the bins in order. -/
theorem Taut.sum_bins {L U : ℝ → ℝ} (h : Taut L U S ε m t w) (hB : ∀ i < m, (t i, t (i+1)) ∈ B)
    (hB' : ∀ e ∈ B, ∃ i < m, e = (t i, t (i+1))) (φ : ℝ × ℝ → ℝ) :
    ∑ e ∈ B, φ e = ∑ i ∈ Finset.range m, φ (t i, t (i+1)) := by
  refine (Finset.sum_bij (fun i _ => (t i, t (i+1))) (fun i hi => hB i (Finset.mem_range.mp hi))
    (fun i hi j hj hij => ?_) (fun e he => ?_) fun _ _ => rfl).symm
  · have h1 := (Prod.ext_iff.mp hij).1
    simp only at h1
    rcases lt_trichotomy i j with h2 | h2 | h2
    · exact absurd h1 (h.strict h2 (Finset.mem_range.mp hi)).ne
    · exact h2
    · exact absurd h1 (h.strict h2 (Finset.mem_range.mp hj)).ne'
  · obtain ⟨i, hi, rfl⟩ := hB' e he
    exact ⟨i, Finset.mem_range.mpr hi, rfl⟩

/-- **The mass of a bin**, with the observations at its ends counted in the taller bin. -/
theorem tallMass_eq (h : Taut (upCdf X) (loCdf X) S ε m t (fun i => v (t i, t (i+1))))
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hB : ∀ i < m, (t i, t (i+1)) ∈ B)
    (hB' : ∀ e ∈ B, ∃ i < m, e = (t i, t (i+1))) {i : ℕ} (hi : i < m) :
    tallMass X B v (t i, t (i+1)) = S (t (i+1)) - S (t i) +
      (topR (fun i => v (t i, t (i+1))) m i + topL (fun i => v (t i, t (i+1))) i) * ε := by
  classical
  set w : ℕ → ℝ := fun i => v (t i, t (i+1)) with hw
  have hlt := h.lt i hi
  -- the masses up to the two ends
  let P : ℝ := if i+1 = m ∨ w (i+1) < w i then upCdf X (t (i+1)) else loCdf X (t (i+1))
  let Q : ℝ := if i = 0 ∨ w (i-1) < w i then loCdf X (t i) else upCdf X (t i)
  have hP : P = S (t (i+1)) + topR w m i * ε := by
    simp only [P, topR]
    by_cases h1 : i+1 = m
    · simp only [h1, true_or, ite_true, zero_mul, add_zero, h.one, h.right.1]
    · rcases h.turn i (by omega) with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · simp only [h1, h2.not_gt, or_self, ite_false, h3]; ring
      · simp only [h1, h2, or_true, ite_true, ite_false, h3]; ring
  have hQ : Q = S (t i) - topL w i * ε := by
    simp only [Q, topL]
    rcases i with _ | j
    · simp only [true_or, ite_true, zero_mul, sub_zero, h.zero, h.left.2]
    · simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, false_or, ite_false]
      rcases h.turn j hi with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · simp only [h2, ite_true, h3]; ring
      · simp only [h2.not_gt, ite_false, h3]; ring
  have key : tallMass X B v (t i, t (i+1)) = P - Q := by
    have hP' : P = (∑ k, if X k < t (i+1) ∨ X k = t (i+1) ∧ (i+1 = m ∨ w (i+1) < w i)
        then (1:ℝ) else 0) / n := by
      simp only [P, upCdf, loCdf]
      split_ifs with h1 <;> simp [h1, le_iff_lt_or_eq]
    have hQ' : Q = (∑ k, if X k < t i ∨ X k = t i ∧ ¬ (i = 0 ∨ w (i-1) < w i)
        then (1:ℝ) else 0) / n := by
      simp only [Q, upCdf, loCdf]
      split_ifs with h1 <;> simp [h1, le_iff_lt_or_eq]
    rw [hP', hQ', ← sub_div, ← Finset.sum_sub_distrib, tallMass]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hXk := hX k
    have hall : (∀ e' ∈ B, X k ∈ Icc e'.1 e'.2 → v e' ≤ v (t i, t (i+1))) ↔
        ∀ j < m, X k ∈ Icc (t j) (t (j+1)) → w j ≤ w i :=
      ⟨fun h1 j hj => h1 _ (hB j hj), fun h1 e he => by
        obtain ⟨j, hj, rfl⟩ := hB' e he; exact h1 j hj⟩
    simp only [hall]
    rcases lt_trichotomy (X k) (t i) with h1 | h1 | h1
    · simp [h1, h1.trans hlt, h1.not_ge]
    · have h2 : 0 < i := by
        rcases Nat.eq_zero_or_pos i with rfl | h2
        · rw [h.zero] at h1; linarith [hXk.1]
        · exact h2
      have h3 : (∀ j < m, X k ∈ Icc (t j) (t (j+1)) → w j ≤ w i) ↔ w (i-1) < w i := by
        have h4 := h.turn (i-1) (by omega)
        rw [Nat.sub_add_cancel h2] at h4
        have h5 : X k ∈ Icc (t (i-1)) (t (i-1+1)) := by
          rw [Nat.sub_add_cancel h2, h1]; exact ⟨h.mono (Nat.sub_le _ _), le_rfl⟩
        refine ⟨fun h6 => ?_, fun h6 j hj h7 => ?_⟩
        · have := h6 (i-1) (by omega) h5
          rcases h4 with h4 | h4
          · exact h4.1
          · exact (this.not_gt h4.1).elim
        · rcases h.bin_eq hi hj ⟨h1.ge, h1.le.trans hlt.le⟩ h7 with h8 | h8 | h8
          · rw [h8]
          · linarith [h8.2]
          · rw [show j = i-1 by omega]; exact h6.le
      have h9 : X k ∈ Icc (t i) (t (i+1)) := ⟨h1.ge, h1.le.trans hlt.le⟩
      have h10 : X k < t (i+1) := h1.le.trans_lt hlt
      have e1 := (and_iff_right h9).trans h3
      have e3 : (X k < t i ∨ X k = t i ∧ ¬ (i = 0 ∨ w (i-1) < w i)) ↔ ¬ w (i-1) < w i := by
        simp [h1, h2.ne']
      simp only [e1, e3, h10, true_or, ite_true]
      by_cases h11 : w (i-1) < w i <;> simp [h11]
    · rcases lt_trichotomy (X k) (t (i+1)) with h2 | h2 | h2
      · have h3 : ∀ j < m, X k ∈ Icc (t j) (t (j+1)) → w j ≤ w i := fun j hj h7 => by
          rcases h.bin_eq hi hj ⟨h1.le, h2.le⟩ h7 with h8 | h8 | h8
          · rw [h8]
          · linarith [h8.2]
          · linarith [h8.2]
        have h9 : X k ∈ Icc (t i) (t (i+1)) := ⟨h1.le, h2.le⟩
        simp only [h9, h2, h1.not_gt, h1.ne', true_and, true_or, false_and, or_self, ite_true,
          ite_false, sub_zero]
        exact ite_eq_left h3
      · have h2' : i + 1 < m := by
          rcases (show i+1 ≤ m from hi).eq_or_lt with h3 | h3
          · rw [h3, h.one] at h2; linarith [hXk.2]
          · exact h3
        have h3 : (∀ j < m, X k ∈ Icc (t j) (t (j+1)) → w j ≤ w i) ↔ w (i+1) < w i := by
          have h4 := h.turn i h2'
          have h5 : X k ∈ Icc (t (i+1)) (t (i+1+1)) := by
            rw [h2]; exact ⟨le_rfl, h.mono (Nat.le_succ _)⟩
          refine ⟨fun h6 => ?_, fun h6 j hj h7 => ?_⟩
          · have := h6 (i+1) h2' h5
            rcases h4 with h4 | h4
            · exact (this.not_gt h4.1).elim
            · exact h4.1
          · rcases h.bin_eq hi hj ⟨h1.le, h2.le⟩ h7 with h8 | h8 | h8
            · rw [h8]
            · rw [h8.1]; exact h6.le
            · linarith [h8.2]
        have h9 : X k ∈ Icc (t i) (t (i+1)) := ⟨h1.le, h2.le⟩
        have e1 := (and_iff_right h9).trans h3
        have e3 : (X k < t (i+1) ∨ X k = t (i+1) ∧ (i+1 = m ∨ w (i+1) < w i)) ↔
            w (i+1) < w i := by simp [h2, h2'.ne]
        simp only [e1, e3, h1.not_gt, h1.ne', false_and, or_self, ite_false, sub_zero]
      · have : X k ∉ Icc (t i) (t (i+1)) := fun h => h2.not_ge h.2
        simp [this, h2.not_gt, h2.ne', h1.not_gt, h1.ne']
  rw [key, hP, hQ]; ring

/-- **Interior vertices are observations.** -/
theorem IsString.vertex (h : IsString X ε B v) {e e' : ℝ × ℝ} (he : e ∈ B) (he' : e' ∈ B)
    (hee : e.2 = e'.1) : ∃ i, X i = e.2 := by
  by_contra! hne
  have h0 := h.part.proper e he
  have h1 := h.part.proper e' he'
  have hc : upCdf X e.2 = loCdf X e.2 := by
    unfold upCdf loCdf; congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [le_iff_lt_or_eq, hne i]
  obtain ⟨z, hz, hz1, hz2⟩ := ((upCdf_right X e.2).and
    (Ioo_mem_nhdsGT (show e.2 < e'.2 by rw [hee]; exact h1.2.1))).exists
  obtain ⟨y, hy, hy1, hy2⟩ := ((loCdf_left X e.2).and (Ioo_mem_nhdsLT h0.2.1)).exists
  have hzu : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hyu : y ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have a1 := path_bin h.part v he' (x := z) ⟨by linarith, hz2.le⟩
  have a2 := path_bin h.part v he (x := y) ⟨hy1.le, hy2.le⟩
  have a3 := path_bin h.part v he (x := e.2) ⟨h0.2.1.le, le_rfl⟩
  rw [← hee] at a1
  have b1 := h.high z hzu
  have b2 := h.low z hzu
  have b3 := h.high y hyu
  have b4 := h.low y hyu
  rw [hz.1] at b1; rw [hz.2] at b2; rw [hy.1] at b3; rw [hy.2] at b4
  rcases h.turn e he e' he' hee with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · have c1 : v e' * (z - e.2) ≤ 0 := by linarith
    have c2 : 0 ≤ v e * (e.2 - y) := by linarith
    have d1 := nonpos_of_mul_nonpos_left c1 (by linarith)
    have d2 := nonneg_of_mul_nonneg_left c2 (by linarith)
    linarith
  · have c1 : 0 ≤ v e' * (z - e.2) := by linarith
    have c2 : v e * (e.2 - y) ≤ 0 := by linarith
    have d1 := nonneg_of_mul_nonneg_left c1 (by linarith)
    have d2 := nonpos_of_mul_nonpos_left c2 (by linarith)
    linarith

end OracleCount.TautString
