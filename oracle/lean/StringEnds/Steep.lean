import TautString

/-! # The string near an end where the density falls to zero

If fewer than nε observations are to the right of a, the string turns only down there. So either it is a
line on [1-k,1], or its slope is at least ε/k from a to 1-k (`end_steep`). The same holds for the
histogram. This is a statement about every sample. -/

open MeasureTheory Set
open scoped Topology
noncomputable section
namespace OracleCount.StringEnds
open OracleCount.TautString

variable {n : ℕ} {X : Fin n → ℝ} {ε a k x : ℝ} {B : Bins} {v : ℝ × ℝ → ℝ} {m i : ℕ} {t w : ℕ → ℝ}
  {S : ℝ → ℝ}

theorem cdf_le_one (X : Fin n → ℝ) (x : ℝ) : upCdf X x ≤ 1 := by
  unfold upCdf
  refine div_le_one_of_le₀ ?_ n.cast_nonneg
  calc _ ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
    _ = n := by simp

/-- The string is never above 1. -/
theorem knot_le_one (T : Taut (upCdf X) (loCdf X) S ε m t w) (hS : S 1 = 1) (hε : 0 < ε) :
    ∀ j ≤ m, S (t j) ≤ 1 := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (m+1)) (fun j => S (t j)) ⟨0, by simp⟩
  have hj : j ≤ m := by simpa [Nat.lt_succ_iff] using hj
  have hmax (i) (hi : i ≤ m) : S (t i) ≤ S (t j) := hmax i (by simpa [Nat.lt_succ_iff] using hi)
  suffices h : S (t j) ≤ 1 from fun i hi => (hmax i hi).trans h
  rcases hj.eq_or_lt with rfl | hj
  · rw [T.one, hS]
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · rw [T.zero, T.left.1]; exact cdf_le_one _ _
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  have h1 := T.lin i (by omega) (t (i+1)) ⟨(T.lt i (by omega)).le, le_rfl⟩
  have h2 := T.lin (i+1) hj (t (i+1+1)) ⟨(T.lt (i+1) hj).le, le_rfl⟩
  have h3 := hmax i (by omega)
  have h4 := hmax (i+1+1) hj
  have h5 := T.lt i (by omega)
  have h6 := T.lt (i+1) hj
  simp only [Nat.succ_eq_add_one] at h3 h4 ⊢
  have h7 : 0 ≤ w i := by
    by_contra hn
    nlinarith [mul_pos (neg_pos.2 (not_le.1 hn)) (sub_pos.2 h5)]
  have h8 : w (i+1) ≤ 0 := by
    by_contra hn
    nlinarith [mul_pos (not_le.1 hn) (sub_pos.2 h6)]
  rcases T.turn i hj with h | h
  · linarith [h.1]
  · rw [h.2]; linarith [cdf_le_one X (t (i+1))]

/-- To the right of a the string turns only down. -/
theorem turns_down (T : Taut (upCdf X) (loCdf X) S ε m t w) (hS : S 1 = 1) (hε : 0 < ε)
    (hE : 1 - loCdf X a < ε) (hi : i+1 < m) (ha : a ≤ t (i+1)) :
    w (i+1) < w i ∧ S (t (i+1)) = upCdf X (t (i+1)) - ε := by
  rcases T.turn i hi with h | h
  · have h1 := knot_le_one T hS hε (i+1) hi.le
    have h2 := loCdf_mono X ha
    linarith [h.2]
  · exact h

/-- The slopes there are at least the last one. -/
theorem last_least (T : Taut (upCdf X) (loCdf X) S ε m t w) (hS : S 1 = 1) (hε : 0 < ε)
    (hE : 1 - loCdf X a < ε) : ∀ d i, i + d + 1 = m → a ≤ t (i+1) → w (m-1) ≤ w i := by
  intro d
  induction d with
  | zero => intro i hi _; exact (congrArg w (by omega : m-1 = i)).le
  | succ d ih =>
    intro i hi ha
    have h1 := turns_down T hS hε hE (by omega : i+1 < m) ha
    exact (ih (i+1) (by omega) (ha.trans (T.mono (Nat.le_succ _)))).trans h1.1.le

/-- **The string near the end**, for every sample. -/
theorem end_steep (hs : IsString X ε B v) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hn : 0 < n) (hε : 0 < ε)
    (h0 : 0 ≤ a) (hk : 0 < k) (hak : a < 1-k) (hE : 1 - loCdf X a < ε) {T : ℝ → ℝ}
    (hT : T = stepFn B v ∨ T = tautHist X B v) :
    (∃ c, ∀ x ∈ Ico (1-k) 1, T x = c) ∨ ∀ x ∈ Ico a (1-k), ε/k ≤ T x := by
  obtain ⟨m, t, R, hB, hB'⟩ := hs.taut hX hn hε.le
  set w : ℕ → ℝ := fun i => v (t i, t (i+1)) with hw
  have hS : path B v 1 = 1 := hs.last
  have hm := R.pos
  have hm1 : m - 1 + 1 = m := by omega
  have hval (i) (hi : i < m) (x) (hx : x ∈ Ico (t i) (t (i+1))) :
      T x = w i ∨ T x = tallMass X B v (t i, t (i+1))/(t (i+1) - t i) := by
    rcases hT with rfl | rfl
    · exact .inl (stepFn_eq hs.part v (hB i hi) hx)
    · exact .inr (stepFn_eq hs.part _ (hB i hi) hx)
  rcases le_or_gt (t (m-1)) (1-k) with hv | hv
  · left
    rcases hT with rfl | rfl
    · exact ⟨_, fun x hx => stepFn_eq hs.part v (hB (m-1) (by omega))
        ⟨hv.trans hx.1, by rw [hm1, R.one]; exact hx.2⟩⟩
    · exact ⟨_, fun x hx => stepFn_eq hs.part _ (hB (m-1) (by omega))
        ⟨hv.trans hx.1, by rw [hm1, R.one]; exact hx.2⟩⟩
  · right
    have hm2 : m - 1 ≠ 0 := fun h => by rw [h, R.zero] at hv; linarith
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm2
    have hj : m = j+1+1 := by omega
    subst hj
    simp only [Nat.add_sub_cancel] at hv
    have h1 := turns_down R hS hε hE (by omega : j+1 < j+1+1) (hak.trans hv).le
    have h2 := R.lin (j+1) (by omega) (t (j+1+1)) ⟨(R.lt _ (by omega)).le, le_rfl⟩
    have hlast : ε/k ≤ w (j+1) := by
      rw [R.one, hS, h1.2] at h2
      have h3 := cdf_le_one X (t (j+1))
      have h4 := R.lt (j+1) (by omega)
      rw [R.one] at h4
      rw [div_le_iff₀ hk]
      have h5 : 0 ≤ w (j+1) := by
        by_contra hneg
        nlinarith [mul_pos (neg_pos.2 (not_le.1 hneg)) (sub_pos.2 h4)]
      nlinarith
    intro x hx
    obtain ⟨i, hi, h3, h4⟩ := R.exists_bin (x := x) ⟨h0.trans hx.1, by linarith [hx.2]⟩
    -- a bin that contains x and does not end at x
    obtain ⟨i, hi, h3, h4⟩ : ∃ i, i < j+1+1 ∧ t i ≤ x ∧ x < t (i+1) := by
      rcases h4.lt_or_eq with h4 | h4
      · exact ⟨i, hi, h3, h4⟩
      · have : i+1 < j+1+1 := by
          rcases (show i+1 ≤ j+1+1 from hi).lt_or_eq with h | h
          · exact h
          · rw [h, R.one] at h4; linarith [hx.2]
        exact ⟨i+1, this, h4.ge, h4.trans_lt (R.lt _ this)⟩
    have hij : i+1 < j+1+1 := by
      by_contra hn
      have : i = j+1 := by omega
      rw [this] at h3; linarith [hx.2]
    have h5 : w (j+1) ≤ w i := last_least R hS hε hE (j+1-i) i (by omega) (hx.1.trans h4.le)
    rcases hval i hi x ⟨h3, h4⟩ with e | e
    · rw [e]; exact hlast.trans h5
    · rw [e]
      have h6 := R.lt i hi
      have h7 := turns_down R hS hε hE hij (hx.1.trans h4.le)
      have h8 := R.lin i hi (t (i+1)) ⟨h6.le, le_rfl⟩
      rw [tallMass_eq R hX hB hB' hi, le_div_iff₀ (sub_pos.2 h6)]
      have h9 : topR w (j+1+1) i = 1 := by
        rw [topR, ite_eq_right (by omega), ite_eq_left h7.1]
      have h10 : -1 ≤ topL w i := by unfold topL; split_ifs <;> norm_num
      have h11 := mul_le_mul_of_nonneg_right (hlast.trans h5) (sub_pos.2 h6).le
      change _ ≤ path B v (t (i+1)) - path B v (t i) + (topR w (j+1+1) i + topL w i)*ε
      rw [h9]
      nlinarith

end OracleCount.StringEnds
