import ShortBins.Counts
import ShortBins.Chains
import Mathlib.Tactic

/-! # Many bins isolate the observations

For every number of bins k between 2n + 2 and 1/w there is a partition with score at least
1/(n w), but for the observations near the right end (`isolate`). Start from the grid of width w and
join neighbouring empty bins. -/

open Set Finset
noncomputable section
namespace OracleCount.ShortBins
open ClosePair GeneralPilot

variable {n : ℕ} {w a b r : ℝ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)}

theorem gain_splits (X : Fin n → ℝ) : Splits (gain X) := by
  intro a m b h1 h2
  have h3 := sub_pos.mpr h1
  have h4 := sub_pos.mpr h2
  have e : sampleMass X a b = sampleMass X a m + sampleMass X m b := by
    rw [sampleMass_eq X h1.le, sampleMass_eq X h2.le, sampleMass_eq X (h1.trans h2).le]; ring
  simp only [gain]
  rw [e, div_add_div _ _ h3.ne' h4.ne', div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [sq_nonneg (sampleMass X a m*(b-m) - sampleMass X m b*(m-a)), mul_pos h3 h4]

theorem gain_nonneg {e : ℝ × ℝ} (h : e.1 ≤ e.2) : 0 ≤ gain X e :=
  div_nonneg (sq_nonneg _) (by linarith)

theorem pts_add (h1 : a ≤ r) (h2 : r ≤ b) : (pts X a b:ℝ) = pts X a r + pts X r b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pts, inside]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : sampleMass X a b = sampleMass X a r + sampleMass X r b := by
    rw [sampleMass_eq X h1, sampleMass_eq X h2, sampleMass_eq X (h1.trans h2)]; ring
  rw [mass_pts, mass_pts, mass_pts] at e
  field_simp at e; exact e

/-- Join empty neighbours. -/
theorem Chain.compress (h : Chain w a b l) (hw : 0 < w) : l = [] ∨ ∃ r l', w ≤ r - a ∧ Chain w r b l' ∧
    l'.length + 1 ≤ 2*pts X a b + (if pts X a r = 0 then 1 else 0) ∧ total (gain X) l ≤ total (gain X) ((a, r)::l') ∧
    cap w l ≤ cap w ((a, r)::l') := by
  induction h with
  | nil a => exact .inl rfl
  | @cons a r b l h t ih =>
    refine .inr ?_
    have hr := t.le hw.le
    have e : pts X a b = pts X a r + pts X r b := by
      exact_mod_cast pts_add (X := X) (show a ≤ r by linarith) hr
    rcases ih with rfl | ⟨s, l', h1, h2, h3, h4, h5⟩
    · refine ⟨r, [], h, t, ?_, le_rfl, le_rfl⟩
      simp only [List.length_nil]; split_ifs <;> omega
    · by_cases hs : pts X a r = 0 ∧ pts X r s = 0
      · have e2 : pts X a s = 0 := by
          have := pts_add (X := X) (show a ≤ r by linarith) (show r ≤ s by linarith)
          rw [hs.1, hs.2] at this; exact_mod_cast this
        refine ⟨s, l', by linarith, h2, ?_, ?_, ?_⟩
        · rw [hs.2, ite_eq_left rfl] at h3
          rw [e2, ite_eq_left rfl]; omega
        · have z (u v : ℝ) (huv : pts X u v = 0) : gain X (u, v) = 0 := by
            simp only [gain, mass_pts, huv]; simp
          rw [total_cons, z _ _ hs.2] at h4
          rw [total_cons, total_cons, z _ _ hs.1, z _ _ e2]; linarith
        · have h6 : ⌊(r-a)/w⌋₊ + ⌊(s-r)/w⌋₊ ≤ ⌊(s-a)/w⌋₊ := by
            have h7 : (s-a)/w = (r-a)/w + (s-r)/w := by ring
            rw [h7]
            have g1 := Nat.floor_le (show 0 ≤ (r-a)/w from div_nonneg (by linarith) hw.le)
            have g2 := Nat.floor_le (show 0 ≤ (s-r)/w from div_nonneg (by linarith) hw.le)
            exact Nat.le_floor (by push_cast; linarith)
          simp only [cap, List.map_cons, List.sum_cons] at h5 ⊢
          omega
      · refine ⟨r, (r, s)::l', h, .cons h1 h2, ?_, ?_, ?_⟩
        · simp only [List.length_cons]
          split_ifs at h3 ⊢ <;> omega
        · rw [total_cons, total_cons]; linarith
        · simp only [cap, List.map_cons, List.sum_cons] at h5 ⊢; omega

/-- m bins of width w and one more. -/
theorem grid (hw : 0 < w) : ∀ (m : ℕ) (a b : ℝ), (m+1)*w ≤ b - a → ∃ l, Chain w a b l ∧
    l.length = m+1 ∧ (pts X a (a+m*w):ℝ)/(n^2*w) ≤ total (gain X) l := by
  intro m
  induction m with
  | zero =>
    intro a b h
    refine ⟨[(a, b)], .cons (by simpa using h) (.nil _), rfl, ?_⟩
    have e : pts X a (a+(0:ℕ)*w) = 0 := by
      rw [pts, card_eq_zero, inside, filter_eq_empty_iff]
      intro i _ hi
      simp only [Nat.cast_zero, zero_mul, add_zero] at hi; linarith [hi.1, hi.2]
    have h0 : w ≤ b - a := by simpa using h
    have := gain_nonneg (X := X) (e := (a, b)) (by simp only; linarith)
    rw [e]; simpa using this
  | succ m ih =>
    intro a b h
    push_cast at h
    obtain ⟨l, h1, h2, h3⟩ := ih (a+w) b (by linarith)
    refine ⟨(a, a+w)::l, .cons (by linarith) h1, by simp [h2], ?_⟩
    rw [total_cons]
    have e : a+(m+1:ℕ)*w = a+w+m*w := by push_cast; ring
    rw [e, pts_add (X := X) (r := a+w) (by linarith) (by nlinarith [show (0:ℝ) ≤ m*w by positivity]), add_div]
    have h4 : (pts X a (a+w):ℝ)/(n^2*w) ≤ gain X (a, a+w) := by
      simp only [gain, mass_pts]
      rw [div_pow, div_div, show a+w-a = w by ring]
      gcongr
      have : pts X a (a+w) ≤ pts X a (a+w)^2 := Nat.le_self_pow two_ne_zero _
      exact_mod_cast this
    linarith

/-- **A partition that isolates the observations.** -/
theorem isolate (hw : 0 < w) (X : Fin n → ℝ) {k : ℕ} (h1 : 2*n+2 ≤ k) (h2 : k*w ≤ 1) :
    ∃ l, Chain w 0 1 l ∧ l.length = k ∧ (pts X 0 (1-2*w):ℝ)/(n^2*w) ≤ total (gain X) l := by
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h0 : (0:ℝ) ≤ 1/w := by positivity
  have hM : k ≤ ⌊1/w⌋₊ := Nat.le_floor (by rwa [le_div_iff₀ hw])
  obtain ⟨m, hm⟩ : ∃ m, ⌊1/w⌋₊ = m+1 := ⟨⌊1/w⌋₊-1, by omega⟩
  have f1 := Nat.floor_le h0
  have f2 := Nat.lt_floor_add_one (1/w)
  rw [hm, le_div_iff₀ hw] at f1
  rw [hm, div_lt_iff₀ hw] at f2
  push_cast at f1 f2
  obtain ⟨l, a1, a2, a3⟩ := grid (X := X) hw m 0 1 (by linarith)
  rcases a1.compress (X := X) hw with rfl | ⟨r, l', b1, b2, b3, b4, b5⟩
  · simp at a2
  have c1 : l'.length + 1 ≤ k := by
    have := pts_le X 0 1
    split_ifs at b3 <;> omega
  have c2 : k ≤ cap w ((0, r)::l') := by
    have := (a1.cap_ge hw).2
    omega
  obtain ⟨l₂, d1, d2, d3⟩ := (Chain.cons b1 b2).refine hw (gain_splits X) k (by simpa using c1) c2
  refine ⟨l₂, d1, d2, ?_⟩
  refine le_trans ?_ (a3.trans (b4.trans d3))
  have : (pts X 0 (1-2*w):ℝ) ≤ pts X 0 (0+m*w) := by
    exact_mod_cast pts_mono le_rfl (by linarith)
  gcongr

end OracleCount.ShortBins
