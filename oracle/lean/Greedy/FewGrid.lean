import Greedy.FewTube

/-!
# The cuts of a greedy tree near one place

A start with j bins, halved again and again, has nominal ends at the multiples of a spacing g. If the
noise near these multiples is small, and grows slowly with the distance from y, then the cuts of the
tree follow the nominal ones up to an error of at most one. So a cut of the tree at y is close to a
multiple of g, or the noise there is at most of order g² (`grid_cut`).
-/

open MeasureTheory Set OracleCount GreedyStuck GreedyAffine GreedyLimits GreedyPool
noncomputable section
namespace GreedyFew

variable {n : ℕ} {b : ℝ} {X : Fin n → ℝ} {pick : GreedyStuck.Rule (List.ofFn X)}

/-- The noise near the multiples of g is small, seen from y. -/
def Quiet (b g ε ζ y : ℝ) (X : Fin n → ℝ) : Prop :=
  ∀ (i : ℕ) (c : Cut (List.ofFn X)), 0 ≤ c.x → c.x ≤ 1 → (∃ m : ℤ, |pos c - g*m| ≤ 1) →
    |pos c - y| ≤ 2^i*g+2 → |noiseAt b c - ζ| ≤ ε*(5/3)^i

theorem grid_cut (hb : 0 < b) (hn : 0 < n) (hp : Greedy (line b) pick) {g ε ζ y : ℝ} (hg : 2 ≤ g)
    (hε : 80*ε ≤ b*g) (H : Quiet b g ε ζ y X) (i : ℕ) :
    ∀ {l r : Cut (List.ofFn X)} (m : ℤ), 0 ≤ l.x → l.x < r.x → r.x ≤ 1 →
      |pos l - g*m| ≤ (5/6)^i → |pos r - g*(m+2^i)| ≤ (5/6)^i → ∀ k, ∀ d ∈ cuts pick k l r, pos d = y →
        (∃ m : ℤ, |y - g*m| ≤ 1) ∨ |noiseAt b d - ζ| ≤ ε + b*(g+2)^2/8 := by
  induction i with
  | zero =>
    intro l r m h0 h1 h2 hl hr k d hd hy
    right
    have hm := (hp.cuts_ok k h0 h1 h2).mem d hd
    have ht := tree_tube hb.le hn hp k h0 h1 h2 d hd
    have p1 := (pos_lt hn).mpr hm.1
    have p2 := (pos_lt hn).mpr hm.2
    rw [hy] at p1 p2
    simp only [pow_zero] at hl hr
    have hl' := abs_le.mp hl
    have hr' := abs_le.mp hr
    have q1 := H 0 l h0 (h1.le.trans h2) ⟨m, hl⟩ (by rw [abs_le]; constructor <;> linarith)
    have q2 := H 0 r (h0.trans h1.le) h2 ⟨m+1, by push_cast; exact hr⟩ (by rw [abs_le]; constructor <;> linarith)
    simp only [pow_zero, mul_one] at q1 q2
    exact ht.bound hb.le hn hm.1 hm.2 q1 q2 (by linarith)
  | succ i ih =>
    intro l r m h0 h1 h2 hl hr k d hd hy
    cases k with
    | zero => simp [cuts] at hd
    | succ k =>
    have hm := (hp.cuts_ok (k+1) h0 h1 h2).mem d hd
    have p1 := (pos_lt hn).mpr hm.1
    have p2 := (pos_lt hn).mpr hm.2
    rw [hy] at p1 p2
    set e : ℝ := (5/6)^(i+1) with he
    have he0 : 0 < e := by positivity
    have he1 : e ≤ 5/6 := by
      rw [he, pow_succ]; have : (5/6:ℝ)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
    have he2 : (5/6:ℝ)^i = 6/5*e := by rw [he, pow_succ]; ring
    have h2i : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
    have hG : 2 ≤ 2^i*g := by nlinarith
    have e2 : g*(m+2^(i+1)) = g*m + 2*(2^i*g) := by ring
    rw [e2] at hr
    have hl' := abs_le.mp hl
    have hr' := abs_le.mp hr
    have q1 := H (i+1) l h0 (h1.le.trans h2) ⟨m, by linarith⟩ (by
      rw [pow_succ, abs_le]; constructor <;> linarith)
    have q2 := H (i+1) r (h0.trans h1.le) h2 ⟨m+2^(i+1), by push_cast; rw [e2]; linarith⟩ (by
      rw [pow_succ, abs_le]; constructor <;> linarith)
    have hL : 2^i*g ≤ pos r - pos l := by linarith
    have hbg : 0 < b*g := by positivity
    have hs : ε*(5/3)^(i+1) ≤ b*g/80*(5/3)^(i+1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hee : (5/3:ℝ)^(i+1) = 2*2^i*e := by
      rw [he, show (2:ℝ)*2^i = 2^(i+1) by ring, ← mul_pow]; norm_num
    obtain ⟨c, hc, hc2⟩ := cut_near hb hn hp h0 h1 h2 (E := 2*(ε*(5/3)^(i+1))) (fun u hu => by
        have hu1 : 2*pos u = pos l + pos r := by unfold pos; rw [hu]; ring
        have q3 := H (i+1) u (by rw [hu]; linarith) (by rw [hu]; linarith) ⟨m+2^i, by
          push_cast; rw [mul_add, abs_le]; constructor <;> linarith⟩ (by
            rw [pow_succ, abs_le]; constructor <;> linarith)
        have a1 := abs_le.mp q1
        have a2 := abs_le.mp q2
        have a3 := abs_le.mp q3
        rw [abs_le]; constructor <;> linarith) (by
      have k1 : (2^i*g)^2 ≤ (pos r - pos l)^2 := pow_le_pow_left₀ (by positivity) hL 2
      have k2 := mul_le_mul_of_nonneg_left k1 hb.le
      have k3 : 8*(2*(b*g/80*(5/3)^(i+1))) < b*(2^i*g)^2 := by
        rw [hee]
        have : b*(2^i*g)^2 = b*g*2^i*(2^i*g) := by ring
        rw [this]
        have k4 : 0 < b*g*2^i := by positivity
        nlinarith
      linarith)
    have hc3 : |2*pos c - pos l - pos r| ≤ 2/5*e := by
      have k1 : b*(2^i*g) ≤ b*(pos r - pos l) := mul_le_mul_of_nonneg_left hL hb.le
      have k2 := mul_le_mul_of_nonneg_left k1 (abs_nonneg (2*pos c - pos l - pos r))
      have k3 : (0:ℝ) < b*(2^i*g) := by positivity
      refine le_of_mul_le_mul_right ?_ k3
      rw [hee] at hs hc2
      have : 2/5*e*(b*(2^i*g)) = 8*(2*(b*g/80*(2*2^i*e))) := by ring
      linarith
    have hc4 := abs_le.mp hc3
    obtain ⟨⟨h3, h4⟩, -, -⟩ := hp.cut l r c h0 h1 h2 hc
    have hc5 : |pos c - g*(m+2^i)| ≤ (5/6)^i := by
      rw [he2, mul_add, abs_le]; constructor <;> linarith
    simp only [cuts, hc, List.mem_append, List.mem_cons] at hd
    rcases hd with hd | rfl | hd
    · exact ih m h0 h3 (h4.le.trans h2) (by rw [he2]; linarith) hc5 k d hd hy
    · refine Or.inl ⟨m+2^i, ?_⟩
      rw [← hy]; push_cast
      exact hc5.trans (pow_le_one₀ (by norm_num) (by norm_num))
    · refine ih (m+2^i) (h0.trans h3.le) h4 h2 (by push_cast; exact hc5) ?_ k d hd hy
      push_cast
      rw [show g*(m+2^i+2^i) = g*m + 2*(2^i*g) by ring, he2]; linarith

/-- The same for all trees from j equal bins, where T/j is g times a power of two. -/
theorem tree_grid (hb : 0 < b) (hn : 0 < n) (hp : Greedy (line b) pick) {g ε ζ y : ℝ} (hg : 2 ≤ g)
    (hε : 80*ε ≤ b*g) (H : Quiet b g ε ζ y X) {i j : ℕ} (hj : 0 < j)
    (hgj : scale n = g*(j*2^i)) {d : Cut (List.ofFn X)} (hd : d ∈ treeCuts pick j) (hy : pos d = y) :
    (∃ m : ℤ, |y - g*m| ≤ 1) ∨ |noiseAt b d - ζ| ≤ ε + b*(g+2)^2/8 := by
  obtain ⟨s, hs, k, hk⟩ := hd
  obtain ⟨h1, h2, h3⟩ := mark_mem (X := List.ofFn X) hs
  have hj' : (j:ℝ) ≠ 0 := by positivity
  refine grid_cut hb hn hp hg hε H i (2^i*s) h1 h2 h3 ?_ ?_ k d hk hy
  · have : pos (mark (List.ofFn X) j s) - g*((2^i*s : ℤ):ℝ) = 0 := by
      unfold pos; rw [mark_x hj, hgj]; push_cast; field_simp; ring
    rw [this, abs_zero]; positivity
  · have : pos (mark (List.ofFn X) j (s+1)) - g*((2^i*s : ℤ)+2^i) = 0 := by
      unfold pos; rw [mark_x hj, hgj]; push_cast; field_simp; ring
    rw [this, abs_zero]; positivity

/-- The starting boundaries are multiples of g. -/
theorem mark_grid {g : ℝ} {i j s : ℕ} (hj : 0 < j) (hgj : scale n = g*(j*2^i)) :
    pos (mark (List.ofFn X) j s) = g*((2^i*s : ℤ):ℝ) := by
  have hj' : (j:ℝ) ≠ 0 := by positivity
  unfold pos; rw [mark_x hj, hgj]; push_cast; field_simp

end GreedyFew
