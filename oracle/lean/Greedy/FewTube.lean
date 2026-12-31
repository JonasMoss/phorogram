import Greedy.PoolChain

/-!
# The later cuts of a greedy tree stay close to a chord

Let the density be the line 1 + b(x - 1/2), and let Z be the centred count at a cut. Take a bin of a
greedy tree. At every cut that the tree makes in this bin, now or later, Z differs from its chord by at
most b/2 times the product of the distances to the two ends (`tree_tube`). So greedy splitting never
reaches a place where the noise is far from the chord. The first cut is close to the middle if the
noise at the middle is close to the chord (`cut_near`).
-/

open MeasureTheory Set OracleCount GreedyStuck GreedyAffine GreedyLimits GreedyPool
noncomputable section
namespace GreedyFew

variable {n : ℕ} {b : ℝ} {X : Fin n → ℝ} {l r c d : Cut (List.ofFn X)}

/-- The place of a cut in units of n^(-1/3). -/
def pos (c : Cut (List.ofFn X)) : ℝ := scale n * c.x

theorem pos_lt (hn : 0 < n) : pos l < pos r ↔ l.x < r.x := mul_lt_mul_iff_right₀ (scale_pos hn)
theorem pos_le (hn : 0 < n) : pos l ≤ pos r ↔ l.x ≤ r.x := mul_le_mul_iff_right₀ (scale_pos hn)

/-- Bias plus noise of a bin of length t with increment z. -/
def binCost (b t z : ℝ) : ℝ := b^2*t^3/12 + z^2/t

theorem bin_loss (hn : 0 < n) (h : l.x < r.x) : (n:ℝ) * loss (line b) l [] r =
    binCost b (pos r - pos l) (noiseAt b r - noiseAt b l) := by
  rw [← binLoss_pt]
  refine (GreedyAffine.scaled_binLoss (l := pt l) (r := pt r) (scale_pos hn) (GreedyEmpirical.cube n).symm b h).trans ?_
  rw [mul_sub]; rfl

theorem two_loss (hn : 0 < n) (h1 : l.x < c.x) (h2 : c.x < r.x) : (n:ℝ) * loss (line b) l [c] r =
    binCost b (pos c - pos l) (noiseAt b c - noiseAt b l) + binCost b (pos r - pos c) (noiseAt b r - noiseAt b c) := by
  rw [← bin_loss hn h1, ← bin_loss hn h2, ← mul_add]
  congr 1
  exact loss_append (line_cont b) (cs := []) (ds := []) (increasing_nil.mpr h1) (increasing_nil.mpr h2)

/-- The gain of a cut is a gain in bias minus the square of the distance from the chord. -/
theorem gain_eq {s t y z : ℝ} (hs : 0 < s) (ht : 0 < t) :
    binCost b (s+t) (y+z) - (binCost b s y + binCost b t z) =
      b^2*(s*t*(s+t))/4 - (t*y-s*z)^2/(s*t*(s+t)) := by
  unfold binCost; field_simp; ring

/-- The distance of Z from the chord at a cut, times the length of the bin, is at most b/2 times the
product of the three lengths. -/
def Tube (b : ℝ) (l r c : Cut (List.ofFn X)) : Prop :=
  |(pos r - pos c)*(noiseAt b c - noiseAt b l) - (pos c - pos l)*(noiseAt b r - noiseAt b c)| ≤
    b/2*((pos c - pos l)*(pos r - pos c)*(pos r - pos l))

theorem tube_of_gain (hb : 0 ≤ b) (hn : 0 < n) (h1 : l.x < c.x) (h2 : c.x < r.x)
    (h : loss (line b) l [c] r ≤ loss (line b) l [] r) : Tube b l r c := by
  have hs := sub_pos.mpr ((pos_lt hn).mpr h1)
  have ht := sub_pos.mpr ((pos_lt hn).mpr h2)
  have h3 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  rw [two_loss hn h1 h2, bin_loss hn (h1.trans h2)] at h3
  have e := gain_eq (b := b) (y := noiseAt b c - noiseAt b l) (z := noiseAt b r - noiseAt b c) hs ht
  rw [show pos c - pos l + (pos r - pos c) = pos r - pos l by ring,
    show noiseAt b c - noiseAt b l + (noiseAt b r - noiseAt b c) = noiseAt b r - noiseAt b l by ring] at e
  have hl : 0 < pos r - pos l := by linarith
  set q := (pos c - pos l)*(pos r - pos c)*(pos r - pos l)
  have hq : 0 < q := by positivity
  have h4 : ((pos r - pos c)*(noiseAt b c - noiseAt b l) - (pos c - pos l)*(noiseAt b r - noiseAt b c))^2/q ≤ b^2*q/4 := by
    linarith
  rw [div_le_iff₀ hq] at h4
  exact abs_le_of_sq_le_sq (h4.trans_eq (by ring)) (by positivity)

/-- The arithmetic of two nested bins of lengths x+y and x+y+w. -/
theorem nest {x y w p q s : ℝ} (hx : 0 < x) (hy : 0 < y) (hw : 0 < w)
    (h1 : |w*(p+q) - (x+y)*s| ≤ b/2*((x+y)*w*(x+y+w))) (h2 : |y*p - x*q| ≤ b/2*(x*y*(x+y))) :
    |(y+w)*p - x*(q+s)| ≤ b/2*(x*(y+w)*(x+y+w)) := by
  have hxy : 0 < x+y := by positivity
  have e : (x+y)*((y+w)*p - x*(q+s)) = x*(w*(p+q) - (x+y)*s) + (x+y+w)*(y*p - x*q) := by ring
  refine le_of_mul_le_mul_left ?_ hxy
  rw [← abs_of_pos hxy, ← abs_mul, abs_of_pos hxy, e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hx, abs_of_pos (by positivity : 0 < x+y+w)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 hx.le)
    (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
  ring

theorem Tube.left (hn : 0 < n) (h1 : l.x < d.x) (h2 : d.x < c.x) (h3 : c.x < r.x) (h : Tube b l r c)
    (h' : Tube b l c d) : Tube b l r d := by
  have := nest (b := b) (x := pos d - pos l) (y := pos c - pos d) (w := pos r - pos c)
    (p := noiseAt b d - noiseAt b l) (q := noiseAt b c - noiseAt b d) (s := noiseAt b r - noiseAt b c)
    (sub_pos.mpr ((pos_lt hn).mpr h1)) (sub_pos.mpr ((pos_lt hn).mpr h2)) (sub_pos.mpr ((pos_lt hn).mpr h3))
    (by unfold Tube at h; convert h using 3 <;> ring) (by unfold Tube at h'; convert h' using 3; ring)
  unfold Tube
  convert this using 3 <;> ring

theorem Tube.right (hn : 0 < n) (h1 : l.x < c.x) (h2 : c.x < d.x) (h3 : d.x < r.x) (h : Tube b l r c)
    (h' : Tube b c r d) : Tube b l r d := by
  have := nest (b := b) (x := pos r - pos d) (y := pos d - pos c) (w := pos c - pos l)
    (p := noiseAt b r - noiseAt b d) (q := noiseAt b d - noiseAt b c) (s := noiseAt b c - noiseAt b l)
    (sub_pos.mpr ((pos_lt hn).mpr h3)) (sub_pos.mpr ((pos_lt hn).mpr h2)) (sub_pos.mpr ((pos_lt hn).mpr h1))
    (by unfold Tube at h; rw [abs_sub_comm] at h; convert h using 3 <;> ring)
    (by unfold Tube at h'; rw [abs_sub_comm] at h'; convert h' using 3 <;> ring)
  unfold Tube
  rw [abs_sub_comm]
  convert this using 3 <;> ring

variable {pick : GreedyStuck.Rule (List.ofFn X)}

/-- **Every later cut of a greedy bin satisfies the condition for a first cut.** -/
theorem tree_tube (hb : 0 ≤ b) (hn : 0 < n) (hp : Greedy (line b) pick) (k : ℕ) :
    ∀ {l r : Cut (List.ofFn X)}, 0 ≤ l.x → l.x < r.x → r.x ≤ 1 → ∀ d ∈ cuts pick k l r, Tube b l r d := by
  induction k with
  | zero => intro l r _ _ _ d hd; simp [cuts] at hd
  | succ k ih =>
    intro l r h0 h1 h2 d hd
    cases hc : pick l r with
    | none => simp [cuts, hc] at hd
    | some c =>
      obtain ⟨⟨h3, h4⟩, h5, -⟩ := hp.cut l r c h0 h1 h2 hc
      have ht := tube_of_gain hb hn h3 h4 h5.le
      simp only [cuts, hc, List.mem_append, List.mem_cons] at hd
      rcases hd with hd | rfl | hd
      · have hm := (hp.cuts_ok k h0 h3 (h4.le.trans h2)).mem d hd
        exact ht.left hn hm.1 hm.2 h4 (ih h0 h3 (h4.le.trans h2) d hd)
      · exact ht
      · have hm := (hp.cuts_ok k (h0.trans h3.le) h4 h2).mem d hd
        exact ht.right hn h3 hm.1 hm.2 (ih (h0.trans h3.le) h4 h2 d hd)

/-- The noise at a point of the tube, up to a constant ζ. -/
theorem Tube.bound (hb : 0 ≤ b) (hn : 0 < n) (h1 : l.x < c.x) (h2 : c.x < r.x) (h : Tube b l r c) {ζ E D : ℝ}
    (hl : |noiseAt b l - ζ| ≤ E) (hr : |noiseAt b r - ζ| ≤ E) (hD : pos r - pos l ≤ D) :
    |noiseAt b c - ζ| ≤ E + b*D^2/8 := by
  have hs := sub_pos.mpr ((pos_lt hn).mpr h1)
  have ht := sub_pos.mpr ((pos_lt hn).mpr h2)
  unfold Tube at h
  set s := pos c - pos l
  set t := pos r - pos c
  have e : pos r - pos l = s + t := by simp only [s, t]; ring
  rw [e] at h hD
  have hst : 0 < s + t := by positivity
  have h3 : s*t ≤ D^2/4 := by nlinarith [sq_nonneg (s-t)]
  have h4 := abs_le.mp h
  have hl' := abs_le.mp hl
  have hr' := abs_le.mp hr
  have k1 := mul_le_mul_of_nonneg_left h3 hb
  have k2 := mul_le_mul_of_nonneg_right k1 hst.le
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_right ?_ hst
    nlinarith [mul_le_mul_of_nonneg_left hl'.1 ht.le, mul_le_mul_of_nonneg_left hr'.1 hs.le]
  · refine le_of_mul_le_mul_right ?_ hst
    nlinarith [mul_le_mul_of_nonneg_left hl'.2 ht.le, mul_le_mul_of_nonneg_left hr'.2 hs.le]

/-- **The first cut is close to the middle.** Here E bounds the distance of Z from the chord at the
middle of the bin. -/
theorem cut_near (hb : 0 < b) (hn : 0 < n) (hp : Greedy (line b) pick) (h0 : 0 ≤ l.x) (h1 : l.x < r.x)
    (h2 : r.x ≤ 1) {E : ℝ} (hm : ∀ m : Cut (List.ofFn X), m.x = (l.x+r.x)/2 →
      |2*noiseAt b m - noiseAt b l - noiseAt b r| ≤ 2*E) (hE : 8*E < b*(pos r - pos l)^2) :
    ∃ c, pick l r = some c ∧ |2*pos c - pos l - pos r| * (b*(pos r - pos l)) ≤ 8*E := by
  let m := GreedyStuck.cutAt (List.ofFn X) ((l.x+r.x)/2)
  have hmx : m.x = (l.x+r.x)/2 := rfl
  have h3 : l.x < m.x := by rw [hmx]; linarith
  have h4 : m.x < r.x := by rw [hmx]; linarith
  have hL := sub_pos.mpr ((pos_lt hn).mpr h1)
  set L := pos r - pos l
  have e1 : pos m - pos l = L/2 := by simp only [L, pos, hmx]; ring
  have e2 : pos r - pos m = L/2 := by simp only [L, pos, hmx]; ring
  have hE0 : 0 ≤ E := by linarith [(abs_nonneg _).trans (hm m hmx)]
  have g1 := gain_eq (b := b) (y := noiseAt b m - noiseAt b l) (z := noiseAt b r - noiseAt b m)
    (half_pos hL) (half_pos hL)
  rw [add_halves, show noiseAt b m - noiseAt b l + (noiseAt b r - noiseAt b m) = noiseAt b r - noiseAt b l by ring,
    show L/2*(noiseAt b m - noiseAt b l) - L/2*(noiseAt b r - noiseAt b m) =
      L/2*(2*noiseAt b m - noiseAt b l - noiseAt b r) by ring] at g1
  have t1 := two_loss (b := b) hn h3 h4
  rw [e1, e2] at t1
  have t0 := bin_loss (b := b) hn h1
  have hmid := hm m hmx
  set u := 2*noiseAt b m - noiseAt b l - noiseAt b r
  have hu : u^2 ≤ (2*E)^2 := sq_le_sq' (by linarith [(abs_le.mp hmid).1]) (abs_le.mp hmid).2
  have e3 : (L/2*u)^2/(L/2*(L/2)*L) = u^2/L := by field_simp
  have e4 : b^2*(L/2*(L/2)*L)/4 = b^2*L^3/16 := by ring
  rw [e3, e4] at g1
  have hu' : u^2/L ≤ 4*E^2/L := div_le_div_of_nonneg_right (hu.trans_eq (by ring)) hL.le
  have hgain : (n:ℝ)*loss (line b) l [m] r + (b^2*L^3/16 - 4*E^2/L) ≤ n*loss (line b) l [] r := by
    rw [t0, t1]; linarith
  have hpos : 0 < b^2*L^3/16 - 4*E^2/L := by
    have : 4*E^2/L < b^2*L^3/16 := by
      rw [div_lt_iff₀ hL]
      have := pow_lt_pow_left₀ hE (by positivity) (two_ne_zero)
      nlinarith
    linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  cases hc : pick l r with
  | none =>
    have := mul_le_mul_of_nonneg_left (hp.stop l r h0 h1 h2 hc m h3 h4) hn'.le
    linarith
  | some c =>
    refine ⟨c, rfl, ?_⟩
    obtain ⟨⟨h5, h6⟩, -, h7⟩ := hp.cut l r c h0 h1 h2 hc
    have h8 := mul_le_mul_of_nonneg_left (h7 m h3 h4) hn'.le
    have hs := sub_pos.mpr ((pos_lt hn).mpr h5)
    have ht := sub_pos.mpr ((pos_lt hn).mpr h6)
    have g2 := gain_eq (b := b) (y := noiseAt b c - noiseAt b l) (z := noiseAt b r - noiseAt b c) hs ht
    rw [show pos c - pos l + (pos r - pos c) = L by ring,
      show noiseAt b c - noiseAt b l + (noiseAt b r - noiseAt b c) = noiseAt b r - noiseAt b l by ring,
      ← two_loss hn h5 h6, ← t0] at g2
    have hsq : 0 ≤ ((pos r - pos c)*(noiseAt b c - noiseAt b l) - (pos c - pos l)*(noiseAt b r - noiseAt b c))^2/
      ((pos c - pos l)*(pos r - pos c)*L) := by positivity
    have h9 : b^2*L^3/16 - 4*E^2/L ≤ b^2*((pos c - pos l)*(pos r - pos c)*L)/4 := by linarith
    have e5 : (pos c - pos l)*(pos r - pos c) = L^2/4 - (2*pos c - pos l - pos r)^2/4 := by simp only [L]; ring
    rw [e5] at h9
    have h10 : b^2*L*(2*pos c - pos l - pos r)^2/16 ≤ 4*E^2/L := by
      refine le_of_sub_nonneg ((sub_nonneg.mpr h9).trans_eq ?_); ring
    rw [le_div_iff₀ hL] at h10
    rw [← abs_of_pos (mul_pos hb hL), ← abs_mul]
    exact abs_le_of_sq_le_sq (by linarith) (by positivity)

end GreedyFew
