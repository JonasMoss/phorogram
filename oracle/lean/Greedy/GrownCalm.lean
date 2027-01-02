import Greedy.GrownBend
import Greedy.NoiseNice

/-!
# A cheap cut next to a best cut needs a bad cell

Take a best cut c, and a best cut e of one of its two parts. Suppose e costs little. Then the counts
have a peak at c, seen from both sides, because c was best (`peak_side`). And they are calm on the
side of e, because even the best cut there finds little noise (`calm_side`). So the cell of c is bad
(`calm_cell`).
-/

open MeasureTheory Set
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised GrownNoise

variable {X : List ℝ} {A : Rule X} {l c r d e : Cut X} {f : ℝ → ℝ} {s : Cut X → Cut X → ℝ}
  {b B K : ℝ} {τ : ℕ → ℝ}

/-- τ i + i observations lie below the place where the primitive of f is i/n. -/
structure Reads (f : ℝ → ℝ) (X : List ℝ) (τ : ℕ → ℝ) : Prop where
  mono : ∀ i j, i ≤ j → j ≤ X.length → τ i + i ≤ τ j + j
  low : ∀ (c : Cut X) (i : ℕ), i ≤ X.length → 0 ≤ c.x → c.x ≤ 1 → (i:ℝ) ≤ X.length * prim f c.x →
    τ i + i ≤ c.k
  high : ∀ (c : Cut X) (i : ℕ), i ≤ X.length → 0 ≤ c.x → c.x ≤ 1 → X.length * prim f c.x ≤ i →
    (c.k:ℝ) ≤ τ i + i + 1

/-- The sizes that the argument needs. W is a lower bound for the width of the parts of c. -/
structure Sizes (n t : ℕ) (M b B γ h₀ W D q C : ℝ) : Prop where
  n0 : 0 < n
  t0 : 0 < t
  M0 : 0 < M
  log : 1 ≤ Real.log M
  gam : 0 ≤ γ
  C0 : 0 ≤ C
  D0 : 0 ≤ D
  q0 : 0 ≤ q
  fine : n*B*γ ≤ C*√t
  fine' : n*B*γ ≤ t
  far : ((steps M:ℝ)+1)*t ≤ n*b*(W-h₀)
  start : n*B*h₀ ≤ ((first M:ℝ)-1)*t
  half : 2*γ ≤ h₀
  slope : D*t ≤ b*√t*slope M
  first : 16*Real.log M ≤ first M
  drift : 9*D^2*(steps M*t) ≤ b^2
  quiet : 192*n*q ≤ b*Real.log (Real.log M)
  fit : GrownNoise.first M*4^blocks M ≤ steps M

theorem err_add (l c r : Cut X) : err f l r = err f l c + err f c r := by
  unfold err; rw [mass_add l c r]; ring

/-- A supporting line, seen in the noise. -/
theorem peak_side (h : Shape f b B K) (hX : X ≠ []) (hsc : s = lsScore ∨ s = logScore)
    (hA : ∀ l c r, A l c r → Inside l c r) (h0 : 0 ≤ l.x) (h1 : r.x ≤ 1)
    (hb : Best A (scoreGain s) l c r) (hq : 0 < quad l c r) {δ : ℝ} (hδ : δ < b)
    (e1 : |err f l c| ≤ δ*(c.x-l.x)) (e2 : |err f c r| ≤ δ*(r.x-c.x)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ d, A l d r →
      σ*err f c d ≤ (2*K*(r.x-l.x)+δ)*|d.x-c.x| := by
  obtain ⟨c1, c2⟩ := hA _ _ _ hb.1
  have d0 := sub_pos.mpr c1
  have d1 := sub_pos.mpr c2
  have cm : c.x ∈ Icc (0:ℝ) 1 := ⟨h0.trans c1.le, c2.le.trans h1⟩
  have k1 := h.height_near h0 c1 cm.2 e1
  have k2 := h.height_near cm.1 c2 h1 e2
  have hne : height l c ≠ height c r := by
    intro hpq
    rw [quad_eq ⟨c1, c2⟩, ← height_mul c1, ← height_mul c2, hpq,
      show height c r*(c.x-l.x)*(r.x-c.x) - height c r*(r.x-c.x)*(c.x-l.x) = 0 by ring] at hq
    simp at hq
  obtain ⟨L, L1, L2, hL⟩ := support hX hsc hA hb (by linarith) (by linarith)
  set w := r.x-l.x with hw
  have hp : |height l c - f c.x| ≤ K*w+δ := by
    have m1 := abs_le.mp (h.mean h0 c1.le cm.2 cm (ρ := w) fun t ht => by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
    have m2 := abs_le.mp e1
    rw [err, ← height_mul c1] at m2
    rw [abs_le]
    constructor <;> refine le_of_mul_le_mul_right ?_ d0 <;> linarith [m1.1, m1.2, m2.1, m2.2]
  have hp' : |height c r - f c.x| ≤ K*w+δ := by
    have m1 := abs_le.mp (h.mean cm.1 c2.le h1 cm (ρ := w) fun t ht => by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
    have m2 := abs_le.mp e2
    rw [err, ← height_mul c2] at m2
    rw [abs_le]
    constructor <;> refine le_of_mul_le_mul_right ?_ d1 <;> linarith [m1.1, m1.2, m2.1, m2.2]
  have hLf : |L - f c.x| ≤ K*w+δ := by
    rw [abs_le] at hp hp' ⊢
    constructor
    · rcases min_choice (height l c) (height c r) with e | e <;> rw [e] at L1 <;> linarith
    · rcases max_choice (height l c) (height c r) with e | e <;> rw [e] at L2 <;> linarith
  have line (d : Cut X) (hd : A l d r) :
      |L*(d.x-c.x) - (prim f d.x - prim f c.x)| ≤ (2*K*w+δ)*|d.x-c.x| := by
    obtain ⟨b1, b2⟩ := hA _ _ _ hd
    have a1 : |prim f d.x - prim f c.x - f c.x*(d.x-c.x)| ≤ K*w*|d.x-c.x| := by
      rcases le_total c.x d.x with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact h.mean cm.1 hle (b2.le.trans h1) cm fun t ht => by
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        have := h.mean (h0.trans b1.le) hle cm.2 cm (ρ := w) fun t ht => by
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
        rw [← abs_neg]
        refine le_trans (le_of_eq ?_) this
        congr 1; ring
    have a2 : L*(d.x-c.x) - (prim f d.x - prim f c.x) = (L - f c.x)*(d.x-c.x) -
        (prim f d.x - prim f c.x - f c.x*(d.x-c.x)) := by ring
    rw [a2]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right hLf (abs_nonneg (d.x-c.x))
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨-1, .inr rfl, fun d hd => ?_⟩
    have a1 := hL d hd
    have a2 : 0 ≤ mass c d - L*(d.x-c.x) := by
      by_contra hn
      nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (not_le.mp hn)]
    have a3 := (abs_le.mp (line d hd)).1
    unfold err; linarith
  · refine ⟨1, .inl rfl, fun d hd => ?_⟩
    have a1 := hL d hd
    have a2 : mass c d - L*(d.x-c.x) ≤ 0 := by
      by_contra hn
      nlinarith [mul_pos (sub_pos.mpr hlt) (not_le.mp hn)]
    have a3 := (abs_le.mp (line d hd)).2
    unfold err; linarith

/-- If a cut of a bin has little noise, the counts are calm near both ends. -/
theorem calm_ends (hd : Inside l d r) {q δ : ℝ} (hq : noiseSq f l d r ≤ q)
    (he : |err f l r| ≤ δ*(r.x-l.x)) :
    |err f l d| ≤ √(q*(d.x-l.x)) + δ*(d.x-l.x) ∧ |err f d r| ≤ √(q*(r.x-d.x)) + δ*(r.x-d.x) := by
  have d1 := sub_pos.mpr hd.1
  have d2 := sub_pos.mpr hd.2
  have hw : 0 < r.x-l.x := by linarith
  have h1 := noiseSq_eq (f := f) hd
  have h2 := err_add (f := f) l d r
  set N := err f l d*(r.x-d.x) - err f d r*(d.x-l.x)
  rw [h1, div_le_iff₀ (by positivity)] at hq
  have hq0 : 0 ≤ q := by
    by_contra hn
    nlinarith [sq_nonneg N, mul_pos_of_neg_of_neg (not_le.mp hn)
      (neg_neg_of_pos (show 0 < (d.x-l.x)*(r.x-d.x)*(r.x-l.x) by positivity))]
  have key {u : ℝ} (hu : 0 < u) (hN : N^2 ≤ q*u*(r.x-l.x)^2) : |N/(r.x-l.x)| ≤ √(q*u) := by
    refine Real.abs_le_sqrt ?_
    rw [div_pow, div_le_iff₀ (by positivity)]; exact hN
  have a1 := key d1 (hq.trans (by
    calc _ = q*(d.x-l.x)*(r.x-l.x)*(r.x-d.x) := by ring
      _ ≤ q*(d.x-l.x)*(r.x-l.x)*(r.x-l.x) := by gcongr; exact hd.1.le
      _ = _ := by ring))
  have a2 := key d2 (hq.trans (by
    calc _ = q*(r.x-d.x)*(r.x-l.x)*(d.x-l.x) := by ring
      _ ≤ q*(r.x-d.x)*(r.x-l.x)*(r.x-l.x) := by gcongr; exact hd.2.le
      _ = _ := by ring))
  have b1 : err f l d = N/(r.x-l.x) + err f l r/(r.x-l.x)*(d.x-l.x) := by
    rw [h2]; field_simp; ring
  have b2 : err f d r = -(N/(r.x-l.x)) + err f l r/(r.x-l.x)*(r.x-d.x) := by
    rw [h2]; field_simp; ring
  have b3 : |err f l r/(r.x-l.x)| ≤ δ := by
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]; exact he
  constructor
  · rw [b1]
    refine (abs_add_le _ _).trans (add_le_add a1 ?_)
    rw [abs_mul, abs_of_pos d1]; gcongr
  · rw [b2]
    refine (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact a2) ?_)
    rw [abs_mul, abs_of_pos d2]; gcongr

/-- If the best cut of a bin costs little, all allowed cuts have little noise. -/
theorem calm_all (h : Shape f b B K) (hX : X ≠ []) (hsc : s = lsScore ∨ s = logScore)
    (hA : ∀ l c r, A l c r → Inside l c r) (h0 : 0 ≤ l.x) (h1 : r.x ≤ 1)
    (hb : Best A (scoreGain s) l e r) {q₀ ρ a : ℝ} (hq : noiseSq f l e r ≤ q₀) (hq₀ : 0 ≤ q₀)
    (hw : r.x-l.x ≤ ρ) (he : |err f l r| ≤ b/2*(r.x-l.x)) (ha : 2*q₀+2*(K^2*ρ^3) ≤ b/2*a) (hd : A l d r)
    (a1 : a ≤ d.x-l.x) (a2 : a ≤ r.x-d.x) :
    noiseSq f l d r ≤ 2*(8*(√(B+1)+1)^2/b*(2*q₀+2*(K^2*ρ^3))) + 2*(K^2*ρ^3) := by
  have hbp := h.pos
  have hlr : l.x < r.x := (hA _ _ _ hb.1).1.trans (hA _ _ _ hb.1).2
  have hw0 := sub_pos.mpr hlr
  have hρ : 0 < ρ := hw0.trans_le hw
  have sig {d : Cut X} (hd : Inside l d r) :
      bend f l d r^2 ≤ K^2*ρ^3*((d.x-l.x)*(r.x-d.x)*(r.x-l.x)) := by
    refine (h.bend_le h0 h1 hd).trans ?_
    have p1 := sub_pos.mpr hd.1
    have p2 := sub_pos.mpr hd.2
    have : (d.x-l.x)*(r.x-d.x)*(r.x-l.x) ≤ ρ^3 := by
      calc _ ≤ ρ*ρ*ρ := by gcongr <;> linarith
        _ = _ := by ring
    gcongr
  have k1 := (quad_noise (hA _ _ _ hb.1) (sig (hA _ _ _ hb.1))).1
  have k2 := h.height_near h0 hlr h1 he
  have k3 : quad l e r ≤ 2*q₀+2*(K^2*ρ^3) := by linarith
  have a0 : 0 ≤ b/2 := by linarith
  have k4 := quad_compare_small hX hsc hA hb hd (η := b/2) (H := B+1) (by linarith)
    (by linarith [h.le_one]) (by linarith [k2.1]) (by linarith [k2.2, h.le_one])
    (k3.trans (ha.trans (mul_le_mul_of_nonneg_left a1 a0)))
    (k3.trans (ha.trans (mul_le_mul_of_nonneg_left a2 a0)))
  have k5 := (quad_noise (hA _ _ _ hd) (sig (hA _ _ _ hd))).2
  have e1 : 4*(√(B+1)+1)^2/(b/2) = 8*(√(B+1)+1)^2/b := by field_simp; norm_num
  rw [e1] at k4
  have k6 : 8*(√(B+1)+1)^2/b*quad l e r ≤ 8*(√(B+1)+1)^2/b*(2*q₀+2*(K^2*ρ^3)) := by gcongr
  linarith

end GrownTree
