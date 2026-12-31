import Greedy.GrownSpike
import Greedy.GrownCell
import Greedy.NoiseRough

/-!
# Spikes and peaks, read off the counts

A cut z lies in cell number `idx n u f z`, of u steps. A spike at z makes the cell rough
(`spike_rough`), and a peak at z makes it a peak of the counts (`peaky_top`). Bins longer than a
cell have different cells, so a sum over the bins of a tree is at most a sum over the cells
(`sum_cells`).
-/

open MeasureTheory Set
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised GrownNoise

variable {X : List ℝ} {l c r d z : Cut X} {f : ℝ → ℝ} {b B K : ℝ} {T P : Tree X} {τ : ℕ → ℝ}
  {n u : ℕ}

/-- The cell of a cut. -/
def idx (n u : ℕ) (f : ℝ → ℝ) (z : Cut X) : ℕ := ⌊n*prim f z.x/u⌋₊

theorem Shape.prim_mem (h : Shape f b B K) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    b*x ≤ prim f x ∧ b*(1-x) ≤ 1 - prim f x ∧ 0 ≤ prim f x ∧ prim f x ≤ 1 := by
  have a1 := h.prim_low le_rfl hx.1 hx.2
  have a2 := h.prim_low hx.1 hx.2 le_rfl
  rw [prim_zero, sub_zero, sub_zero] at a1
  rw [h.total] at a2
  have a3 := mul_nonneg h.pos.le hx.1
  have a4 := mul_nonneg h.pos.le (sub_nonneg.mpr hx.2)
  exact ⟨a1, a2, by linarith, by linarith⟩

theorem idx_low (h : Shape f b B K) (hu : 0 < u) (hz : z.x ∈ Icc (0:ℝ) 1) :
    ((idx n u f z*u : ℕ):ℝ) ≤ n*prim f z.x := by
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  push_cast
  rw [← le_div_iff₀ hu']
  exact Nat.floor_le (div_nonneg (mul_nonneg n.cast_nonneg (h.prim_mem hz).2.2.1) hu'.le)

theorem idx_high (hu : 0 < u) : n*prim f z.x < ((idx n u f z*u : ℕ):ℝ) + u := by
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have := Nat.lt_floor_add_one (n*prim f z.x/u)
  rw [div_lt_iff₀ hu'] at this
  push_cast
  exact this.trans_eq (by unfold idx; ring)

/-- The count of a cut against the centred counts at the two next grid points. -/
theorem read_cut (h : Shape f b B K) (hR : Reads f X τ) (hn : X.length = n)
    (hc : c.x ∈ Icc (0:ℝ) 1) {y E : ℝ}
    (hE : ∀ i ≤ n, n*prim f c.x - 1 < i → (i:ℝ) < n*prim f c.x + 1 → |τ i - y| ≤ E) :
    -(E+1) ≤ c.k - n*prim f c.x - y ∧ c.k - n*prim f c.x - y ≤ E+2 := by
  obtain ⟨-, -, F0, F1⟩ := h.prim_mem hc
  have hn' : (0:ℝ) ≤ n := n.cast_nonneg
  have hnF0 : 0 ≤ n*prim f c.x := by positivity
  have hnF1 : n*prim f c.x ≤ n := mul_le_of_le_one_right hn' F1
  set i₀ := ⌊n*prim f c.x⌋₊
  set i₁ := ⌈n*prim f c.x⌉₊
  have a1 : (i₀:ℝ) ≤ n*prim f c.x := Nat.floor_le hnF0
  have a2 : n*prim f c.x < i₀+1 := Nat.lt_floor_add_one _
  have a3 : n*prim f c.x ≤ i₁ := Nat.le_ceil _
  have a4 : (i₁:ℝ) < n*prim f c.x+1 := Nat.ceil_lt_add_one hnF0
  have a5 : i₁ ≤ n := Nat.ceil_le.mpr hnF1
  have a6 : i₀ ≤ n := by exact_mod_cast a1.trans hnF1
  have b1 := hR.low c i₀ (by omega) hc.1 hc.2 (by rw [hn]; exact a1)
  have b2 := hR.high c i₁ (by omega) hc.1 hc.2 (by rw [hn]; exact a3)
  have r1 := abs_le.mp (hE i₀ a6 (by linarith) (by linarith))
  have r2 := abs_le.mp (hE i₁ a5 (by linarith) a4)
  constructor <;> linarith [r1.1, r1.2, r2.1, r2.2]

theorem n_err (hn : X.length = n) (hn0 : 0 < n) (z d : Cut X) :
    n*err f z d = (d.k - n*prim f d.x) - (z.k - n*prim f z.x) := by
  have : (n:ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  unfold err mass; rw [hn]; field_simp; ring

theorem gap_real (i k : ℕ) : (gap i k:ℝ) = |(i:ℝ)-k| := by
  rcases gap_cases i k with e | ⟨e, h⟩
  · have : (i:ℝ) = k + gap i k := by exact_mod_cast e
    rw [this, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
  · have e2 : k = i + gap i k := by omega
    have : (k:ℝ) = i + gap i k := by exact_mod_cast e2
    rw [abs_sub_comm]
    rw [show (k:ℝ)-i = gap i k by linarith, abs_of_nonneg (Nat.cast_nonneg _)]

/-- **A spike makes the cell rough.** -/
theorem spike_rough (h : Shape f b B K) (hR : Reads f X τ) (hn : X.length = n) (hn0 : 0 < n)
    (hu : 0 < u) {a w L V : ℝ} {t : ℕ} (huw : (u:ℝ) ≤ n*w) (hV : 1 ≤ V)
    (hz : z.x ∈ Icc (0:ℝ) 1) (hd : d.x ∈ Icc (0:ℝ) 1) (ht : n*(B*|d.x-z.x|) + u + 1 ≤ t)
    (hVa : (B+6)^2*V^2 ≤ a*L^3*n) (hs : NearSpike f a w L z d) :
    Rough n u V t τ (idx n u f z*u) := by
  by_contra hno
  simp only [Rough, not_exists, not_and, not_lt] at hno
  have hB := h.one_le
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  set k := idx n u f z*u
  have k1 : (k:ℝ) ≤ n*prim f z.x := idx_low h hu hz
  have k2 : n*prim f z.x < (k:ℝ)+u := idx_high hu
  set m := max |d.x-z.x| w
  have m1 : |d.x-z.x| ≤ m := le_max_left _ _
  have hum : (u:ℝ) ≤ n*m := huw.trans (by gcongr; exact le_max_right _ _)
  have hnm : 1 ≤ n*m := hu'.trans hum
  have hdist := (h.dist hz hd).2.1
  have far : |n*prim f d.x - n*prim f z.x| ≤ n*(B*|d.x-z.x|) := by
    rw [← mul_sub, abs_mul, abs_of_pos hn']; gcongr
  have calm (i : ℕ) (hi : i ≤ n) {q : ℝ} (hq : |(i:ℝ)-k| ≤ q) (hqt : q ≤ t) (huq : (u:ℝ) ≤ q) :
      |τ i - τ k| ≤ V*√q := by
    have g1 : gap i k ≤ t := by
      have : (gap i k:ℝ) ≤ t := by rw [gap_real]; exact hq.trans hqt
      exact_mod_cast this
    refine (hno i hi g1).trans ?_
    have : ((max (gap i k) u : ℕ):ℝ) ≤ q := by
      push_cast; exact max_le (by rw [gap_real]; exact hq) huq
    gcongr
  have hq0 : 0 ≤ n*(B*|d.x-z.x|) := by positivity
  have r1 := read_cut h hR hn hz (y := τ k) (E := V*√(u+1)) fun i hi i1 i2 =>
    calm i hi (by rw [abs_le]; constructor <;> linarith) (by linarith) (by linarith)
  have r2 := read_cut h hR hn hd (y := τ k) (E := V*√(n*(B*|d.x-z.x|)+u+1)) fun i hi i1 i2 =>
    calm i hi (by
      have := abs_le.mp far
      rw [abs_le]; constructor <;> linarith [this.1, this.2]) ht (by linarith)
  have e1 := n_err (f := f) hn hn0 z d
  set S := √(n*m)
  have hS1 : 1 ≤ S := Real.one_le_sqrt.mpr hnm
  have hSS : S^2 = n*m := Real.sq_sqrt (by linarith)
  have t1 : √((u:ℝ)+1) ≤ 2*S := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, hSS]; linarith
  have t2 : √(n*(B*|d.x-z.x|)+u+1) ≤ (B+1)*S := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, hSS]
    have b1 : n*(B*|d.x-z.x|) ≤ B*(n*m) := by
      calc _ ≤ n*(B*m) := by gcongr
        _ = _ := by ring
    have b2 : B*(n*m) ≤ B^2*(n*m) := by gcongr; exact le_self_pow₀ hB two_ne_zero
    have b3 : 1*(n*m) ≤ B*(n*m) := by gcongr
    calc _ ≤ B*(n*m) + n*m + n*m := by linarith
      _ ≤ B^2*(n*m) + 2*(B*(n*m)) + n*m := by linarith
      _ = _ := by ring
  have t3 : V*√((u:ℝ)+1) ≤ V*(2*S) := by gcongr
  have t4 : V*√(n*(B*|d.x-z.x|)+u+1) ≤ V*((B+1)*S) := by gcongr
  have t5 : 1 ≤ V*S := one_le_mul_of_one_le_of_one_le hV hS1
  have key : |n*err f z d| ≤ (B+6)*V*S := by
    rw [e1, abs_le]
    constructor <;> linarith [r1.1, r1.2, r2.1, r2.2]
  have key2 := pow_le_pow_left₀ (abs_nonneg _) key 2
  rw [sq_abs, mul_pow, mul_pow, mul_pow, hSS] at key2
  have hs' : a*L^3*m < err f z d^2 := hs
  have hm0 : 0 < m := by
    by_contra hneg
    have := mul_nonneg hn'.le (neg_nonneg.mpr (not_lt.mp hneg))
    linarith
  have k3 : (B+6)^2*V^2*(n*m) ≤ a*L^3*n*(n*m) := by gcongr
  have k4 : (n:ℝ)^2*(a*L^3*m) < n^2*err f z d^2 := by gcongr
  linarith

/-- **A peak at a cut is a peak of the counts.** -/
theorem peaky_top (h : Shape f b B K) (hR : Reads f X τ) (hn : X.length = n) (hn0 : 0 < n)
    (hu : 0 < u) {θ θ' ρ x : ℝ} {N : ℕ} (hz : z.x ∈ Icc (0:ℝ) 1) (hp : Peaky f θ' ρ z)
    (hθ : θ' ≤ θ*b) (hθ0 : 0 ≤ θ') (hθu : θ*√u ≤ 1) (hu3 : 3 ≤ √(u:ℝ)) (hN : (N:ℝ)+u ≤ n*b*ρ)
    (ho : ∀ i ≤ u, |τ (idx n u f z*u+i) - τ (idx n u f z*u)| ≤ (x+1)*√u) :
    Top n N ((x+3)*√u) θ τ (idx n u f z*u) := by
  have hb := h.pos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  set k := idx n u f z*u
  have k1 : (k:ℝ) ≤ n*prim f z.x := idx_low h hu hz
  have k2 : n*prim f z.x < (k:ℝ)+u := idx_high hu
  obtain ⟨-, -, σ, hσ, hp⟩ := hp
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hθ1 : 0 ≤ θ := by
    by_contra hneg
    have := mul_pos (neg_pos.mpr (not_le.mp hneg)) hb
    linarith
  refine ⟨σ, hσ, fun i hi hg => ?_⟩
  obtain ⟨y, hy, ey⟩ := h.exists_place hn0 hi
  have g1 : (gap i k:ℝ) = |(i:ℝ)-k| := gap_real i k
  have g2 : (gap i k:ℝ) ≤ N := by exact_mod_cast hg
  have d1 : n*b*|y-z.x| ≤ gap i k + u := by
    calc n*b*|y-z.x| = n*(b*|y-z.x|) := by ring
      _ ≤ n*|prim f y - prim f z.x| := by gcongr; exact (h.dist hz hy).1
      _ = |(i:ℝ) - n*prim f z.x| := by rw [← ey, ← mul_sub, abs_mul, abs_of_pos hn']
      _ ≤ |(i:ℝ)-k| + |(k:ℝ) - n*prim f z.x| := abs_sub_le _ _ _
      _ ≤ _ := by
        rw [g1]; gcongr
        rw [abs_le]; constructor <;> linarith
  have d2 : |y-z.x| ≤ ρ :=
    le_of_mul_le_mul_left (d1.trans (by linarith)) (show 0 < n*b by positivity)
  have p1 := hp (cutAt X y) d2
  have a1 := hR.low (cutAt X y) i (by omega) hy.1 hy.2 (by rw [hn]; exact ey.ge)
  have a2 := hR.high (cutAt X y) i (by omega) hy.1 hy.2 (by rw [hn]; exact ey.le)
  have r1 := read_cut h hR hn hz (y := τ k) (E := (x+1)*√u) fun j hj j1 j2 => by
    have hkj : k ≤ j := by
      have : (k:ℝ) < j+1 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hju : j ≤ k+u := by
      have : (j:ℝ) < ((k+u+1 : ℕ):ℝ) := by push_cast; linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hkj
    exact ho v (by omega)
  have e1 := n_err (f := f) hn hn0 z (cutAt X y)
  have ex : (cutAt X y).x = y := rfl
  rw [ex, ey] at e1
  rw [ex] at p1
  have p2 : σ*(n*err f z (cutAt X y)) ≤ θ*(gap i k + u) := by
    calc σ*(n*err f z (cutAt X y)) = n*(σ*err f z (cutAt X y)) := by ring
      _ ≤ n*(θ'*|y-z.x|) := by gcongr
      _ ≤ n*(θ*b*|y-z.x|) := by gcongr
      _ = θ*(n*b*|y-z.x|) := by ring
      _ ≤ _ := by gcongr
  have p3 : θ*u ≤ √u := by
    calc θ*u = θ*√u*√u := by rw [mul_assoc, Real.mul_self_sqrt (by linarith)]
      _ ≤ 1*√u := by gcongr
      _ = _ := one_mul _
  have p4 : |σ*((τ i - τ k) - n*err f z (cutAt X y))| ≤ (x+1)*√u+3 := by
    rw [abs_mul, hσ1, one_mul, e1, abs_le]
    constructor <;> linarith [r1.1, r1.2]
  have := (abs_le.mp p4).2
  rw [mul_sub] at this
  linarith

/-- **A sum over bins is a sum over cells.** -/
theorem sum_cells (h : Shape f b B K) (hu : 0 < u) (φ : ℕ → ℝ) (hφ : ∀ k, 0 ≤ φ k) {ρ : ℝ}
    (hρ : (u:ℝ) ≤ n*(b*ρ)) (hρ0 : 0 < ρ) (h0 : 0 ≤ l.x) (h1 : r.x ≤ 1)
    (hP : Leaves (fun l r => ρ ≤ r.x-l.x) l P r) :
    P.sum (fun l r => φ (idx n u f l) + φ (idx n u f r)) l r ≤
      2*∑ k ∈ Finset.range (n/u+1), φ k := by
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hn' : (0:ℝ) ≤ n := n.cast_nonneg
  have main : ∀ (P : Tree X) (l r : Cut X), 0 ≤ l.x → r.x ≤ 1 →
      Leaves (fun l r => ρ ≤ r.x-l.x) l P r → l.x ≤ r.x ∧ idx n u f l ≤ idx n u f r ∧
        P.sum (fun l _ => φ (idx n u f l)) l r ≤ ∑ k ∈ Finset.Ico (idx n u f l) (idx n u f r), φ k ∧
        P.sum (fun _ r => φ (idx n u f r)) l r ≤
          ∑ k ∈ Finset.Ico (idx n u f l + 1) (idx n u f r + 1), φ k := by
    intro P
    induction P with
    | leaf =>
      intro l r h0 h1 hl
      have hl : ρ ≤ r.x-l.x := hl
      have hlt : idx n u f l < idx n u f r := by
        refine Nat.lt_of_succ_le (Nat.le_floor ?_)
        rw [Nat.succ_eq_add_one, le_div_iff₀ hu']
        have a1 := idx_low (n := n) (z := l) h hu ⟨h0, by linarith⟩
        have a2 := h.prim_low h0 (by linarith : l.x ≤ r.x) h1
        have a3 : n*(b*ρ) ≤ n*(prim f r.x - prim f l.x) := by
          gcongr
          exact (mul_le_mul_of_nonneg_left hl h.pos.le).trans a2
        push_cast at a1 ⊢
        linarith
      refine ⟨by linarith, hlt.le, ?_, ?_⟩
      · exact Finset.single_le_sum (f := φ) (fun k _ => hφ k) (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩)
      · exact Finset.single_le_sum (f := φ) (fun k _ => hφ k)
          (Finset.mem_Ico.mpr ⟨hlt, Nat.lt_succ_self _⟩)
    | node c L R hL hR =>
      intro l r h0 h1 hl
      have ord : ∀ (T : Tree X) (l r : Cut X), Leaves (fun l r => ρ ≤ r.x-l.x) l T r →
          l.x ≤ r.x := fun T l r h => by
        have := (h.mono (U := fun l r => l.x < r.x) fun l r h => by linarith)
        exact (sum_lt this).le
      obtain ⟨a1, a2, a3, a4⟩ := hL l c h0 ((ord _ _ _ hl.2).trans h1) hl.1
      obtain ⟨b1, b2, b3, b4⟩ := hR c r (h0.trans a1) h1 hl.2
      refine ⟨a1.trans b1, a2.trans b2, ?_, ?_⟩
      · rw [← Finset.sum_Ico_consecutive _ a2 b2]; exact add_le_add a3 b3
      · rw [← Finset.sum_Ico_consecutive _ (Nat.add_le_add_right a2 1) (Nat.add_le_add_right b2 1)]
        exact add_le_add a4 b4
  obtain ⟨g1, -, g3, g4⟩ := main P l r h0 h1 hP
  have top : idx n u f r ≤ n/u := by
    unfold idx
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    refine Nat.floor_le_floor ?_
    gcongr
    exact mul_le_of_le_one_right hn' (h.prim_mem ⟨h0.trans g1, h1⟩).2.2.2
  have sub (p q : ℕ) (hq : q ≤ n/u+1) :
      ∑ k ∈ Finset.Ico p q, φ k ≤ ∑ k ∈ Finset.range (n/u+1), φ k :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
      rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)) fun k _ _ => hφ k
  have s1 := g3.trans (sub (idx n u f l) (idx n u f r) (by omega))
  have s2 := g4.trans (sub (idx n u f l + 1) (idx n u f r + 1) (by omega))
  rw [sum_add]; linarith

/-- The loss of a bin, for a density with Lipschitz constant K. -/
theorem leaf_loss (h : Shape f b B K) (h0 : 0 ≤ l.x) (h1 : r.x ≤ 1) (hlr : l.x < r.x) :
    loss f l [] r ≤ 2*K^2*(r.x-l.x)^3 + 2*(err f l r^2/(r.x-l.x)) := by
  set L := r.x-l.x with hL
  have hL0 : 0 < L := sub_pos.mpr hlr
  have e2 : loss f l [] r = ∫ x in l.x..r.x, (f x - height l r)^2 := by
    simp only [loss, hist, sub_sq_comm]
  have hi : IntervalIntegrable (fun x => (f x - height l r)^2) volume l.x r.x :=
    ((h.cont.sub continuous_const).pow 2).intervalIntegrable _ _
  have := intervalIntegral.integral_mono_on (μ := volume) hlr.le hi
    (intervalIntegrable_const (c := 2*(K*L)^2 + 2*(err f l r/L)^2)) fun x hx => by
      have a1 := h.mean h0 hlr.le h1 (z := x) ⟨h0.trans hx.1, hx.2.trans h1⟩ (ρ := L)
        fun t ht => by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hx.1, hx.2]
      have a2 : prim f r.x - prim f l.x = (height l r - err f l r/L)*L := by
        rw [sub_mul, div_mul_cancel₀ _ hL0.ne', hL, height_mul hlr, err]; ring
      rw [a2, ← hL, ← sub_mul, abs_mul, abs_of_pos hL0] at a1
      have a3 := le_of_mul_le_mul_right a1 hL0
      have a4 := pow_le_pow_left₀ (abs_nonneg _) a3 2
      rw [sq_abs] at a4
      nlinarith [sq_nonneg (height l r - err f l r/L - f x - err f l r/L)]
  rw [e2]
  refine this.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul, ← hL]
  field_simp

end GrownTree
