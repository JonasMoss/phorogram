module

public import PhiFinite.RoundMove
import Mathlib.Tactic

/-! # Rounding

Section 9.2 of `oracle/notes/phi-law-finite.md`. All knots of the optimal chain that are in A move
one step to the left. `round_set` gives the price knot by knot.

* `shiftA`: the new place of a point.
* `shift_bin`: the change of the cost of one bin. If only one end of a bin of one cell moves, the
  bin vanishes.
* `shift_knot`: all terms at one knot. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e : ℝ} {S A : Set ℕ} {b g : ℕ → ℝ} {i j k m M : ℕ}

/-! ### The shift -/

/-- 1 at the points of A, else 0. -/
def markA (A : Set ℕ) (k : ℕ) : ℝ := open scoped Classical in if k ∈ A then 1 else 0

/-- The points of A move one step to the left. -/
def shiftA (A : Set ℕ) (k : ℕ) : ℕ := open scoped Classical in if k ∈ A then k - 1 else k

theorem markA_cases (A : Set ℕ) (k : ℕ) : markA A k = 0 ∨ markA A k = 1 := by
  unfold markA; split_ifs <;> simp

theorem markA_in (h : k ∈ A) : markA A k = 1 := by unfold markA; exact ite_eq_left h

theorem markA_out (h : k ∉ A) : markA A k = 0 := by unfold markA; exact ite_eq_right h

theorem shiftA_in (h : k ∈ A) : shiftA A k = k - 1 := by unfold shiftA; exact ite_eq_left h

theorem shiftA_out (h : k ∉ A) : shiftA A k = k := by unfold shiftA; exact ite_eq_right h

theorem shiftA_cast (hA : ∀ k ∈ A, Odd k) (k : ℕ) : (shiftA A k : ℝ) = k - markA A k := by
  by_cases h : k ∈ A
  · rw [shiftA_in h, markA_in h, Nat.cast_sub (hA k h).pos, Nat.cast_one]
  · rw [shiftA_out h, markA_out h, sub_zero]

theorem shiftA_psum (hA : ∀ k ∈ A, Odd k) (g : ℕ → ℝ) (k : ℕ) :
    psum g (shiftA A k) = psum g k - markA A k * g (k-1) := by
  by_cases h : k ∈ A
  · obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k-1, by have := (hA k h).pos; omega⟩
    rw [shiftA_in h, markA_in h, Nat.add_sub_cancel, psum_succ]; ring
  · rw [shiftA_out h, markA_out h]; ring

theorem shiftA_flag (hA : ∀ k ∈ A, Odd k) (g : ℕ → ℝ) (k : ℕ) :
    flagF g (shiftA A k) ≤ flagF g k := by
  by_cases h : k ∈ A
  · rw [shiftA_in h]; exact flag_left g (hA k h)
  · rw [shiftA_out h]

theorem shiftA_mono (A : Set ℕ) (h : i < j) : shiftA A i ≤ shiftA A j := by
  have h1 : shiftA A i ≤ i := by unfold shiftA; split_ifs <;> omega
  have h2 : j - 1 ≤ shiftA A j := by unfold shiftA; split_ifs <;> omega
  omega

/-- The new walls are not higher at the new place. -/
theorem shiftA_wall (hδ : 0 < δ) (he : 0 < e) (hS : ∀ k ∈ S, Odd k) (hA : ∀ k ∈ A, Odd k) (M : ℕ)
    (g : ℕ → ℝ) (k : ℕ) : wall δ e (S ∪ A) M g (shiftA A k) ≤ wall δ e S M g k := by
  by_cases h : k ∈ A
  · have h1 : Even (k-1) := by obtain ⟨a, ha⟩ := hA k h; exact ⟨a, by omega⟩
    have h2 : k - 1 ∉ S ∪ A := fun h2 =>
      Nat.not_odd_iff_even.2 h1 (h2.elim (hS _) (hA _))
    rw [shiftA_in h, wall_zero δ e M g h2]
    exact wall_nonneg hδ he g k
  · rw [shiftA_out h]
    by_cases h1 : k ∈ S
    · unfold wall
      rw [ite_eq_left (mem_union_left A h1), ite_eq_left h1]
    · have h2 : k ∉ S ∪ A := fun h2 => h2.elim h1 h
      rw [wall_zero δ e M g h2]
      exact wall_nonneg hδ he g k

open scoped Classical in
/-- The moved chain. Bins of length 0 are left out. -/
theorem opt_shift (c c' : ℕ → ℕ → ℝ) (hA : 0 ∉ A) (n : ℕ) :
    opt c' (shiftA A n) ≤ binSum c (fun i j =>
      if shiftA A i = shiftA A j then 0 else c' (shiftA A i) (shiftA A j)) n := by
  induction n using chain_ind c with
  | h0 => rw [shiftA_out hA, binSum_zero, opt_zero]
  | hs n hn ih =>
    rw [binSum_pos _ _ hn]
    split_ifs with h
    · rw [← h]; linarith
    · have h1 := shiftA_mono A (prev_lt c hn)
      have := opt_le c' (lt_of_le_of_ne h1 h)
      linarith

/-! ### One bin -/

/-- The errors of a bin with one end that moves. -/
def binErr (δ e : ℝ) (g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  4 * (MeshExcess.slope g i j ^ 2 / ((j:ℝ) - i)) + 7/12 * ((δ*√δ)^2 * ((j:ℝ) - i)^2) +
    2 * e * (1/((j:ℝ) - i))^2 + 2 * (√e * (δ*√δ))

theorem binErr_nonneg (hδ : 0 < δ) (he : 0 < e) (g : ℕ → ℝ) (h : i < j) : 0 ≤ binErr δ e g i j := by
  have := len_pos h
  unfold binErr; positivity

/-- The whole change of a bin. -/
def binMove (δ e : ℝ) (A : Set ℕ) (g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  2 * (MeshExcess.slope g i j * (-(markA A j * g (j-1)) - -(markA A i * g (i-1)))) +
    (-MeshExcess.slope g i j ^ 2) * (-markA A j - -markA A i) +
    8/((j:ℝ) - i) * (markA A i * g (i-1)^2 + markA A j * g (j-1)^2) +
    binErr δ e g i j * (markA A i + markA A j)

/-- The numbers of `shift_bin`. -/
theorem shift_core {n v η w e f f' : ℝ} (hn : 1 ≤ n + v) (hv : -1 ≤ v) (hv1 : v ≤ 1) (hn1 : 1 ≤ n)
    (he : 0 < e) (hη : 0 < η) (hw : 0 < w) (hf : f' ≤ f) (hf0 : 0 ≤ f') (hf2 : f ≤ 2) :
    η^2*(n+v)^3/12 + e/(n+v) + w*η*(n+v)*f' ≤
      η^2*n^3/12 + e/n + w*η*n*f + (7/12*(η^2*n^2) + 2*e*(1/n)^2 + 2*(w*η)) := by
  have hn0 : 0 < n := by linarith
  have hv0 : 0 < n + v := by linarith
  have h1 : (n+v)^3 ≤ n^3 + 7*n^2 := by
    have h5 : (n+v)^3 ≤ (n+1)^3 := pow_le_pow_left₀ hv0.le (by linarith) 3
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
  have h3 : e/(n+v) ≤ e/n + 2*e*(1/n)^2 := by
    have e1 : e/n + 2*e*(1/n)^2 = e*(n+2)/n^2 := by field_simp
    rw [e1, div_le_div_iff₀ hv0 (by positivity)]
    have : n^2 ≤ (n+2)*(n+v) := by nlinarith
    nlinarith
  have h4 : (n+v)*f' ≤ n*f + 2 := by
    have : (n+v)*f' ≤ (n+v)*f := mul_le_mul_of_nonneg_left hf hv0.le
    have h5 : v*f ≤ 1*f := mul_le_mul_of_nonneg_right hv1 (hf0.trans hf)
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ w*η by positivity)
  linarith

open scoped Classical in
theorem shift_bin (hδ : 0 < δ) (he : 0 < e) (hS : ∀ k ∈ S, Odd k) (hA : ∀ k ∈ A, Odd k) (M : ℕ)
    (g : ℕ → ℝ) (h : i < j) :
    (if shiftA A i = shiftA A j then 0 else
        wallCost δ e (S ∪ A) M g (shiftA A i) (shiftA A j)) ≤
      wallCost δ e S M g i j + binMove δ e A g i j := by
  have hn := len_pos h
  have hn1 := one_le_len h
  have hη := unit_pos hδ
  have hw : 0 < √e := Real.sqrt_pos.2 he
  split_ifs with h1
  · -- the bin has one cell and vanishes
    have hjA : j ∈ A := by
      by_contra hj
      rw [shiftA_out hj] at h1
      have : shiftA A i ≤ i := by unfold shiftA; split_ifs <;> omega
      omega
    have hj1 := (hA j hjA).pos
    have hiA : i ∉ A := fun hi => by
      rw [shiftA_in hjA, shiftA_in hi] at h1
      have := (hA i hi).pos
      omega
    rw [shiftA_in hjA, shiftA_out hiA] at h1
    have h2 : j = i + 1 := by omega
    have e1 : (j:ℝ) - i = 1 := by rw [h2]; push_cast; ring
    have e2 : MeshExcess.slope g i j = g i := by
      unfold MeshExcess.slope; rw [e1, h2, psum_succ]; ring
    have e3 : j - 1 = i := by omega
    have h3 := binErr_nonneg hδ he g h
    have h4 := base_le_fin hδ he (wall_nonneg (S := S) (M := M) hδ he g) g h
    have h5 := baseCost_nonneg (δ*√δ) g h
    unfold binMove
    rw [markA_in hjA, markA_out hiA, e1, e2, e3]
    nlinarith [sq_nonneg (g i)]
  · have h2 : shiftA A i + 1 ≤ shiftA A j := lt_of_le_of_ne (shiftA_mono A h) h1
    have h2' : (shiftA A i : ℝ) + 1 ≤ shiftA A j := by exact_mod_cast h2
    have hwall := shiftA_wall hδ he hS hA M g j
    have f1 := shiftA_flag hA g i
    have f2 := shiftA_flag hA g j
    have f3 := flagF_nonneg g (shiftA A i)
    have f4 := flagF_nonneg g (shiftA A j)
    have f5 := flagF_le_one g i
    have f6 := flagF_le_one g j
    have hb := binErr_nonneg hδ he g h
    unfold wallCost finCost baseCost
    rw [shiftA_cast hA, shiftA_cast hA] at h2' ⊢
    rw [shiftA_psum hA, shiftA_psum hA]
    have hai := markA_cases A i
    have haj := markA_cases A j
    unfold binMove
    unfold binErr MeshExcess.slope at *
    set n := (j:ℝ) - i with hndef
    set D := psum g j - psum g i with hD
    set v := -markA A j - -markA A i with hvdef
    have e1 : (j:ℝ) - markA A j - (i - markA A i) = n + v := by rw [hndef, hvdef]; ring
    have e2 : psum g j - markA A j * g (j-1) - (psum g i - markA A i * g (i-1)) =
        D + (-(markA A j * g (j-1)) - -(markA A i * g (i-1))) := by rw [hD]; ring
    rw [e1, e2]
    have hnv : 1 ≤ n + v := by rw [← e1]; linarith
    set y := -(markA A j * g (j-1)) - -(markA A i * g (i-1)) with hy
    have hv : -1 ≤ v ∧ v ≤ 1 := by
      rw [hvdef]
      rcases hai with h | h <;> rcases haj with h' | h' <;> rw [h, h'] <;> norm_num
    have hc := shift_core (η := δ*√δ) (w := √e) (e := e) (f := flagF g i + flagF g j)
      (f' := flagF g (shiftA A i) + flagF g (shiftA A j)) hnv hv.1 hv.2 hn1 he hη hw
      (by linarith) (by linarith) (by linarith)
    by_cases h0 : markA A i = 0 ∧ markA A j = 0
    · -- nothing moves
      have h5 : v = 0 := by rw [hvdef, h0.1, h0.2]; ring
      have h6 : y = 0 := by rw [hy, h0.1, h0.2]; ring
      have h7 : i ∉ A := fun h => by have := markA_in h; rw [h0.1] at this; norm_num at this
      have h8 : j ∉ A := fun h => by have := markA_in h; rw [h0.2] at this; norm_num at this
      rw [h5, h6, h0.1, h0.2, shiftA_out h7, shiftA_out h8]
      rw [shiftA_out h8] at hwall
      simp only [add_zero, mul_zero, zero_mul]
      linarith
    · have ha1 : 1 ≤ markA A i + markA A j := by
        rcases hai with h | h <;> rcases haj with h' | h' <;> rw [h, h'] at h0 ⊢ <;>
          first | exact absurd ⟨rfl, rfl⟩ h0 | norm_num
      have hsq := square_change (S := D) (y := y) hn (by linarith : 0 < n + v)
        (by linarith [hv.1]) rfl (by nlinarith [hv.1, hv.2])
      have h6 : 4*(y^2/n) ≤ 8/n*(markA A i * g (i-1)^2 + markA A j * g (j-1)^2) := by
        have h7 : y^2 ≤ 2*(markA A i * g (i-1)^2 + markA A j * g (j-1)^2) := by
          have k1 : markA A i * g (i-1)^2 = (markA A i * g (i-1))^2 := by
            rcases hai with h | h <;> rw [h] <;> ring
          have k2 : markA A j * g (j-1)^2 = (markA A j * g (j-1))^2 := by
            rcases haj with h | h <;> rw [h] <;> ring
          rw [hy, k1, k2]
          linarith [sq_nonneg (markA A i * g (i-1) + markA A j * g (j-1))]
        have h8 : 8/n*(markA A i * g (i-1)^2 + markA A j * g (j-1)^2) =
          4*(2*(markA A i * g (i-1)^2 + markA A j * g (j-1)^2)/n) := by ring
        rw [h8]; gcongr
      have h9 := le_mul_of_one_le_right hb ha1
      linarith

/-! ### One knot -/

/-- All terms at one knot. a, c are the lengths of its bins in cells and s, t the slopes. -/
theorem shift_knot {a c s t G w : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hw : 0 < w) (hw1 : w ≤ 1)
    (ha : 0 < a) (hc : 0 < c) (h1 : w ≤ 2*(δ*√δ)*(a*c)) (h2 : |t - s| ≤ 3/2*(δ*√δ)*(a+c))
    (h3 : 1/a + 1/c ≤ 2*(δ*√δ)*(a+c)/w) :
    2*((t - s)*G) + (s^2 - t^2) + 8*G^2*(1/a + 1/c) +
      ((4*(s^2/a) + 7/12*((δ*√δ)^2*a^2) + 2*w^2*(1/a)^2 + 2*(w*(δ*√δ))) +
        (4*(t^2/c) + 7/12*((δ*√δ)^2*c^2) + 2*w^2*(1/c)^2 + 2*(w*(δ*√δ)))) ≤
      8*(|t - s| * |G| + G^2*(1/a + 1/c)) +
        87/w^3*(δ*(δ*(a+c) + (δ*(a+c))^3 + s^2*a + t^2*c)) := by
  have hq : 0 < √δ := Real.sqrt_pos.2 hδ
  have hq1 : √δ ≤ 1 := Real.sqrt_le_one.2 hδ1
  have hqq : √δ^2 = δ := Real.sq_sqrt hδ.le
  have hl : 0 < a + c := by positivity
  have hη2 : (δ*√δ)^2 = δ^3 := unit_sq hδ
  set r := √δ
  obtain ⟨z, hz⟩ : ∃ z, z = δ*(a+c) := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz2 : 2*z^2 ≤ z + z^3 := by nlinarith [mul_nonneg hz0.le (sq_nonneg (z-1))]
  obtain ⟨q, hqd⟩ : ∃ q, q = s^2*a + t^2*c := ⟨_, rfl⟩
  have q1 : 0 ≤ s^2*a := by positivity
  have q2 : 0 ≤ t^2*c := by positivity
  have hz3 : 0 < z^3 := by positivity
  have hw3 : w^3 ≤ w := by
    calc w^3 = w*w^2 := by ring
      _ ≤ w*1 := by gcongr; exact pow_le_one₀ hw.le hw1
      _ = w := mul_one w
  -- the linear term
  have t1 : 2*((t - s)*G) ≤ 2*(|t - s| * |G|) := by
    rw [← abs_mul]; linarith [le_abs_self ((t-s)*G)]
  -- the squares of the slopes
  have t2 : s^2 - t^2 ≤ δ*(4*(z + z^3 + q)) := by
    have h4 : s^2 - t^2 ≤ |t-s| * |t+s| := by
      rw [← abs_mul, show (t-s)*(t+s) = -(s^2 - t^2) by ring, abs_neg]; exact le_abs_self _
    have h5 : r*(a+c)*|t+s| ≤ 5/2*(z + z^3 + q) := by
      have k1 : r*(a+c)*|t-s| ≤ 3/2*z^2 := by
        calc r*(a+c)*|t-s| ≤ r*(a+c)*(3/2*(δ*r)*(a+c)) := by gcongr
          _ = 3/2*δ*r^2*(a+c)^2 := by ring
          _ = _ := by rw [hqq, hz]; ring
      have k2 (x : ℝ) : r*(2*|x|) ≤ δ + x^2 := by
        nlinarith [sq_nonneg (r - |x|), sq_abs x]
      rcases le_total a c with hac | hac
      · have h6 : |t+s| ≤ 2*|t| + |t-s| := by
          calc |t+s| = |2*t - (t-s)| := by ring_nf
            _ ≤ |2*t| + |t-s| := abs_sub _ _
            _ = _ := by rw [abs_mul, abs_two]
        have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ r*(a+c) by positivity)
        have h8 := mul_le_mul_of_nonneg_left (k2 t) hl.le
        have h9 : (a+c)*t^2 ≤ 2*(t^2*c) := by nlinarith [sq_nonneg t]
        linarith
      · have h6 : |t+s| ≤ 2*|s| + |t-s| := by
          calc |t+s| = |2*s + (t-s)| := by ring_nf
            _ ≤ |2*s| + |t-s| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_two]
        have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ r*(a+c) by positivity)
        have h8 := mul_le_mul_of_nonneg_left (k2 s) hl.le
        have h9 : (a+c)*s^2 ≤ 2*(s^2*a) := by nlinarith [sq_nonneg s]
        linarith
    have h6 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (t+s))
    have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 3/2*δ by positivity)
    have h8 : 0 ≤ δ*(z + z^3 + q) := by rw [hqd]; positivity
    linarith
  -- the squares over the lengths
  have t3 : 4*(s^2/a + t^2/c) ≤ 72/w^3*(δ*(z^3 + q)) := by
    have h4 : δ*r ≤ δ*r/w := le_div_self (by positivity) hw hw1
    have h5 := (knot_terms (η := δ*r/w) (s := s) (t := t) (x := 0) (u := 0) (by positivity) ha hc
      (by rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hw]; linarith)
      (h2.trans (by gcongr)) (h3.trans_eq (by ring)) (by norm_num)).2.2
    have h6 : 4*(δ*r/w)*(a*s^2 + c*t^2) ≤ 18/w^3*(δ*q) := by
      calc 4*(δ*r/w)*(a*s^2 + c*t^2) = 4/w*(δ*r*q) := by rw [hqd]; ring
        _ ≤ 18/w^3*(δ*1*q) := by
            have : 0 ≤ q := by rw [hqd]; positivity
            gcongr; norm_num
        _ = _ := by ring
    have h7 : 18*(δ*r/w)*((δ*r/w)^2*(a+c)^3) ≤ 18/w^3*(δ*z^3) := by
      have e1 : 18*(δ*r/w)*((δ*r/w)^2*(a+c)^3) = 18/w^3*(δ*r*((δ*r)^2*(a+c)^3)) := by
        field_simp
      have e2 : (δ*r)^2*(a+c)^3 = z^3 := by rw [hη2, hz]; ring
      rw [e1, e2]
      have h8 : δ*r*z^3 ≤ δ*1*z^3 := by gcongr
      rw [mul_one] at h8
      gcongr
    have h9 : 72/w^3*(δ*(z^3 + q)) = 4*(18/w^3*(δ*q) + 18/w^3*(δ*z^3)) := by ring
    rw [h9]
    linarith
  -- the cubes
  have t4 : 7/12*((δ*r)^2*a^2) + 7/12*((δ*r)^2*c^2) ≤ δ*z^2 := by
    have h4 : (δ*r)^2*a^2 + (δ*r)^2*c^2 ≤ δ*z^2 := by
      have e1 : δ*z^2 = (δ*r)^2*a^2 + (δ*r)^2*c^2 + 2*δ^3*(a*c) := by rw [hη2, hz]; ring
      have : 0 ≤ 2*δ^3*(a*c) := by positivity
      linarith
    have : 0 ≤ (δ*r)^2*a^2 := by positivity
    have : 0 ≤ (δ*r)^2*c^2 := by positivity
    linarith
  -- the penalty
  have t5 : 2*w^2*(1/a)^2 + 2*w^2*(1/c)^2 ≤ 8*(δ*z^2) := by
    have h4 : (1/a)^2 + (1/c)^2 ≤ (2*(δ*r)*(a+c)/w)^2 := by
      have h5 := pow_le_pow_left₀ (show 0 ≤ 1/a + 1/c by positivity) h3 2
      have : 0 ≤ 2*(1/a)*(1/c) := by positivity
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*w^2 by positivity)
    have e1 : 2*w^2*(2*(δ*r)*(a+c)/w)^2 = 8*((δ*r)^2*(a+c)^2) := by field_simp; ring
    have e2 : (δ*r)^2*(a+c)^2 = δ*z^2 := by rw [hη2, hz]; ring
    rw [e1, e2] at h5
    linarith
  -- the tax
  have t6 : 4*(w*(δ*r)) ≤ 2*(δ*z^2) := by
    have h4 : 4*(a*c) ≤ (a+c)^2 := by nlinarith [sq_nonneg (a-c)]
    have h5 : w*(δ*r) ≤ 2*(δ*r)*(a*c)*(δ*r) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (δ*r)^2 by positivity)
    have e2 : (δ*r)^2*(a+c)^2 = δ*z^2 := by rw [hη2, hz]; ring
    rw [e2] at h6
    linarith
  have hw4 : 1 ≤ 1/w^3 := (one_le_div (by positivity)).2 (hw3.trans hw1)
  have hq0 : 0 ≤ q := by rw [hqd]; positivity
  have t7 : δ*(4*(z + z^3 + q)) + 11*(δ*z^2) ≤ 15/w^3*(δ*(z + z^3 + q)) := by
    have h4 : δ*(4*(z + z^3 + q)) + 11*(δ*z^2) ≤ 15*(δ*(z + z^3 + q)) := by
      have := mul_le_mul_of_nonneg_left hz2 hδ.le
      have : 0 ≤ δ*q := by positivity
      have : 0 ≤ δ*(z + z^3) := by positivity
      linarith
    refine h4.trans ?_
    have h5 := mul_le_mul_of_nonneg_right hw4 (show 0 ≤ 15*(δ*(z + z^3 + q)) by positivity)
    rw [one_mul] at h5
    exact h5.trans_eq (by ring)
  have t8 : 72/w^3*(δ*(z^3 + q)) ≤ 72/w^3*(δ*(z + z^3 + q)) := by gcongr; linarith
  have t9 : 0 ≤ |t - s| * |G| := by positivity
  rw [← hz, show z + z^3 + s^2*a + t^2*c = z + z^3 + q by rw [hqd]; ring]
  have e1 : 87/w^3*(δ*(z + z^3 + q)) =
    72/w^3*(δ*(z + z^3 + q)) + 15/w^3*(δ*(z + z^3 + q)) := by ring
  rw [e1]
  linarith

/-! ### The sum -/

/-- **Rounding.** All knots of P(S) in A move one step to the left. S and A are any sets of odd
points. This is `round_le` with the price given knot by knot. -/
theorem round_set : ∃ K : ℝ, 0 < K ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → ∃ Kₑ : ℝ, 0 < Kₑ ∧
    ∀ (δ : ℝ) (M : ℕ) (S A : Set ℕ) (g : ℕ → ℝ), 0 < δ → δ ≤ 1 → Even M → (∀ k ∈ S, Odd k) →
      (∀ k ∈ A, Odd k) → cost δ e (S ∪ A) M g ≤ cost δ e S M g +
        knotSum (chain δ e S M g) (open scoped Classical in fun i p j =>
          if p ∈ A then K * moveMain δ g i p j + Kₑ * moveRest δ g i p j else 0) := by
  classical
  refine ⟨8, by norm_num, fun e he he1 => ?_⟩
  have hw : 0 < √e := Real.sqrt_pos.2 he
  have hw1 : √e ≤ 1 := Real.sqrt_le_one.2 he1
  refine ⟨87/√e^3, by positivity, fun δ M S A g hδ hδ1 hM hS hA => ?_⟩
  have hq : 0 < √δ := Real.sqrt_pos.2 hδ
  have h0A : 0 ∉ A := fun h => by simpa using hA 0 h
  have hMA : M ∉ A := fun h => Nat.not_even_iff_odd.2 (hA M h) hM
  have m0 : markA A 0 = 0 := markA_out h0A
  have mM : markA A M = 0 := markA_out hMA
  set c := wallCost δ e S M g with hc
  have h1 := opt_shift c (wallCost δ e (S ∪ A) M g) h0A M
  rw [shiftA_out hMA] at h1
  have h2 := h1.trans (binSum_mono fun i j h _ => shift_bin hδ he hS hA M g h)
  unfold binMove at h2
  rw [← hc, binSum_add, binSum_add, binSum_add, binSum_add, binSum_self, binSum_mul,
    sum_by_parts c _ (fun k => -(markA A k * g (k-1))) (by simp [m0]) (by simp [mM]),
    sum_by_parts c (fun i j => -MeshExcess.slope g i j ^ 2) (fun k => -markA A k) (by simp [m0])
      (by simp [mM]),
    binSum_ends c (fun i j => 8/((j:ℝ) - i)) (fun k => markA A k * g (k-1)^2) (by simp [m0])
      (by simp [mM]),
    binSum_ends c (fun i j => binErr δ e g i j) (markA A) m0 mM] at h2
  rw [chain, knotSum_pts, show finCost δ e (wall δ e S M g) g = c from rfl]
  change opt (wallCost δ e (S ∪ A) M g) M ≤ opt c M + _
  refine h2.trans ?_
  have h3 : MeshExcess.knotSum c (fun i k j => 2 * -1 *
      ((MeshExcess.slope g k j - MeshExcess.slope g i k) * -(markA A k * g (k-1))) +
      -1 * ((-MeshExcess.slope g k j ^ 2 - -MeshExcess.slope g i k ^ 2) * -markA A k) +
      markA A k * g (k-1)^2 * (8/((k:ℝ) - i) + 8/((j:ℝ) - k)) +
      markA A k * (binErr δ e g i k + binErr δ e g k j)) M ≤
      MeshExcess.knotSum c (fun i p j =>
        if p ∈ A then 8 * moveMain δ g i p j + 87/√e^3 * moveRest δ g i p j else 0) M := by
    refine MeshExcess.knotSum_mono' fun i k j hik hkj _ ho => ?_
    split_ifs with hk
    · obtain ⟨k1, k2, k3⟩ := fin_knot hδ he (wall_nonneg hδ he g k) g hik hkj ho
      have ha := len_pos hik
      have hb := len_pos hkj
      have el : (j:ℝ) - i = ((k:ℝ) - i) + ((j:ℝ) - k) := by ring
      rw [el] at k2 k3
      have k4 := shift_knot (G := g (k-1)) hδ hδ1 hw hw1 ha hb k1 k2 k3
      rw [Real.sq_sqrt he.le] at k4
      have e1 : √δ * |kink δ g i k j| = |MeshExcess.slope g k j - MeshExcess.slope g i k| := by
        rw [kink, abs_div, abs_of_pos hq, mul_div_cancel₀ _ hq.ne']
      have e2 : δ * g (k-1)^2 * (1 / (δ * ((k:ℝ) - i)) + 1 / (δ * ((j:ℝ) - k))) =
          g (k-1)^2 * (1 / ((k:ℝ) - i) + 1 / ((j:ℝ) - k)) := by field_simp
      unfold moveMain moveRest
      rw [e1, e2, el, markA_in hk]
      refine le_trans (le_of_eq ?_) k4
      unfold binErr
      ring
    · rw [markA_out hk]; simp
  rw [MeshExcess.knotSum_add, MeshExcess.knotSum_add, MeshExcess.knotSum_add,
    MeshExcess.knotSum_mul, MeshExcess.knotSum_mul] at h3
  linarith

end OracleCount.PhiFinite
