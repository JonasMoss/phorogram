import TameRate.Steady

/-! # The loss on a steady side

`steady_floor`: every histogram loses a multiple of ∫ low on a steady side. Add the bound of `good_floor` over finitely
many dyadic pieces that carry at least half of the integral.

`steady_costs`: bins with costs of at most a multiple of n ∫ low. Use the bins of `good_costs` on the dyadic pieces as
long as n |x-p| f(x) ≥ 1/2, and one bin for the rest. On the rest, low is at least k² f². -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk Fixed

variable {f g : ℝ → ℝ} {n : ℕ} {s : Bool} {p R k a b m x y r c d : ℝ}

theorem lft_le (hab : a ≤ b) : lft s p a b ≤ rgt s p a b := by rw [← sub_nonneg, rgt_sub_lft]; linarith

theorem lft_lt (hab : a < b) : lft s p a b < rgt s p a b := by rw [← sub_pos, rgt_sub_lft]; linarith

theorem side_in (ha : 0 ≤ a) (hb : b ≤ R) : lft s p 0 R ≤ lft s p a b ∧ rgt s p a b ≤ rgt s p 0 R := by
  cases s <;> simp [lft, rgt] <;> constructor <;> linarith

theorem side_join (hf : SDens f) (h0 : 0 ≤ lft s p a b) (h1 : rgt s p a b ≤ 1) (ham : a ≤ m) (hmb : m ≤ b)
    (h : Floor f n (lft s p a m) (rgt s p a m) c) (h' : Floor f n (lft s p m b) (rgt s p m b) d) :
    Floor f n (lft s p a b) (rgt s p a b) (c+d) := by
  cases s <;> simp only [lft, rgt, Bool.false_eq_true, ite_false, ite_true] at *
  · rw [add_comm]; exact h'.join hf h h0 (by linarith) (by linarith) h1
  · exact h.join hf h' h0 (by linarith) (by linarith) h1

theorem side_costs (ham : a ≤ m) (hmb : m ≤ b)
    (h : Costs f n (lft s p a m) (rgt s p a m) c) (h' : Costs f n (lft s p m b) (rgt s p m b) d) :
    Costs f n (lft s p a b) (rgt s p a b) (c+d) := by
  cases s <;> simp only [lft, rgt, Bool.false_eq_true, ite_false, ite_true] at *
  · rw [add_comm]; exact h'.join h (by linarith) (by linarith)
  · exact h.join h' (by linarith) (by linarith)

theorem side_int (hg : ∀ a b, IntervalIntegrable g volume a b) :
    (∫ x in lft s p a m..rgt s p a m, g x) + ∫ x in lft s p m b..rgt s p m b, g x =
      ∫ x in lft s p a b..rgt s p a b, g x := by
  cases s <;> simp only [lft, rgt, Bool.false_eq_true, ite_false, ite_true]
  · rw [add_comm]; exact intervalIntegral.integral_add_adjacent_intervals (hg _ _) (hg _ _)
  · exact intervalIntegral.integral_add_adjacent_intervals (hg _ _) (hg _ _)

/-- The integral near p tends to 0. -/
theorem side_zero (hg : ∀ a b, IntervalIntegrable g volume a b) :
    Tendsto (fun x => ∫ t in lft s p 0 x..rgt s p 0 x, g t) (𝓝 0) (𝓝 0) := by
  have h1 := intervalIntegral.continuous_primitive hg p
  cases s
  · have h2 : Continuous fun x : ℝ => -∫ t in p..(p-x), g t := (h1.comp (continuous_const.sub continuous_id)).neg
    simp only [← intervalIntegral.integral_symm] at h2
    simpa [lft, rgt] using h2.tendsto 0
  · have h2 : Continuous fun x : ℝ => ∫ t in p..(p+x), g t := h1.comp (continuous_const.add continuous_id)
    simpa [lft, rgt] using h2.tendsto 0

/-- The distance r/2^j. -/
def dy (r : ℝ) (j : ℕ) : ℝ := r/2^j

theorem dy_pos (hr : 0 < r) (j : ℕ) : 0 < dy r j := by unfold dy; positivity

theorem dy_zero : dy r 0 = r := by simp [dy]

theorem dy_succ (r : ℝ) (j : ℕ) : 2*dy r (j+1) = dy r j := by unfold dy; rw [pow_succ]; field_simp

theorem dy_le (hr : 0 < r) (j : ℕ) : dy r j ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))

theorem dy_tend (r : ℝ) : Tendsto (dy r) atTop (𝓝 0) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul r
  rw [mul_zero] at this
  refine this.congr fun j => ?_
  simp only [dy]; rw [one_div, inv_pow, div_eq_mul_inv]

/-- **A steady side, from below.** -/
theorem steady_floor (hk : 0 < k) (hk1 : k ≤ 1) : ∃ c > 0, ∀ {f : ℝ → ℝ}, SDens f → ∀ {n : ℕ}, 2 ≤ n →
    ∀ {s : Bool} {p R r : ℝ}, Steady f s p R k → 0 < r → r < R →
      prim f (rgt s p 0 r) - prim f (lft s p 0 r) ≤ 1/2 →
      Floor f n (lft s p 0 r) (rgt s p 0 r) (c * ∫ x in lft s p 0 r..rgt s p 0 r, low f n x) := by
  obtain ⟨c, hc, H⟩ := good_floor (K := 4/k) (by rw [le_div_iff₀ hk]; linarith)
  refine ⟨c/2, by positivity, ?_⟩
  intro f h n hn s p R r hs hr hrR hP
  have hL := low_int h n
  have h0 : 0 ≤ lft s p 0 r := hs.left.trans (side_in le_rfl hrR.le).1
  have h1 : rgt s p 0 r ≤ 1 := (side_in le_rfl hrR.le).2.trans hs.right
  have key (j : ℕ) : Floor f n (lft s p (dy r j) r) (rgt s p (dy r j) r)
      (c * ∫ x in lft s p (dy r j) r..rgt s p (dy r j) r, low f n x) := by
    induction j with
    | zero =>
      have e : lft s p r r = rgt s p r r := by have := rgt_sub_lft (s := s) (p := p) (a := r) (b := r); linarith
      rw [dy_zero, e, intervalIntegral.integral_same, mul_zero]; exact .zero le_rfl
    | succ j ih =>
      have hd := dy_pos hr (j+1)
      have e := dy_succ r j
      have hj := dy_le hr j
      have i1 := side_in (s := s) (p := p) hd.le hj
      have g := hs.good hd (by linarith)
      have h2 := H h hn g (by
        rw [e]
        have := h.mono i1.1
        have := h.mono i1.2
        linarith)
      rw [e] at h2
      have i2 := side_in (s := s) (p := p) hd.le le_rfl (b := r)
      have h3 := side_join h (h0.trans i2.1) (i2.2.trans h1) (by linarith) hj h2 ih
      rwa [← mul_add, side_int hL] at h3
  have h2 : ∃ j, ∫ x in lft s p 0 r..rgt s p 0 r, low f n x ≤
      2 * ∫ x in lft s p (dy r j) r..rgt s p (dy r j) r, low f n x := by
    rcases (low_int_nonneg h n (lft_le hr.le) : 0 ≤ ∫ x in lft s p 0 r..rgt s p 0 r, low f n x).eq_or_lt with h3 | h3
    · exact ⟨0, by rw [← h3]; exact mul_nonneg two_pos.le (low_int_nonneg h n (lft_le (dy_le hr 0)))⟩
    · obtain ⟨j, hj⟩ := (((side_zero (s := s) (p := p) hL).comp (dy_tend r)).eventually_lt_const (half_pos h3)).exists
      refine ⟨j, ?_⟩
      have := side_int (s := s) (p := p) (a := 0) (m := dy r j) (b := r) hL
      simp only [Function.comp] at hj
      linarith
  obtain ⟨j, hj⟩ := h2
  have i2 := dy_pos hr j
  have h3 := side_join h h0 h1 i2.le (dy_le hr j) (.zero (lft_le i2.le)) (key j)
  refine h3.mono ?_
  rw [zero_add]
  have := mul_le_mul_of_nonneg_left hj hc.le
  linarith

namespace Steady

/-- The mass near p is at least a multiple of |x-p| f(x). -/
theorem mass_ge (hs : Steady f s p R k) (h : SDens f) (hx : 0 < x) (hxR : x < R) :
    x * f (pt s p x) / 4 ≤ ∫ t in lft s p 0 x..rgt s p 0 x, f t := by
  rw [← side_int (s := s) (p := p) (a := 0) (m := x/2) (b := x) h.int]
  have h1 : 0 ≤ ∫ t in lft s p 0 (x/2)..rgt s p 0 (x/2), f t :=
    intervalIntegral.integral_nonneg_of_forall (lft_le (by linarith)) h.nonneg
  have h2 := (mass_between h (lft_le (s := s) (p := p) (by linarith : x/2 ≤ x)) (c := f (pt s p x)/2)
    (d := 2*f (pt s p x)) fun t ht => by
      obtain ⟨y, hy, rfl⟩ := exists_pt ht
      obtain ⟨a1, a2⟩ := hs.double (by linarith [hy.1]) hy.2.le hxR (by linarith [hy.1])
      exact ⟨by linarith, a1⟩).1
  rw [h.prim_sub, rgt_sub_lft] at h2
  linarith

/-- **The last bin.** -/
theorem last (hs : Steady f s p R k) (h : SDens f) (hx : 0 < x) (hxR : x < R) (h1 : 1/8 ≤ n*(x*f (pt s p x)))
    (h2 : n*(x*f (pt s p x)) ≤ 1/2) : Costs f n (lft s p 0 x) (rgt s p 0 x)
      (n * (33/k^2 * ∫ t in lft s p 0 x..rgt s p 0 x, low f n t)) := by
  have hk := hs.kpos
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at h1; norm_num at h1
    · exact h0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlt := lft_lt (s := s) (p := p) hx
  have hS : IntervalIntegrable (fun t => f t ^ 2) volume (lft s p 0 x) (rgt s p 0 x) := by
    simpa using h.sq_int 0 (lft s p 0 x) (rgt s p 0 x)
  set S := ∫ t in lft s p 0 x..rgt s p 0 x, f t ^ 2
  have hlow : k^2*S ≤ ∫ t in lft s p 0 x..rgt s p 0 x, low f n t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hlt.le (hS.const_mul _) (low_int h _ _ _) fun t ht => ?_
    obtain ⟨y, hy, rfl⟩ := exists_pt ht
    have my : y ∈ Ioo 0 R := ⟨hy.1, hy.2.trans hxR⟩
    have hf := hs.fpos y my
    have h3 := hs.up my ⟨hx, hxR⟩ hy.2.le
    simp only at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hn'.le
    refine le_min (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hk.le hs.kone)) ?_
    rw [← mul_pow]
    refine le_root hn (by positivity) ?_
    have h5 := (hs.slope y my).1
    refine le_of_mul_le_mul_left ?_ my.1
    have h6 : k^2 ≤ 1 := pow_le_one₀ hk.le hs.kone
    have h7 : (n:ℝ)*(y*f (pt s p y))*k^2 ≤ 1*1 := mul_le_mul (by linarith) h6 (by positivity) (by norm_num)
    calc y*(n*(k*f (pt s p y))^3) = (n*(y*f (pt s p y))*k^2)*(k*f (pt s p y)^2) := by ring
      _ ≤ 1*1*(k*f (pt s p y)^2) := by gcongr
      _ = f (pt s p y)*(k*f (pt s p y)) := by ring
      _ ≤ f (pt s p y)*(y*|deriv f (pt s p y)|) := by gcongr
      _ = _ := by ring
  have hS0 : 0 ≤ S := intervalIntegral.integral_nonneg_of_forall hlt.le fun _ => sq_nonneg _
  refine (bin_cost hlt).mono ?_
  have b1 : bias f (lft s p 0 x) (rgt s p 0 x) ≤ S := by simpa using h.bias_le hlt 0
  have b2 : SquareRisk.Block.height f (lft s p 0 x) (rgt s p 0 x) ≤ 32*(n*S) := by
    have e : SquareRisk.Block.height f (lft s p 0 x) (rgt s p 0 x) = (∫ t in lft s p 0 x..rgt s p 0 x, f t)/x := by
      rw [SquareRisk.Block.height, rgt_sub_lft, sub_zero, h.prim_sub]
    have h3 := hs.mass_ge h hx hxR
    have h4 := sq_integral_le (h.int _ _) hS hlt.le
    rw [rgt_sub_lft, sub_zero] at h4
    set F := ∫ t in lft s p 0 x..rgt s p 0 x, f t
    have h5 : 1/32 ≤ n*F := by
      have := mul_le_mul_of_nonneg_left h3 hn'.le
      linarith
    have hF : 0 < F := by
      by_contra! hc
      have := mul_nonpos_of_nonneg_of_nonpos hn'.le hc
      linarith
    rw [e, div_le_iff₀ hx]
    have h6 := mul_le_mul_of_nonneg_left h4 hn'.le
    have h7 := mul_le_mul_of_nonneg_right h5 hF.le
    linarith
  have b3 := mul_le_mul_of_nonneg_left b1 hn'.le
  have b4 := mul_le_mul_of_nonneg_left hlow hn'.le
  have e : (n:ℝ)*(33/k^2*(k^2*S)) = 33*(n*S) := by field_simp
  calc _ ≤ 33*(n*S) := by linarith
    _ = _ := e.symm
    _ ≤ _ := by gcongr

end Steady

/-- **A steady side, from above.** -/
theorem steady_costs (h : SDens f) (hs : Steady f s p R k) (hr : 0 < r) (hrR : r < R)
    (h1 : 1/2 ≤ n*(r*f (pt s p r))) : Costs f n (lft s p 0 r) (rgt s p 0 r)
      (n * (16*(4/k)^4 * ∫ t in lft s p 0 r..rgt s p 0 r, low f n t)) := by
  have hk := hs.kpos
  have hk1 := hs.kone
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at h1; norm_num at h1
    · exact h0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hL := low_int h n
  set A := 16*(4/k)^4 with hA
  have hex : ∃ j, n*(dy r j*f (pt s p (dy r j))) < 1/2 := by
    obtain ⟨j, hj⟩ := (((side_zero (s := s) (p := p) h.int).comp (dy_tend r)).eventually_lt_const
      (by positivity : 0 < 1/(8*(n:ℝ)))).exists
    simp only [Function.comp] at hj
    have h2 := (hs.mass_ge h (dy_pos hr j) ((dy_le hr j).trans_lt hrR)).trans_lt hj
    rw [lt_div_iff₀ (by positivity)] at h2
    exact ⟨j, by linarith⟩
  classical
  obtain ⟨j, hj, hmin⟩ : ∃ j, n*(dy r j*f (pt s p (dy r j))) < 1/2 ∧
      ∀ i < j, 1/2 ≤ n*(dy r i*f (pt s p (dy r i))) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_lt.mp (Nat.find_min hex hi)⟩
  have key : ∀ i ≤ j, Costs f n (lft s p (dy r i) r) (rgt s p (dy r i) r)
      (n * (A * ∫ x in lft s p (dy r i) r..rgt s p (dy r i) r, low f n x)) := fun i hi => by
    induction i with
    | zero =>
      have e : lft s p r r = rgt s p r r := by have := rgt_sub_lft (s := s) (p := p) (a := r) (b := r); linarith
      rw [dy_zero, e, intervalIntegral.integral_same, mul_zero, mul_zero]
      exact ⟨∅, patch_empty _, by simp⟩
    | succ i ih =>
      have hd := dy_pos hr (i+1)
      have e := dy_succ r i
      have hj := dy_le hr i
      have g := hs.good hd (by linarith)
      have h2 := good_costs h g hn (by
        rw [rgt_sub_lft, e]
        have h3 := hmin i (by omega)
        have h4 : dy r i - dy r (i+1) = dy r i/2 := by linarith
        rw [h4]; linarith)
      rw [e] at h2
      have h3 := side_costs (by linarith) hj h2 (ih (by omega))
      rwa [← mul_add, ← mul_add, side_int hL] at h3
  obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := by
    rcases j with _ | i
    · rw [dy_zero] at hj; exact absurd h1 (not_le.mpr hj)
    · exact ⟨i, rfl⟩
  have hd := dy_pos hr (i+1)
  have e := dy_succ r i
  have hi := dy_le hr i
  have h3 := hmin i i.lt_succ_self
  have h4 : 1/8 ≤ n*(dy r (i+1)*f (pt s p (dy r (i+1)))) := by
    have h5 := (hs.double hd (by linarith : dy r (i+1) ≤ dy r i) (by linarith) e.ge).2
    have h6 : dy r i*f (pt s p (dy r i)) ≤ dy r i*(2*f (pt s p (dy r (i+1)))) :=
      mul_le_mul_of_nonneg_left h5 (dy_pos hr i).le
    have h7 := mul_le_mul_of_nonneg_left h6 hn'.le
    have h8 : (n:ℝ)*(dy r i*(2*f (pt s p (dy r (i+1))))) = 4*(n*(dy r (i+1)*f (pt s p (dy r (i+1))))) := by
      rw [← e]; ring
    linarith
  have hl := hs.last h hd (by linarith) h4 hj.le
  have hA' : 33/k^2 ≤ A := by
    have e1 : A = 4096/k^4 := by rw [hA]; field_simp; norm_num
    rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    have : k^4 ≤ k^2 := pow_le_pow_of_le_one hk.le hk1 (by norm_num)
    nlinarith [sq_nonneg k]
  have h5 := side_costs hd.le (dy_le hr (i+1)) (hl.mono (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hA' (low_int_nonneg h n (lft_le hd.le))) hn'.le)) (key (i+1) le_rfl)
  rwa [← mul_add, ← mul_add, side_int hL] at h5

end OracleCount.TameRate
