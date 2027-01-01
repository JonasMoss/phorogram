import RmgGap.Cell
import Mathlib

/-! # The least bias of a given number of bins

Give each bin the share ∫ f^(-1/3). Its bias is the cube of the share over 24, up to a relative
error w². So u bins that nearly cover [0,1] have a bias of nearly B/u² or more, and the best grid
of k bins attains B/k². -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.RmgGap
open HistogramAIC.LikelihoodPilot.Search.Mean.Grid

/-- The cube root of the density. -/
def cub (t : ℝ) := density t^(1/3:ℝ)

/-- The integral of f^(-1/3) over a bin. -/
def share (l r : ℝ) := 3/2*(cub r^2 - cub l^2)

/-- The leading constant of the bias: k bins have a bias of about B/k². -/
def biasConst := share 0 1^3/24

variable {l r t : ℝ}

theorem cub_cube (ht : 0 ≤ t) : cub t^3 = density t := by
  unfold cub
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by unfold density; linarith)]
  norm_num

theorem cub_pos (ht : 0 ≤ t) : 0 < cub t :=
  Real.rpow_pos_of_pos (by unfold density; linarith) _

theorem cub_mono (hl : 0 ≤ l) (h : l ≤ r) : cub l ≤ cub r :=
  Real.rpow_le_rpow (by unfold density; linarith) (by unfold density; linarith) (by norm_num)

theorem core_lower {q p : ℝ} (hp : 0 ≤ p) (h : 4*p ≤ q) : (q-p)^3 ≤ 27/16*q^2*(q-3*p) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = 4*p+d := ⟨q-4*p, by ring⟩
  have hd : 0 ≤ d := by linarith
  have : 27/16*(4*p+d)^2*(4*p+d-3*p) - (4*p+d-p)^3 =
    27/2*(p^2*d) + 99/16*(p*d^2) + 11/16*d^3 := by ring
  have : 0 ≤ 27/2*(p^2*d) + 99/16*(p*d^2) + 11/16*d^3 := by positivity
  linarith

theorem core_upper {q p : ℝ} (hp : 0 ≤ p) (h : 4*p ≤ q) (hq : 16 ≤ q^3) :
    27/16*q^2*(q-3*p) ≤ (q-p)^3*(1+(q-4*p)*(q-p)^2) := by
  have hq0 : 0 ≤ q := by linarith
  have h1 : (3/4*q)^3 ≤ (q-p)^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h2 : 3/2 ≤ (q-p)^3 := by linarith [show (3/4*q)^3 = 27/64*q^3 by ring]
  obtain ⟨d, rfl⟩ : ∃ d, q = 4*p+d := ⟨q-4*p, by ring⟩
  have hd : 0 ≤ d := by linarith
  have e : 27/16*(4*p+d)^2*(4*p+d-3*p) - (4*p+d-p)^3 =
    d*(27/2*p^2 + 99/16*(p*d) + 11/16*d^2) := by ring
  have h3 : 27/2*p^2 + 99/16*(p*d) + 11/16*d^2 ≤ (4*p+d-p)^3*(4*p+d-p)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    nlinarith [mul_nonneg hp hd, sq_nonneg d]
  have h4 := mul_le_mul_of_nonneg_left h3 hd
  have e2 : (4*p+d-p)^3*(1+(4*p+d-4*p)*(4*p+d-p)^2) =
    (4*p+d-p)^3 + d*((4*p+d-p)^3*(4*p+d-p)^2) := by ring
  rw [e2]
  linarith

theorem share_cube (hl : 0 ≤ l) (h : l ≤ r) :
    (r-l)^3/avg l r ≤ share l r^3 ∧ share l r^3 ≤ (r-l)^3/avg l r*(1+(r-l)^2) := by
  have hg := pos hl h
  have hB := cub_pos hl
  have hAB := cub_mono hl h
  have e1 : r - l = cub r^3 - cub l^3 := by
    rw [cub_cube hl, cub_cube (hl.trans h)]; unfold density; ring
  have e2 : avg l r = (cub r^3 + cub l^3)/2 := by
    rw [cub_cube hl, cub_cube (hl.trans h)]; unfold density avg; ring
  have e3 : 1/2 ≤ cub l^3 := by rw [cub_cube hl]; unfold density; linarith
  rw [e2] at hg ⊢
  rw [e1]
  unfold share
  generalize cub r = A at *
  generalize cub l = B at *
  have hp : 0 ≤ A*B := mul_nonneg (hB.le.trans hAB) hB.le
  have hq : 4*(A*B) ≤ (A+B)^2 := by nlinarith [sq_nonneg (A-B)]
  have h6 : 16 ≤ ((A+B)^2)^3 := by
    have h1 : (2*B)^3 ≤ (A+B)^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h2 : 4 ≤ (A+B)^3 := by nlinarith
    nlinarith
  have hd : 0 ≤ (A-B)^3 := pow_nonneg (sub_nonneg.mpr hAB) 3
  have k1 := mul_le_mul_of_nonneg_left (core_lower hp hq) hd
  have k2 := mul_le_mul_of_nonneg_left (core_upper hp hq h6) hd
  rw [div_le_iff₀ hg, div_mul_eq_mul_div ((A^3-B^3)^3), le_div_iff₀ hg]
  constructor
  · calc _ = (A-B)^3*((A+B)^2-A*B)^3 := by ring
      _ ≤ _ := k1
      _ = _ := by ring
  · calc _ = (A-B)^3*(27/16*((A+B)^2)^2*((A+B)^2-3*(A*B))) := by ring
      _ ≤ _ := k2
      _ = _ := by ring

theorem share_nonneg (hl : 0 ≤ l) (h : l ≤ r) : 0 ≤ share l r := by
  have := pow_le_pow_left₀ (cub_pos hl).le (cub_mono hl h) 2
  unfold share; linarith

/-- The share of a bin is at most twice its width. -/
theorem share_le (hl : 0 ≤ l) (h : l ≤ r) (hr : r ≤ 1) : share l r ≤ 2*(r-l) := by
  have hw : 0 ≤ r-l := sub_nonneg.mpr h
  have hw1 : r-l ≤ 1 := by linarith
  have hg := pos hl h
  have hg2 : 1/2 ≤ avg l r := by unfold avg; linarith
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
  refine (share_cube hl h).2.trans ?_
  have : (r-l)^3/avg l r ≤ 2*(r-l)^3 := by
    rw [div_le_iff₀ hg]; nlinarith [pow_nonneg hw 3]
  calc _ ≤ 2*(r-l)^3*(1+1) := by gcongr; nlinarith
    _ ≤ _ := by nlinarith [pow_nonneg hw 3]

theorem share_bounds : 1 ≤ share 0 1 ∧ share 0 1 ≤ 2 := by
  have h := (share_cube le_rfl zero_le_one).1
  refine ⟨?_, by simpa using share_le le_rfl zero_le_one le_rfl⟩
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (share_nonneg le_rfl zero_le_one) ?_
  refine le_trans (le_of_eq ?_) h
  unfold avg; norm_num

theorem biasConst_bounds : 1/24 ≤ biasConst ∧ biasConst ≤ 1/3 := by
  have h1 := pow_le_pow_left₀ zero_le_one share_bounds.1 3
  have h2 := pow_le_pow_left₀ (by linarith [share_bounds.1]) share_bounds.2 3
  unfold biasConst
  constructor <;> linarith

theorem cell_share_lower (hl : 0 ≤ l) (h : l ≤ r) : share l r^3 ≤ 24*(1+(r-l)^2)*cell l r := by
  have h1 := cell_lower hl h
  have hg := pos hl h
  have e : (r-l)^3/avg l r = 24*((r-l)^3/(24*avg l r)) := by field_simp
  have := (share_cube hl h).2
  rw [e] at this
  nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1+(r-l)^2 by positivity)]

theorem cell_nonneg (hl : 0 ≤ l) (h : l ≤ r) : 0 ≤ cell l r :=
  le_trans (div_nonneg (pow_nonneg (sub_nonneg.mpr h) 3) (by linarith [pos hl h])) (cell_lower hl h)

variable {j : ℕ} {L R : Fin (j+1) → ℝ}

theorem bias_cells (h : Ok L R) : bias L R = ∑ i, cell (L i) (R i) := by
  unfold bias cell score
  rw [Finset.sum_sub_distrib, split_integral h entropy_int]

/-- A set s of bins of width at most d that leaves out a length e has a large bias. -/
theorem bias_lower (h : Ok L R) (s : Finset (Fin (j+1))) {d e : ℝ}
    (hd : ∀ i ∈ s, R i - L i ≤ d) (he : ∑ i ∈ sᶜ, (R i - L i) ≤ e) (hd0 : 0 ≤ d)
    (h2 : 2*e ≤ share 0 1) :
    (share 0 1 - 2*e)^3 ≤ (s.card:ℝ)^2*(24*(1+d^2)*∑ i ∈ s, cell (L i) (R i)) := by
  have h0 : ∀ i, 0 ≤ share (L i) (R i) := fun i => share_nonneg (h.lo i) (h.ord i)
  have h1 : share 0 1 - 2*e ≤ ∑ i ∈ s, share (L i) (R i) := by
    have a1 : ∑ i, share (L i) (R i) = share 0 1 := by
      have := h.tel fun t => 3/2*cub t^2
      simp only [← mul_sub] at this
      exact this
    have a2 : ∑ i ∈ sᶜ, share (L i) (R i) ≤ 2*∑ i ∈ sᶜ, (R i - L i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => share_le (h.lo i) (h.ord i) (h.hi i)
    rw [← Finset.sum_add_sum_compl s] at a1
    linarith
  refine (pow_le_pow_left₀ (by linarith) h1 3).trans ?_
  have a4 : (∑ i ∈ s, share (L i) (R i))^3 ≤ (s.card:ℝ)^2*∑ i ∈ s, share (L i) (R i)^3 := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have := pow_sum_div_card_le_sum_pow (s := s) (f := fun i => share (L i) (R i))
      (fun i _ => h0 i) 2
    have hc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
    rw [div_le_iff₀ (by positivity)] at this
    norm_num at this
    linarith
  refine a4.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => (cell_share_lower (h.lo i) (h.ord i)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (cell_nonneg (h.lo i) (h.ord i))
  have := pow_le_pow_left₀ (sub_nonneg.mpr (h.ord i)) (hd i hi) 2
  linarith

/-- The grid with equal shares. -/
def cut (k : ℕ) (i : ℝ) := (cub 0^2 + i/k*(cub 1^2 - cub 0^2))^(3/2:ℝ) - 1/2

theorem cut_facts {k : ℕ} (hk : 0 < k) {i : ℝ} (hi : 0 ≤ i) :
    0 ≤ cut k i ∧ cub (cut k i)^2 = cub 0^2 + i/k*(cub 1^2 - cub 0^2) := by
  have h1 := pow_le_pow_left₀ (cub_pos le_rfl).le (cub_mono le_rfl zero_le_one) 2
  have h0 := cub_pos (le_refl (0:ℝ))
  set y := cub 0^2 + i/k*(cub 1^2 - cub 0^2) with hy
  have hy1 : cub 0^2 ≤ y := by
    have : 0 ≤ i/k*(cub 1^2 - cub 0^2) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy1
  have e1 : density (cut k i) = y^(3/2:ℝ) := by unfold cut density; rw [← hy]; ring
  have e2 : (cub 0^2)^(3/2:ℝ) = 1/2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    have : ((2:ℕ):ℝ)*(3/2) = ((3:ℕ):ℝ) := by norm_num
    rw [this, Real.rpow_natCast, cub_cube le_rfl]; unfold density; norm_num
  refine ⟨?_, ?_⟩
  · have := Real.rpow_le_rpow (by positivity) hy1 (show (0:ℝ) ≤ 3/2 by norm_num)
    rw [e2] at this
    unfold cut; linarith
  · unfold cub
    rw [e1, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hy0.le]
    norm_num

theorem cut_mono {k : ℕ} (hk : 0 < k) {i i' : ℝ} (hi : 0 ≤ i) (h : i ≤ i') :
    cut k i ≤ cut k i' := by
  have h1 := pow_le_pow_left₀ (cub_pos le_rfl).le (cub_mono le_rfl zero_le_one) 2
  have : 0 ≤ cub 1^2 - cub 0^2 := by linarith
  unfold cut
  gcongr

theorem cut_zero {k : ℕ} : cut k 0 = 0 := by
  have h0 := cub_pos (le_refl (0:ℝ))
  unfold cut
  rw [zero_div, zero_mul, add_zero, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]
  have : ((2:ℕ):ℝ)*(3/2) = ((3:ℕ):ℝ) := by norm_num
  rw [this, Real.rpow_natCast, cub_cube le_rfl]; unfold density; norm_num

theorem cut_one {k : ℕ} (hk : 0 < k) : cut k k = 1 := by
  have h0 := cub_pos (zero_le_one (α := ℝ))
  have hk' : (k:ℝ) ≠ 0 := by positivity
  unfold cut
  rw [div_self hk', one_mul, add_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]
  have : ((2:ℕ):ℝ)*(3/2) = ((3:ℕ):ℝ) := by norm_num
  rw [this, Real.rpow_natCast, cub_cube zero_le_one]; unfold density; norm_num

/-- The best grid of k bins has a bias of at most B/k² up to a relative error 9/k². -/
theorem optimal_upper (h : Optimal L R) (hj : 6 ≤ j+1) :
    bias L R ≤ biasConst/((j+1:ℕ):ℝ)^2*(1+9/((j+1:ℕ):ℝ)^2) := by
  let k := j+1
  have hk : k = j+1 := rfl
  change _ ≤ biasConst/(k:ℝ)^2*(1+9/(k:ℝ)^2)
  have hk0 : 0 < k := by omega
  have hk1 : (6:ℝ) ≤ k := by exact_mod_cast hj
  let U := fun i : Fin (j+1) => cut k i.val
  let V := fun i : Fin (j+1) => cut k (i.val+1)
  have ok : Ok U V := by
    refine ⟨by simp [U, cut_zero], ?_, fun i => by simp [U, V],
      fun i => (cut_facts hk0 (Nat.cast_nonneg _)).1,
      fun i => cut_mono hk0 (Nat.cast_nonneg _) (by linarith), fun i => ?_⟩
    · have : ((Fin.last j).val:ℝ)+1 = (k:ℝ) := by simp [hk]
      simp only [V, this, cut_one hk0]
    · rw [← cut_one hk0]
      refine cut_mono hk0 (by positivity) ?_
      exact_mod_cast i.isLt
  have sh : ∀ i, share (U i) (V i) = share 0 1/k := fun i => by
    unfold share
    rw [(cut_facts hk0 (Nat.cast_nonneg _)).2, (cut_facts hk0 (by positivity)).2]
    ring
  have wd : ∀ i, V i - U i ≤ 3/k := fun i => by
    have h1 := (share_cube (ok.lo i) (ok.ord i)).1
    rw [sh i, div_le_iff₀ (pos (ok.lo i) (ok.ord i))] at h1
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) (h1.trans ?_)
    have h3 : avg (U i) (V i) ≤ 3/2 := by unfold avg; linarith [ok.hi i, ok.ord i]
    have h4 := pow_le_pow_left₀ (by linarith [share_bounds.1]) share_bounds.2 3
    rw [div_pow, div_pow, div_mul_eq_mul_div]
    gcongr
    calc _ ≤ 2^3*(3/2:ℝ) := by gcongr; linarith [pos (ok.lo i) (ok.ord i)]
      _ ≤ _ := by norm_num
  have cl : ∀ i, cell (U i) (V i) ≤ (share 0 1/k)^3/24*(1+9/(k:ℝ)^2) := fun i => by
    have hw := wd i
    have hw0 : 0 ≤ V i - U i := sub_nonneg.mpr (ok.ord i)
    have h1 := (share_cube (ok.lo i) (ok.ord i)).1
    rw [sh i] at h1
    have hs : 3/(k:ℝ) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
    refine (cell_close (ok.lo i) (ok.ord i) (hw.trans hs)).trans ?_
    have e : (V i - U i)^3/(24*avg (U i) (V i)) = (V i - U i)^3/avg (U i) (V i)/24 := by
      rw [div_div, mul_comm]
    have h5 := pow_le_pow_left₀ hw0 hw 2
    rw [div_pow] at h5
    rw [e]
    have : 0 ≤ share 0 1 := by linarith [share_bounds.1]
    gcongr
    linarith
  have h1 : bias L R ≤ bias U V := by unfold bias; linarith [h.max ok]
  refine h1.trans ?_
  rw [bias_cells ok]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => cl i).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (k:ℝ)*_ = _
  unfold biasConst
  field_simp

end OracleCount.RmgGap
