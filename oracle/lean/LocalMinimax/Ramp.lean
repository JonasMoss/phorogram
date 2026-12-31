import LocalMinimax.Numbers
import NoUniform.Bump

/-! # Moving the argument inside blocks

`Blocks` is a finite family of disjoint intervals in [0,1]. `move` is the nondecreasing map of [0,1] onto
itself that is the identity outside the blocks and climbs a block in one short ramp at one of five
places. So f ∘ move is constant on both sides of the ramp, and it equals f at the ends of all blocks. -/

open Set MeasureTheory
noncomputable section
namespace OracleCount.LocalMinimax
open NoUniform

variable {ι : Type*} [Fintype ι] {δ x y u : ℝ} {k : Fin 5}

/-- The place where the ramp k starts, in a block of length one. -/
def start (δ : ℝ) (k : ℕ) : ℝ := k * ((1-δ)/4)

/-- The ramp from 0 to 1 of width δ that starts at `start δ k`. -/
def ramp (δ : ℝ) (k : Fin 5) (u : ℝ) : ℝ := clip ((u - start δ k)/δ)

theorem start_nonneg (h1 : δ < 1) (k : ℕ) : 0 ≤ start δ k :=
  mul_nonneg (Nat.cast_nonneg _) (by linarith)

theorem start_le (h1 : δ < 1) (k : Fin 5) : start δ k + δ ≤ 1 := by
  have : ((k:ℕ):ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ k.2
  unfold start; nlinarith

theorem ramp_mem (k : Fin 5) (u : ℝ) : ramp δ k u ∈ Icc (0:ℝ) 1 := by
  simp only [ramp, clip]; exact ⟨by positivity, by simp⟩

theorem ramp_zero (h0 : 0 < δ) (h : u ≤ start δ k) : ramp δ k u = 0 := by
  have : (u - start δ k)/δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le
  simp [ramp, clip, this]

theorem ramp_one (h0 : 0 < δ) (h : start δ k + δ ≤ u) : ramp δ k u = 1 := by
  have : 1 ≤ (u - start δ k)/δ := by rw [le_div_iff₀ h0]; linarith
  simp [ramp, clip, this]

theorem ramp_mono (h0 : 0 < δ) (k : Fin 5) : Monotone (ramp δ k) := fun x y h =>
  clip_mono (by gcongr)

/-- In the core of the cell c the ramp k has the value `tgt c k`. -/
theorem ramp_core (h0 : 0 < δ) (h1 : δ < 1) (c : Fin 4) (hu : start δ c + δ ≤ u)
    (hu' : u ≤ start δ (c+1)) : ramp δ k u = tgt c k := by
  unfold tgt
  split_ifs with h
  · refine ramp_one h0 (le_trans ?_ hu)
    have : ((k:ℕ):ℝ) ≤ (c:ℕ) := by exact_mod_cast h
    unfold start; nlinarith
  · refine ramp_zero h0 (hu'.trans ?_)
    have : (((c:ℕ)+1 : ℕ):ℝ) ≤ (k:ℕ) := by exact_mod_cast Nat.lt_of_not_le h
    unfold start; nlinarith

/-- Finitely many intervals in [0,1] without common inner points. -/
structure Blocks (ι : Type*) where
  a : ι → ℝ
  l : ι → ℝ
  pos : ∀ i, 0 < l i
  lo : ∀ i, 0 ≤ a i
  hi : ∀ i, a i + l i ≤ 1
  disj : ∀ i j, i ≠ j → a i + l i ≤ a j ∨ a j + l j ≤ a i

/-- The change of the argument in one block of length one. -/
def shift (δ : ℝ) (k : Fin 5) (u : ℝ) : ℝ := ramp δ k u - clip u

theorem shift_out (h0 : 0 < δ) (h1 : δ < 1) (h : u ≤ 0 ∨ 1 ≤ u) : shift δ k u = 0 := by
  rcases h with h | h
  · rw [shift, ramp_zero h0 (h.trans (start_nonneg h1 _))]; simp [clip, h]
  · rw [shift, ramp_one h0 ((start_le h1 k).trans h)]; simp [clip, h]

/-- The identity outside the blocks, and in block i the ramp θ i. -/
def move (B : Blocks ι) (δ : ℝ) (θ : ι → Fin 5) (x : ℝ) : ℝ :=
  x + ∑ i, B.l i * shift δ (θ i) ((x - B.a i)/B.l i)

variable {B : Blocks ι} {θ : ι → Fin 5} {i : ι}

theorem Blocks.unit_out (B : Blocks ι) (h : x ∉ Ioo (B.a i) (B.a i + B.l i)) :
    (x - B.a i)/B.l i ≤ 0 ∨ 1 ≤ (x - B.a i)/B.l i := by
  have := B.pos i
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · exact .inl (div_nonpos_of_nonpos_of_nonneg (by linarith) this.le)
  · right; rw [le_div_iff₀ this]; linarith

theorem move_out (h0 : 0 < δ) (h1 : δ < 1) (h : ∀ i, x ∉ Ioo (B.a i) (B.a i + B.l i)) :
    move B δ θ x = x := by
  rw [move, Finset.sum_eq_zero, add_zero]
  exact fun i _ => by rw [shift_out h0 h1 (B.unit_out (h i)), mul_zero]

theorem Blocks.other (B : Blocks ι) {j : ι} (hx : x ∈ Icc (B.a i) (B.a i + B.l i)) (h : j ≠ i) :
    x ∉ Ioo (B.a j) (B.a j + B.l j) := fun h2 => by
  rcases B.disj j i h with h3 | h3 <;> linarith [hx.1, hx.2, h2.1, h2.2]

theorem move_in (h0 : 0 < δ) (h1 : δ < 1) (hx : x ∈ Icc (B.a i) (B.a i + B.l i)) :
    move B δ θ x = B.a i + B.l i * ramp δ (θ i) ((x - B.a i)/B.l i) := by
  have hl := B.pos i
  rw [move, Finset.sum_eq_single i (fun j _ hj => by
    rw [shift_out h0 h1 (B.unit_out (B.other hx hj)), mul_zero]) (by simp)]
  rw [shift, clip_of_mem (div_nonneg (by linarith [hx.1]) hl.le)
    (by rw [div_le_one hl]; linarith [hx.2])]
  field_simp; ring

theorem move_block (h0 : 0 < δ) (h1 : δ < 1) (hx : x ∈ Icc (B.a i) (B.a i + B.l i)) :
    move B δ θ x ∈ Icc (B.a i) (B.a i + B.l i) := by
  rw [move_in h0 h1 hx]
  have := ramp_mem (δ := δ) (θ i) ((x - B.a i)/B.l i)
  have hl := B.pos i
  constructor <;> nlinarith [this.1, this.2]

theorem move_mem (h0 : 0 < δ) (h1 : δ < 1) (hx : x ∈ Icc (0:ℝ) 1) :
    move B δ θ x ∈ Icc (0:ℝ) 1 := by
  by_cases h : ∃ i, x ∈ Ioo (B.a i) (B.a i + B.l i)
  · obtain ⟨i, hi⟩ := h
    have := move_block (θ := θ) h0 h1 (Ioo_subset_Icc_self hi)
    exact ⟨(B.lo i).trans this.1, this.2.trans (B.hi i)⟩
  · rw [move_out h0 h1 (not_exists.mp h)]; exact hx

theorem move_near (h0 : 0 < δ) (h1 : δ < 1) {h : ℝ} (hh : 0 ≤ h) (hB : ∀ i, B.l i ≤ h) (x : ℝ) :
    |move B δ θ x - x| ≤ h := by
  by_cases hx : ∃ i, x ∈ Ioo (B.a i) (B.a i + B.l i)
  · obtain ⟨i, hi⟩ := hx
    have := move_block (θ := θ) h0 h1 (Ioo_subset_Icc_self hi)
    have := hB i
    rw [abs_le]
    constructor <;> linarith [hi.1, hi.2, this, (move_block (θ := θ) h0 h1 (Ioo_subset_Icc_self hi)).1,
      (move_block (θ := θ) h0 h1 (Ioo_subset_Icc_self hi)).2]
  · rw [move_out h0 h1 (not_exists.mp hx)]; simpa using hh

theorem move_lip (B : Blocks ι) (h0 : 0 < δ) (θ : ι → Fin 5) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |move B δ θ x - move B δ θ y| ≤ L * |x - y| := by
  have hr (k : Fin 5) (u v : ℝ) : |shift δ k u - shift δ k v| ≤ (1/δ + 1) * |u - v| := by
    have e : shift δ k u - shift δ k v = (ramp δ k u - ramp δ k v) - (clip u - clip v) := by
      unfold shift; ring
    have h1 : |ramp δ k u - ramp δ k v| ≤ 1/δ * |u - v| := by
      refine (clip_lip _ _).trans_eq ?_
      rw [← sub_div, abs_div, abs_of_pos h0, sub_sub_sub_cancel_right]; ring
    rw [e, add_mul, one_mul]
    exact (abs_sub _ _).trans (add_le_add h1 (clip_lip _ _))
  refine ⟨1 + ∑ i : ι, (1/δ+1), by positivity, fun x y => ?_⟩
  have e : move B δ θ x - move B δ θ y = (x - y) + ∑ i, B.l i *
      (shift δ (θ i) ((x - B.a i)/B.l i) - shift δ (θ i) ((y - B.a i)/B.l i)) := by
    simp only [move, mul_sub, Finset.sum_sub_distrib]; ring
  rw [e, add_mul, one_mul, Finset.sum_mul]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)))
  have hl := B.pos i
  rw [abs_mul, abs_of_pos hl]
  refine (mul_le_mul_of_nonneg_left (hr _ _ _) hl.le).trans_eq ?_
  rw [← sub_div, abs_div, abs_of_pos hl, sub_sub_sub_cancel_right]
  field_simp

/-- Two points x ≤ y lie in one block, or two fixed points of the map separate them. -/
theorem move_split (h0 : 0 < δ) (h1 : δ < 1) (hxy : x ≤ y) :
    (∃ i, x ∈ Icc (B.a i) (B.a i + B.l i) ∧ y ∈ Icc (B.a i) (B.a i + B.l i)) ∨
    ∃ z w, x ≤ z ∧ z ≤ w ∧ w ≤ y ∧
      (move B δ θ x = z ∨ ∃ i, x ∈ Ioo (B.a i) (B.a i + B.l i) ∧ z = B.a i + B.l i) ∧
      (move B δ θ y = w ∨ ∃ i, y ∈ Ioo (B.a i) (B.a i + B.l i) ∧ w = B.a i) := by
  by_cases hs : ∃ i, x ∈ Icc (B.a i) (B.a i + B.l i) ∧ y ∈ Icc (B.a i) (B.a i + B.l i)
  · exact .inl hs
  right
  push Not at hs
  by_cases hx : ∃ i, x ∈ Ioo (B.a i) (B.a i + B.l i)
  · obtain ⟨i, hi⟩ := hx
    have h2 : B.a i + B.l i < y := by
      by_contra h
      exact hs i (Ioo_subset_Icc_self hi) ⟨hi.1.le.trans hxy, not_lt.mp h⟩
    by_cases hy : ∃ j, y ∈ Ioo (B.a j) (B.a j + B.l j)
    · obtain ⟨j, hj⟩ := hy
      have hij : i ≠ j := by rintro rfl; linarith [hj.2]
      have h3 : B.a i + B.l i ≤ B.a j := by
        rcases B.disj i j hij with h | h
        · exact h
        · linarith [hj.2, hi.1]
      exact ⟨_, _, hi.2.le, h3, hj.1.le, .inr ⟨i, hi, rfl⟩, .inr ⟨j, hj, rfl⟩⟩
    · exact ⟨_, y, hi.2.le, h2.le, le_rfl, .inr ⟨i, hi, rfl⟩, .inl (move_out h0 h1 (not_exists.mp hy))⟩
  · have hx' := move_out (θ := θ) h0 h1 (not_exists.mp hx)
    by_cases hy : ∃ j, y ∈ Ioo (B.a j) (B.a j + B.l j)
    · obtain ⟨j, hj⟩ := hy
      have h3 : x ≤ B.a j := by
        by_contra h
        exact hs j ⟨(not_le.mp h).le, hxy.trans hj.2.le⟩ (Ioo_subset_Icc_self hj)
      exact ⟨x, _, le_rfl, h3, hj.1.le, .inl hx', .inr ⟨j, hj, rfl⟩⟩
    · exact ⟨x, y, le_rfl, hxy, le_rfl, .inl hx', .inl (move_out h0 h1 (not_exists.mp hy))⟩

/-- **Moving the argument keeps monotonicity.** Let f be strictly monotone in each block. If f is
nondecreasing on an interval S, then so is f ∘ move. -/
theorem move_monoOn {f : ℝ → ℝ} {S : Set ℝ} (h0 : 0 < δ) (h1 : δ < 1) (hS : S.OrdConnected)
    (hf : ∀ i, StrictMonoOn f (Icc (B.a i) (B.a i + B.l i)) ∨
      StrictAntiOn f (Icc (B.a i) (B.a i + B.l i))) (hm : MonotoneOn f S) :
    MonotoneOn (fun x => f (move B δ θ x)) S := by
  intro x hx y hy hxy
  -- if S contains a piece of a block, then f increases on the block
  have key (i : ι) (p q : ℝ) (hp : p ∈ S) (hq : q ∈ S) (hpq : p < q)
      (hp' : p ∈ Icc (B.a i) (B.a i + B.l i)) (hq' : q ∈ Icc (B.a i) (B.a i + B.l i)) :
      StrictMonoOn f (Icc (B.a i) (B.a i + B.l i)) := by
    rcases hf i with h | h
    · exact h
    · exact absurd (hm hp hq hpq.le) (not_le.mpr (h hp' hq' hpq))
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases move_split (B := B) (θ := θ) h0 h1 hxy with ⟨i, h2, h3⟩ | ⟨z, w, h2, h3, h4, h5, h6⟩
  · refine (key i x y hx hy hlt h2 h3).monotoneOn (move_block h0 h1 h2) (move_block h0 h1 h3) ?_
    rw [move_in h0 h1 h2, move_in h0 h1 h3]
    have hl := B.pos i
    have := ramp_mono h0 (θ i) (show (x - B.a i)/B.l i ≤ (y - B.a i)/B.l i by gcongr)
    gcongr
  · have hz : z ∈ S := hS.out hx hy ⟨h2, h3.trans h4⟩
    have hw : w ∈ S := hS.out hx hy ⟨h2.trans h3, h4⟩
    refine le_trans ?_ ((hm hz hw h3).trans ?_)
    · rcases h5 with h5 | ⟨i, h5, rfl⟩
      · exact (congrArg f h5).le
      · have e := B.pos i
        have h7 : B.a i + B.l i ∈ Icc (B.a i) (B.a i + B.l i) := ⟨by linarith, le_rfl⟩
        have h8 := move_block (θ := θ) h0 h1 (Ioo_subset_Icc_self h5)
        exact (key i x _ hx hz h5.2 (Ioo_subset_Icc_self h5) h7).monotoneOn h8 h7 h8.2
    · rcases h6 with h6 | ⟨i, h6, rfl⟩
      · exact (congrArg f h6).ge
      · have e := B.pos i
        have h7 : B.a i ∈ Icc (B.a i) (B.a i + B.l i) := ⟨le_rfl, by linarith⟩
        have h8 := move_block (θ := θ) h0 h1 (Ioo_subset_Icc_self h6)
        exact (key i _ y hw hy h6.1 h7 (Ioo_subset_Icc_self h6)).monotoneOn h7 h8 h8.1

theorem move_antiOn {f : ℝ → ℝ} {S : Set ℝ} (h0 : 0 < δ) (h1 : δ < 1) (hS : S.OrdConnected)
    (hf : ∀ i, StrictMonoOn f (Icc (B.a i) (B.a i + B.l i)) ∨
      StrictAntiOn f (Icc (B.a i) (B.a i + B.l i))) (hm : AntitoneOn f S) :
    AntitoneOn (fun x => f (move B δ θ x)) S := by
  have h := move_monoOn (f := fun x => - f x) (θ := θ) h0 h1 hS
    (fun i => (hf i).symm.imp (fun h => h.neg) (fun h => h.neg)) hm.neg
  intro x hx y hy hxy
  exact neg_le_neg_iff.mp (h hx hy hxy)

end OracleCount.LocalMinimax
