module
public import Mathlib.Tactic

/-! # Recovering a height bound from a nested family of grids

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Refine by a factor of 256 at each step. Every grid point can be reached
from a point of the previous level in at most 255 steps. The geometric
bound on each step then sums uniformly over the levels.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem ramp_chain_steps {g : ℕ → ℝ} {e : ℝ} {N : ℕ}
    (hg : ∀ m < N, |g (m+1) - g m| ≤ e) {p m : ℕ} (hp : p ≤ m) (hm : m ≤ N) :
    |g m - g p| ≤ ((m:ℝ)-p)*e := by
  induction m, hp using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    refine (abs_sub_le (g (m+1)) (g m) (g p)).trans ?_
    push_cast
    linarith only [hg m hm, ih (by omega)]

variable {f : ℝ → ℝ} {a b H B z : ℝ}

private theorem ramp_chain_grid (hH : 0 < H)
    (hgrid : ∀ n m : ℕ, m < 256^n →
      |f (a+((m:ℝ)+1)*((b-a)/256^n)) - f (a+(m:ℝ)*((b-a)/256^n))| ≤ H/2^n)
    (n m : ℕ) (hm : m ≤ 256^n) :
    |f (a+(m:ℝ)*((b-a)/256^n)) - f a| ≤ 257*H - 256*(H/2^n) := by
  let g (j i : ℕ) := f (a+(i:ℝ)*((b-a)/256^j))
  have hs (j i : ℕ) (hi : i < 256^j) : |g j (i+1) - g j i| ≤ H/2^j := by
    simpa only [g, Nat.cast_add, Nat.cast_one] using hgrid j i hi
  induction n generalizing m with
  | zero =>
    have h : m ≤ 1 := by simpa using hm
    have ht := ramp_chain_steps (hs 0) (Nat.zero_le m) hm
    have h' : (m:ℝ) ≤ 1 := by exact_mod_cast h
    simp only [g, Nat.cast_zero, zero_mul, add_zero, sub_zero, pow_zero, div_one] at ht ⊢
    nlinarith only [ht,mul_le_mul_of_nonneg_right h' hH.le]
  | succ n ih =>
    rw [pow_succ] at hm
    let p := m/256
    have hpm : p*256 ≤ m := Nat.div_mul_le_self _ _
    have hp : p ≤ 256^n := Nat.le_of_mul_le_mul_right (hpm.trans hm) (by decide)
    have hr : (m:ℝ) - ↑(p*256 : ℕ) ≤ 256 := by
      have h : m ≤ 256+p*256 := by
        rw [mul_comm p]
        exact (Nat.mod_add_div m 256).symm.le.trans
          (Nat.add_le_add_right (Nat.mod_lt _ (by decide : 0 < 256)).le _)
      rw [sub_le_iff_le_add]
      exact_mod_cast h
    have he : g (n+1) (p*256) = g n p := by
      unfold g
      push_cast
      rw [pow_succ]
      congr 1
      ring
    have ht := ramp_chain_steps (hs (n+1)) hpm (by rwa [pow_succ])
    rw [he] at ht
    refine (abs_sub_le (g (n+1) m) (g n p) (f a)).trans ?_
    have hs' := ht.trans (mul_le_mul_of_nonneg_right hr (by positivity))
    have hi : |g n p - f a| ≤ 257*H - 256*(H/2^n) := ih p hp
    rw [show H/2^(n+1) = H/2^n/2 by rw [pow_succ]; ring] at hs' ⊢
    linarith only [hs',hi]

theorem ramp_chain (hab : a < b) (hH : 0 < H) (hB : 0 < B)
    (hf : ∀ p ∈ Icc a b, ∀ q ∈ Icc a b, p ≤ q → |f q - f p| ≤ B*(q-p))
    (hgrid : ∀ n m : ℕ, m < 256^n →
      |f (a+((m:ℝ)+1)*((b-a)/256^n)) - f (a+(m:ℝ)*((b-a)/256^n))| ≤ H/2^n)
    (hz : z ∈ Icc a b) :
    |f z - f a| ≤ 512*H := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (B*(b-a)/H) (show (1:ℝ) < 256 by norm_num)
  let d := (b-a)/256^n
  have hd : 0 < d := div_pos (sub_pos.mpr hab) (by positivity)
  have hBd : B*d ≤ H := by
    unfold d
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    simpa only [mul_comm H] using (div_lt_iff₀ hH).mp hn |>.le
  let m := ⌊(z-a)/d⌋₊
  have hl : (m:ℝ)*d ≤ z-a :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hz.1) hd.le))
  have hu : z-a < ((m:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hm : m ≤ 256^n := by
    have h : (m:ℝ) ≤ 256^n := by
      apply le_of_mul_le_mul_right _ hd
      rw [show (256:ℝ)^n*d = b-a by unfold d; field_simp]
      exact hl.trans (sub_le_sub_right hz.2 _)
    exact_mod_cast h
  let p := a+(m:ℝ)*d
  have hpz : p ≤ z := by unfold p; linarith only [hl]
  have hp : p ∈ Icc a b := ⟨le_add_of_nonneg_right (by positivity),hpz.trans hz.2⟩
  have hclose := (hf p hp z hz hpz).trans ((mul_le_mul_of_nonneg_left
    (show z-p ≤ d by unfold p; linarith only [hu]) hB.le).trans hBd)
  have hleft : |f p - f a| ≤ 257*H - 256*(H/2^n) := ramp_chain_grid hH hgrid n m hm
  refine (abs_sub_le (f z) (f p) (f a)).trans ?_
  linarith only [hclose,hleft,hH,show 0 < H/2^n by positivity]

end OracleCount.GridCone
