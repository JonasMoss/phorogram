module

public import PseudoRegular.SixMerge
import Mathlib.Tactic

/-! # Counts of boxes in the covering of the rare groups

For packet lengths of order x¹⁰ the mesh x⁴² costs x⁻⁷⁴ boxes per unit length.
A probability of order x⁷⁵ per box therefore suffices for summability.
-/

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

theorem rare_size {δ x : ℝ} {m L : ℕ} (hd : 0 < δ) (hm : 1 ≤ (m:ℝ)*δ) (hx : 0 < x)
    (hx1 : x ≤ 1) (hL : L = ⌈x^42/δ⌉₊) :
    let A := m/L+1
    let B := ⌊1024*x^10/(L*δ)⌋₊ + 1
    (↑A:ℝ)*B*x^75 ≤ 2050*(m*δ)*x ∧ ∀ w : ℕ, (w:ℝ)*δ ≤ 1024*x^10 → w/L < B := by
  let A := m/L+1
  let B := ⌊1024*x^10/(L*δ)⌋₊ + 1
  have hpos : 0 < L := by rw [hL]; exact Nat.ceil_pos.mpr (by positivity)
  have hl : x^42 ≤ L*δ := by rw [hL, ← div_le_iff₀ hd]; exact Nat.le_ceil _
  have hdiv (k : ℕ) : (↑(k/L):ℝ)*(L*δ) ≤ k*δ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self k L) hd.le
  constructor
  · have ha : (A:ℝ)*x^42 ≤ 2*(m*δ) := by
      unfold A
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, two_mul]
      exact add_le_add ((mul_le_mul_of_nonneg_left hl (by positivity)).trans (hdiv m))
        ((pow_le_one₀ hx.le hx1).trans hm)
    have hb : (B:ℝ)*x^32 ≤ 1025 := by
      let b := ⌊1024*x^10/(L*δ)⌋₊
      have h : (b:ℝ)*(L*δ) ≤ 1024*x^10 :=
        (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
      have h' : (b:ℝ)*x^32 ≤ 1024 := by
        apply le_of_mul_le_mul_right _ (show 0 < x^10 by positivity)
        rw [mul_assoc, ← pow_add]
        exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans h
      change (↑(b+1):ℝ)*x^32 ≤ 1025
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [show x^32 ≤ 1 from pow_le_one₀ hx.le hx1]
    change (A:ℝ)*B*x^75 ≤ _
    calc
      _ = ((A:ℝ)*x^42)*((B:ℝ)*x^32)*x := by ring
      _ ≤ (2*(m*δ))*1025*x := by gcongr
      _ = _ := by ring
  · intro w hw
    exact Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ((hdiv w).trans hw)))

theorem rare_scales {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, ∀ h : ℝ, δ ≤ h → h < 1 → ∃ j ∈ Finset.range N,
      ((1/2:ℝ)^j)^10 ≤ h ∧ h ≤ 1024*((1/2:ℝ)^j)^10 := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hd (show (1/2:ℝ)^10 < 1 by norm_num)
  refine ⟨n+1,fun h hh hh1 => ?_⟩
  have he : ∃ j : ℕ, ((1/2:ℝ)^j)^10 ≤ h :=
    ⟨n,by rw [← pow_mul,mul_comm, pow_mul]; exact hn.le.trans hh⟩
  have hmin : Nat.find he ≤ n := Nat.find_min' he
    (by rw [← pow_mul,mul_comm,pow_mul]; exact hn.le.trans hh)
  refine ⟨Nat.find he, Finset.mem_range.mpr (Nat.lt_succ_of_le hmin),Nat.find_spec he,?_⟩
  have hp : 0 < Nat.find he := Nat.pos_of_ne_zero fun hz => by
    have h0 := Nat.find_spec he
    rw [hz,pow_zero,one_pow] at h0
    exact hh1.not_ge h0
  have hprev := lt_of_not_ge (Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega))
  refine hprev.le.trans_eq ?_
  nth_rw 2 [← Nat.sub_add_cancel hp]
  rw [pow_succ _ (Nat.find he - 1),mul_pow]
  ring

end OracleCount.PseudoRegular
