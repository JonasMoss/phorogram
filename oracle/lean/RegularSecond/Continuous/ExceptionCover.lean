module

public import RegularSecond.Continuous.Wave
public import RegularSecond.Formula.Level

/-! # Cover the exceptional real frequencies by unit intervals

One representative in every second occupied interval gives a
one-separated list. Splitting the indices by parity therefore costs
only a factor two, which leaves the noise level below 0.94. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open LineSpline Formula

variable {U : Set ℝ} {g v : ℝ → ℝ} {C c : ℝ}

private theorem separated {m k : ℕ} {x y : ℝ}
    (hm : m ≤ x) (hm' : x < m+1) (hk : k ≤ y) (hk' : y < k+1)
    (hne : m ≠ k) (hp : m % 2 = k % 2) : 1 ≤ |x-y| := by
  rcases (by omega : m+2 ≤ k ∨ k+2 ≤ m) with h | h
  · have : (m:ℝ)+2 ≤ k := by exact_mod_cast h
    linarith [neg_le_abs (x-y)]
  · have : (k:ℝ)+2 ≤ m := by exact_mod_cast h
    linarith [le_abs_self (x-y)]

/-- A cover for any family of exceptional real grids in the given range,
with no restriction on phases. -/
theorem wave_cover (D : LineSpline.Dens U g v C) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Set (ℝ × ℝ),
      (∀ G ∈ A, 1 ≤ 1/G.1 ∧ 1/G.1 ≤ 2 * lineCount v n ∧
        thr C c * (n:ℝ)^(-(1/6+1/100):ℝ) < |Continuous.wave v (gap4 c n) (1/G.1) (G.2/G.1)|) →
      ∃ S : Finset ℕ, (S.card : ℝ) ≤ 2 * lineCount v n ^ (13/20:ℝ) ∧
        ∀ G ∈ A, ∃ m ∈ S, (m:ℝ) ≤ 1/G.1 ∧ 1/G.1 < m+1 := by
  classical
  filter_upwards [wave_card (ι := ℕ) D hc] with n h A hA
  let b := lineCount v n
  let S : Finset ℕ := (Finset.range (⌊2*b⌋₊+1)).filter fun (m : ℕ) =>
    ∃ G ∈ A, (m:ℝ) ≤ 1/G.1 ∧ 1/G.1 < m+1
  have hh : ∀ m ∈ S, ∃ G ∈ A, (m:ℝ) ≤ 1/G.1 ∧ 1/G.1 < m+1 :=
    fun _ hm => (Finset.mem_filter.mp hm).2
  choose! G hG hlo hhi using hh
  have one (T : Finset ℕ) (hT : T ⊆ S) (hp : ∀ i ∈ T, ∀ j ∈ T, i % 2 = j % 2) :
      (T.card:ℝ) ≤ b^(13/20:ℝ) :=
    h T (fun m => 1/(G m).1) (fun m => (G m).2/(G m).1)
      (fun m hm => (hA _ (hG m (hT hm))).1)
      (fun i hi j hj hij => separated (hlo i (hT hi)) (hhi i (hT hi))
        (hlo j (hT hj)) (hhi j (hT hj)) hij (hp _ hi _ hj))
      (fun m hm => (hA _ (hG m (hT hm))).2.2)
  refine ⟨S,?_,fun H hH => ?_⟩
  · let p (m : ℕ) := m % 2 = 0
    have h1 := one (S.filter p) (Finset.filter_subset _ _) (by
      intro i hi j hj
      exact ((Finset.mem_filter.mp hi).2 : i % 2 = 0).trans (Finset.mem_filter.mp hj).2.symm)
    have h2 := one (S.filter fun m => ¬ p m) (Finset.filter_subset _ _) (by
      intro i hi j hj
      have hi' : i % 2 ≠ 0 := (Finset.mem_filter.mp hi).2
      have hj' : j % 2 ≠ 0 := (Finset.mem_filter.mp hj).2
      omega)
    rw [← Finset.card_filter_add_card_filter_not p, Nat.cast_add]
    change _ ≤ 2 * b ^ (13/20:ℝ)
    linarith
  · have h1 := hA H hH
    have h2 := Nat.floor_le (show 0 ≤ 1/H.1 by linarith [h1.1])
    have h3 := Nat.lt_floor_add_one (1/H.1)
    refine ⟨⌊1/H.1⌋₊,Finset.mem_filter.mpr ⟨?_,H,hH,h2,h3⟩,h2,h3⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono h1.2.1))

theorem cover_level {b : ℝ} (hb : 1 < b) (hbig : 2 ≤ b^(1/100:ℝ))
    {S : Finset ℕ} (hs : (S.card:ℝ) ≤ 2*b^(13/20:ℝ)) :
    (S.card:ℝ) ≤ 6*b ∧ lev b S.card ≤ 94/100 := by
  have hb0 : 0 < b := by linarith
  have hl := log_pos hb
  have hcard : (S.card:ℝ) ≤ b^(66/100:ℝ) := by
    rw [show (66/100:ℝ) = 1/100+13/20 by ring,rpow_add hb0]
    exact hs.trans (mul_le_mul_of_nonneg_right hbig (by positivity))
  have h1 : b^(66/100:ℝ) ≤ b := by
    simpa using rpow_le_rpow_of_exponent_le hb.le (by norm_num : (66/100:ℝ) ≤ 1)
  refine ⟨by linarith,lev_le hl (by norm_num) ?_⟩
  rcases Nat.eq_zero_or_pos S.card with hz | hz
  · rw [hz,Nat.cast_zero,log_zero];linarith
  · have h2 := log_le_log (by exact_mod_cast hz : (0:ℝ) < S.card) hcard
    rw [log_rpow hb0] at h2
    linarith

end OracleCount.RegularSecond.Continuous
