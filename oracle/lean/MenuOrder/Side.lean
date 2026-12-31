import MenuOrder.Mix

/-! # The first calm level on each side of a flagged point

The blocks on one side of k have R₀·9^i cells. Level i is calm if the mean height of the block is at
most 81·top·(1+2^{-i}). If a flagged point has a price, then both sides have a calm block that fits
into the bin of the chain (`price_level`). -/

open Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {n N : ℕ} {i j k l q r M R₀ a b s : ℕ} {X Z : Fin n → ℝ} {S : Finset ℕ}

def rad (R₀ i : ℕ) : ℕ := R₀ * 9^i

theorem rad_odd (h : R₀ % 2 = 1) (i : ℕ) : rad R₀ i % 2 = 1 :=
  Nat.odd_iff.1 ((Nat.odd_iff.2 h).mul (Odd.pow ⟨4, rfl⟩))

theorem rad_mono (R₀ : ℕ) : Monotone (rad R₀) := fun _ _ h =>
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h)

theorem rad_succ (R₀ i : ℕ) : rad R₀ (i+1) = 9 * rad R₀ i := by unfold rad; ring

theorem rad_pos (h : R₀ % 2 = 1) (i : ℕ) : 0 < rad R₀ i := by have := rad_odd h i; omega

/-- Largest mean height at level i. -/
def lim (f' : ℝ → ℝ) (i : ℕ) : ℝ := 81 * top f' * (1 + (1/2)^i)

/-- A block a, …, b-1 is calm at level i. -/
def Calm (f' : ℝ → ℝ) (X : Fin n → ℝ) (N a b i : ℕ) : Prop := N/n * cnt X N a b ≤ lim f' i * ((b:ℝ) - a)

/-- First calm level on the left and on the right. -/
def LL (f' : ℝ → ℝ) (R₀ : ℕ) (X : Fin n → ℝ) (N k i : ℕ) : Prop := rad R₀ i ≤ k ∧
  Calm f' X N (k - rad R₀ i) k i ∧ ∀ i' < i, ¬ Calm f' X N (k - rad R₀ i') k i'
def RR (f' : ℝ → ℝ) (R₀ : ℕ) (X : Fin n → ℝ) (N k i : ℕ) : Prop := k + rad R₀ i ≤ N ∧
  Calm f' X N k (k + rad R₀ i) i ∧ ∀ i' < i, ¬ Calm f' X N k (k + rad R₀ i') i'

theorem lim_ge (f' : ℝ → ℝ) (i : ℕ) : 81 * top f' ≤ lim f' i := by
  have := top_ge f'
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

theorem lim_le (f' : ℝ → ℝ) (i : ℕ) : lim f' i ≤ 162 * top f' := by
  have := top_ge f'
  have h : ((1:ℝ)/2)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold lim; nlinarith

/-- The largest level that fits into a length s. -/
theorem fit_level (h0 : 0 < R₀) (hs : R₀ ≤ s) : ∃ i, rad R₀ i ≤ s ∧ s < 9 * rad R₀ i := by
  have h : ∃ i, s < rad R₀ (i+1) := ⟨s, by
    have := Nat.lt_pow_self (n := s+1) (show 1 < 9 by norm_num)
    unfold rad; nlinarith⟩
  refine ⟨Nat.find h, ?_, by rw [← rad_succ]; exact Nat.find_spec h⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with e | e
  · rw [e]; simpa [rad] using hs
  · have := Nat.find_min h (Nat.sub_one_lt e.ne')
    rwa [Nat.sub_add_cancel e, not_lt] at this

/-- The first calm level, for a predicate that holds at some level. -/
theorem first_level {P : ℕ → Prop} (h : ∃ i, P i) : ∃ i, P i ∧ (∀ j < i, ¬ P j) ∧ ∀ j, P j → i ≤ j :=
  ⟨Nat.find h, Nat.find_spec h, fun _ h0 => Nat.find_min h h0,
    fun _ hj => Nat.find_min' h hj⟩

theorem LL.uniq (h : LL f' R₀ X N k i) (h' : LL f' R₀ X N k j) : i = j := by
  rcases lt_trichotomy i j with e | e | e
  · exact absurd h.2.1 (h'.2.2 i e)
  · exact e
  · exact absurd h'.2.1 (h.2.2 j e)

theorem RR.uniq (h : RR f' R₀ X N k i) (h' : RR f' R₀ X N k j) : i = j := by
  rcases lt_trichotomy i j with e | e | e
  · exact absurd h.2.1 (h'.2.2 i e)
  · exact e
  · exact absurd h'.2.1 (h.2.2 j e)

theorem LL.lt (hR : 0 < R₀) (h : LL f' R₀ X N k i) (hk : k ≤ N) : i < N := by
  have h1 := h.1
  have := Nat.lt_pow_self (n := i) (show 1 < 9 by norm_num)
  unfold rad at h1; nlinarith

theorem RR.lt (hR : 0 < R₀) (h : RR f' R₀ X N k i) : i < N := by
  have h1 := h.1
  have := Nat.lt_pow_self (n := i) (show 1 < 9 by norm_num)
  unfold rad at h1; nlinarith

variable (hD : Dens f f') (hn : 0 < n) (hN : 0 < N) (h1 : ∀ x, 1 < x → f' x = 0)
include hD hn hN h1

/-- **Levels at a point with a price.** -/
theorem price_level (hX : Unit X) (hR : 0 < R₀) (hRP : R₀ * (9 * top f') ≤ N/n) (hkN : k < N)
    (h : opt (rul f f' (insert k S) X N) N < opt (rul f f' (S.erase k) X N) N) :
    Flag X N k ∧ On (rul f f' (insert k S) X N) N k ∧ ∃ i j, LL f' R₀ X N k i ∧ RR f' R₀ X N k j ∧
      prev (rul f f' (insert k S) X N) k ≤ k - rad R₀ i ∧
      ∀ q, On (rul f f' (insert k S) X N) N q → q ≤ k ∨ k + rad R₀ j ≤ q := by
  have hF : Flag X N k := by
    by_contra hF; rw [price_same hF] at h; exact lt_irrefl _ h
  have hO : On (rul f f' (insert k S) X N) N k := by
    by_contra hO; exact absurd h (not_lt.2 (price_off hO))
  set c := rul f f' (insert k S) X N with hc
  have hk0 : 0 < k := by have := hF.1; omega
  obtain ⟨j', o1, o2, o3, o4⟩ := hO.next hkN
  have hj' : k < j' := by have := prev_lt c o2; omega
  have hi' := prev_lt c hk0
  have ht := top_ge f'
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hP : (0:ℝ) < N/n := by positivity
  -- a bin that holds an observation is long
  have long {a b l : ℕ} (hab : a < b) (hal : a ≤ l) (hlb : l + 1 ≤ b) (ho : occ X N l)
      (hcn : N/n * cnt X N a b ≤ 9 * top f' * ((b:ℝ) - a)) : R₀ ≤ b - a := by
    have h2 := (occ_cnt ho).trans (cnt_mono hal hlb X N)
    have h3 : (N:ℝ)/n * 1 ≤ N/n * cnt X N a b := mul_le_mul_of_nonneg_left h2 hP.le
    have h4 : (R₀:ℝ) * (9 * top f') ≤ ((b:ℝ) - a) * (9 * top f') := by linarith
    have h5 := le_of_mul_le_mul_right h4 (by positivity)
    rw [← Nat.cast_sub hab.le] at h5
    exact_mod_cast h5
  -- a block that fits is calm
  have calm {a b a' b' s : ℕ} (hab : a < b) (ha : a ≤ a') (hb : b' ≤ b) (hab' : (b':ℝ) - a' = rad R₀ s)
      (hs : b - a < 9 * rad R₀ s) (hcn : N/n * cnt X N a b ≤ 9 * top f' * ((b:ℝ) - a)) :
      Calm f' X N a' b' s := by
    unfold Calm
    rw [hab']
    have h2 : (b:ℝ) - a ≤ 9 * rad R₀ s := by rw [← Nat.cast_sub hab.le]; exact_mod_cast hs.le
    calc N/n * cnt X N a' b' ≤ N/n * cnt X N a b := mul_le_mul_of_nonneg_left (cnt_mono ha hb X N) hP.le
      _ ≤ 9 * top f' * (9 * rad R₀ s) := hcn.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = 81 * top f' * rad R₀ s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (lim_ge f' s) (Nat.cast_nonneg _)
  have c1 := rul_count hD hn hN h1 hX hO hk0
  have c2 := rul_count hD hn hN h1 hX o1 o2
  rw [← hc] at c1 c2
  rw [o3] at c2
  obtain ⟨s, s1, s2⟩ := fit_level hR (long hi' (l := k-1) (by omega) (by omega) hF.2.1 c1)
  obtain ⟨t, t1, t2⟩ := fit_level hR (long hj' (l := k) le_rfl (by omega) hF.2.2 c2)
  obtain ⟨i, i1, i2, i3⟩ := first_level (P := fun i => Calm f' X N (k - rad R₀ i) k i)
    ⟨s, calm hi' (by omega) le_rfl (by rw [Nat.cast_sub (by omega)]; ring) s2 c1⟩
  obtain ⟨j, j1, j2, j3⟩ := first_level (P := fun i => Calm f' X N k (k + rad R₀ i) i)
    ⟨t, calm hj' le_rfl (by omega) (by push_cast; ring) t2 c2⟩
  have hi := rad_mono R₀ (i3 s (calm hi' (by omega) le_rfl (by rw [Nat.cast_sub (by omega)]; ring) s2 c1))
  have hj := rad_mono R₀ (j3 t (calm hj' le_rfl (by omega) (by push_cast; ring) t2 c2))
  have := o1.le
  refine ⟨hF, hO, i, j, ⟨by omega, i1, i2⟩, ⟨by omega, j1, j2⟩, by omega, fun q hq => ?_⟩
  exact (o4 q hq).imp_right fun h => by omega

end OracleCount.MenuOrder
