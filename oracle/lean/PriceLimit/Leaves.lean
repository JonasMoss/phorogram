module

public import PriceLimit.Wild
public import PriceLimit.Sandwich
import Mathlib.Tactic

/-! # The leaves of a curve

The tree has the intervals of 4^i b cells for i ≤ I. An interval is calm if its length times the
energy of u on it is at most δ²bd. The leaf of a block is the largest calm interval that contains
it. On a leaf the curve is close to a constant level (`lev_close`). Few blocks are in no leaf
(`bad_count`), and there are few leaves of each length (`leaf_count`). -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh Classical

variable {d δ Λ : ℝ} {b I M i j k c n w : ℕ} {W u : ℕ → ℝ}

/-- The c-th interval of 4^i b cells is calm. -/
def Calm (d δ : ℝ) (b : ℕ) (u : ℕ → ℝ) (i c : ℕ) : Prop :=
  4^i*(b*d) * ene d u (c*(4^i*b)) ((c+1)*(4^i*b)) ≤ δ^2*(b*d)

/-- The scale of the leaf of block k. -/
def lvl (d δ : ℝ) (b I : ℕ) (u : ℕ → ℝ) (k : ℕ) : ℕ :=
  Nat.findGreatest (fun i => Calm d δ b u i (k/4^i)) I

/-- The integer level of u on the c-th interval of 4^i b cells, relative to the path. -/
def lbl (d δ : ℝ) (b : ℕ) (W u : ℕ → ℝ) (i c : ℕ) : ℤ :=
  round ((u (c*(4^i*b)) - W (c*(4^i*b))) / (δ*√(b*d)))

/-- The constant level on the c-th interval of 4^i b cells. -/
def nlev (d δ : ℝ) (b : ℕ) (W u : ℕ → ℝ) (i c : ℕ) : ℝ :=
  W (c*(4^i*b)) + lbl d δ b W u i c * (δ*√(b*d))

/-- The constant level on block k. -/
def lev (d δ : ℝ) (b I : ℕ) (W u : ℕ → ℝ) (k : ℕ) : ℝ :=
  nlev d δ b W u (lvl d δ b I u k) (k/4^(lvl d δ b I u k))

/-- The blocks in leaves. -/
def leafB (d δ : ℝ) (b I M : ℕ) (u : ℕ → ℝ) : Finset ℕ :=
  (Finset.range (M*4^I)).filter fun k => ∃ i ≤ I, Calm d δ b u i (k/4^i)

theorem lvl_le (d δ : ℝ) (b I : ℕ) (u : ℕ → ℝ) (k : ℕ) : lvl d δ b I u k ≤ I :=
  Nat.findGreatest_le I

theorem lvl_calm (hk : k ∈ leafB d δ b I M u) :
    Calm d δ b u (lvl d δ b I u k) (k/4^(lvl d δ b I u k)) := by
  obtain ⟨-, i, hi, h⟩ := Finset.mem_filter.1 hk
  exact Nat.findGreatest_spec (P := fun i => Calm d δ b u i (k/4^i)) hi h

theorem not_calm (h1 : lvl d δ b I u k < i) (h2 : i ≤ I) : ¬ Calm d δ b u i (k/4^i) :=
  Nat.findGreatest_is_greatest (P := fun i => Calm d δ b u i (k/4^i)) h1 h2

theorem div_pow_eq (h : i ≤ j) (k : ℕ) : k/4^j = k/4^i/4^(j-i) := by
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' h]

/-- All blocks of a leaf have the same leaf. -/
theorem lvl_same {k₀ : ℕ} (hk₀ : k₀ ∈ leafB d δ b I M u) (hk : k < M*4^I)
    (h : k/4^(lvl d δ b I u k₀) = k₀/4^(lvl d δ b I u k₀)) :
    k ∈ leafB d δ b I M u ∧ lvl d δ b I u k = lvl d δ b I u k₀ := by
  have h1 := lvl_calm hk₀
  have h2 := lvl_le d δ b I u k₀
  rw [← h] at h1
  refine ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, _, h2, h1⟩, le_antisymm ?_
    (Nat.le_findGreatest h2 h1)⟩
  by_contra h3
  have h4 := lvl_calm (Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, _, h2, h1⟩ :
    k ∈ leafB d δ b I M u)
  rw [div_pow_eq (not_le.1 h3).le, h, ← div_pow_eq (not_le.1 h3).le] at h4
  exact not_calm (not_le.1 h3) (lvl_le d δ b I u k) h4

theorem div_lt_nodes (hi : i ≤ I) (hk : k < M*4^I) : k/4^i < M*4^(I-i) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
  exact hk

/-! ### Energy -/

theorem ene_mono (hd : 0 < d) (u : ℕ → ℝ) {p q p' q' : ℕ} (h1 : p' ≤ p) (h2 : q ≤ q') :
    ene d u p q ≤ ene d u p' q' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h1 h2) fun _ _ _ => by positivity

theorem ene_blocks (d : ℝ) (u : ℕ → ℝ) (N w : ℕ) :
    ∑ c ∈ Finset.range N, ene d u (c*w) ((c+1)*w) = ene d u 0 (N*w) := by
  induction N with
  | zero => simp [ene]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← ene_add d u (Nat.zero_le _)
      (Nat.mul_le_mul_right w (Nat.le_succ N))]

/-- Number of intervals of w cells with energy above y. -/
theorem energy_count (hd : 0 < d) {y : ℝ} (hy : 0 < y) (N w : ℕ) (P : Finset ℕ)
    (hP : P ⊆ Finset.range N) (h : ∀ c ∈ P, y ≤ ene d u (c*w) ((c+1)*w)) :
    (P.card : ℝ) ≤ ene d u 0 (N*w) / y := by
  rw [le_div_iff₀ hy, ← nsmul_eq_mul, ← Finset.sum_const, ← ene_blocks d u N w]
  exact (Finset.sum_le_sum h).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hP fun _ _ _ => ene_nonneg hd u _ _)

theorem not_calm_ene (hd : 0 < d) (hb : 0 < b) (h : ¬ Calm d δ b u i c) :
    δ^2/4^i ≤ ene d u (c*(4^i*b)) ((c+1)*(4^i*b)) := by
  have h1 : 0 < (b:ℝ)*d := by positivity
  have h2 := not_le.1 h
  rw [div_le_iff₀ (by positivity)]
  refine le_of_lt (lt_of_mul_lt_mul_right ?_ h1.le)
  linarith

/-- The number of blocks in no leaf. -/
theorem bad_count (hd : 0 < d) (hb : 0 < b) (hδ : 0 < δ) (hu : Curve d Λ (M*4^I*b) u) :
    ((Finset.range (M*4^I) \ leafB d δ b I M u).card : ℝ) ≤ Λ*((M*4^I*b:ℕ)*d)/δ^2 := by
  refine (energy_count hd (sq_pos_of_pos hδ) (M*4^I) b _ Finset.sdiff_subset fun k hk => ?_).trans
    (by unfold Curve at hu; gcongr)
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hk
  have h3 : ¬ Calm d δ b u 0 k := fun h => h2 (Finset.mem_filter.2
    ⟨h1, 0, Nat.zero_le I, by simpa using h⟩)
  simpa using not_calm_ene hd hb h3

/-! ### The level on a leaf -/

theorem block_in (i k b : ℕ) :
    k/4^i*(4^i*b) ≤ k*b ∧ (k+1)*b ≤ (k/4^i+1)*(4^i*b) := by
  constructor
  · rw [← mul_assoc]; exact Nat.mul_le_mul_right b (Nat.div_mul_le_self k _)
  · rw [← mul_assoc]
    refine Nat.mul_le_mul_right b ?_
    have := Nat.lt_div_mul_add (a := k) (b := 4^i) (by positivity)
    rw [add_mul, one_mul]; omega

/-- On a calm interval u moves by at most δ√(bd). -/
theorem calm_move (hd : 0 < d) (hb : 0 < b) (hδ : 0 < δ) (h : Calm d δ b u i c) {x : ℕ}
    (h1 : c*(4^i*b) ≤ x) (h2 : x ≤ (c+1)*(4^i*b)) : |u x - u (c*(4^i*b))| ≤ δ*√(b*d) := by
  rcases h1.eq_or_lt with h3 | h3
  · rw [← h3, sub_self, abs_zero]; positivity
  have h4 := sq_le_ene hd u h3
  rw [div_le_iff₀ (wid_pos hd h3)] at h4
  have h5 : wid d (c*(4^i*b)) x ≤ 4^i*(b*d) := by
    have h6 := wid_le hd (le_refl (c*(4^i*b))) h2
    refine h6.trans (le_of_eq ?_)
    unfold wid; push_cast; ring
  have h7 := ene_mono hd u (le_refl (c*(4^i*b))) h2
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ _ := h4
    _ ≤ ene d u (c*(4^i*b)) ((c+1)*(4^i*b)) * (4^i*(b*d)) := by
        gcongr
        · exact wid_nonneg hd h1
        · exact ene_nonneg hd u _ _
    _ ≤ _ := by rw [mul_comm]; exact h

theorem lbl_close (hd : 0 < d) (hb : 0 < b) (hδ : 0 < δ) (W u : ℕ → ℝ) (i c : ℕ) :
    |u (c*(4^i*b)) - nlev d δ b W u i c| ≤ δ*√(b*d)/2 := by
  have hr : 0 < δ*√(b*d) := by positivity
  have h := abs_sub_round ((u (c*(4^i*b)) - W (c*(4^i*b))) / (δ*√(b*d)))
  have h1 : u (c*(4^i*b)) - nlev d δ b W u i c = ((u (c*(4^i*b)) - W (c*(4^i*b))) / (δ*√(b*d)) -
      round ((u (c*(4^i*b)) - W (c*(4^i*b))) / (δ*√(b*d)))) * (δ*√(b*d)) := by
    rw [sub_mul, div_mul_cancel₀ _ hr.ne', nlev, lbl]; ring
  rw [h1, abs_mul, abs_of_pos hr]
  calc _ ≤ 1/2*(δ*√(b*d)) := by gcongr
    _ = _ := by ring

/-- On its leaf the curve is close to the level. -/
theorem lev_close (hd : 0 < d) (hb : 0 < b) (hδ : 0 < δ) (W : ℕ → ℝ)
    (hk : k ∈ leafB d δ b I M u) {x : ℕ} (h1 : k*b ≤ x) (h2 : x ≤ (k+1)*b) :
    |u x - lev d δ b I W u k| ≤ 2*δ*√(b*d) := by
  have h3 := block_in (lvl d δ b I u k) k b
  have h4 := calm_move hd hb hδ (lvl_calm hk) (h3.1.trans h1) (h2.trans h3.2)
  have h5 := lbl_close hd hb hδ W u (lvl d δ b I u k) (k/4^(lvl d δ b I u k))
  have h6 : 0 < δ*√(b*d) := by positivity
  refine (abs_sub_le _ (u (k/4^(lvl d δ b I u k)*(4^(lvl d δ b I u k)*b))) _).trans ?_
  unfold lev; linarith

/-! ### The number of leaves -/

/-- Leaves of 4^i b cells. -/
def leafs (d δ : ℝ) (b I M : ℕ) (u : ℕ → ℝ) (i : ℕ) : Finset ℕ :=
  ((leafB d δ b I M u).filter fun k => lvl d δ b I u k = i).image (· / 4^i)

theorem leafs_sub (hi : i ≤ I) : leafs d δ b I M u i ⊆ Finset.range (M*4^(I-i)) := fun c hc => by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
  have h1 := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1
  exact Finset.mem_range.2 (div_lt_nodes hi h1)

/-- Leaves below the top have parents that are not calm. The length of the path is l. -/
theorem leaf_count (hd : 0 < d) (hb : 0 < b) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΛ : 1 ≤ Λ)
    (hI : 1/4 ≤ 4^I*b*d) (hu : Curve d Λ (M*4^I*b) u) (hi : i ≤ I) :
    ((leafs d δ b I M u i).card : ℝ) ≤ 16*Λ*((M*4^I*b:ℕ)*d)*4^i/δ^2 := by
  have hl : 0 ≤ ((M*4^I*b:ℕ):ℝ)*d := by positivity
  rcases hi.eq_or_lt with rfl | hi'
  · -- the top length
    have h1 := Finset.card_le_card (leafs_sub (d := d) (δ := δ) (b := b) (M := M) (u := u) hi)
    rw [Nat.sub_self, pow_zero, mul_one, Finset.card_range] at h1
    have h2 : ((leafs d δ b i M u i).card : ℝ) ≤ M := Nat.cast_le.2 h1
    rw [le_div_iff₀ (by positivity)]
    push_cast
    have h3 : δ^2 ≤ 1 := by nlinarith
    have h4 : (1:ℝ) ≤ 4^i := one_le_pow₀ (by norm_num)
    have hM : (0:ℝ) ≤ M := Nat.cast_nonneg M
    calc _ ≤ (M:ℝ)*1 := by gcongr
      _ ≤ (M:ℝ)*(4*(4^i*b*d)) := by gcongr; linarith
      _ = 4*1*(M*4^i*b*d)*1 := by ring
      _ ≤ 16*Λ*(M*4^i*b*d)*4^i := by gcongr; norm_num
      _ = _ := by ring
  · -- parents
    set P := (leafs d δ b I M u i).image (· / 4)
    have h1 : (leafs d δ b I M u i).card ≤ 4*P.card := by
      refine Finset.card_le_mul_card_image _ 4 fun c _ => ?_
      refine (Finset.card_le_card (t := Finset.Ico (4*c) (4*c+4)) fun x hx => ?_).trans (by simp)
      have := (Finset.mem_filter.1 hx).2
      rw [Finset.mem_Ico]; omega
    have h2 : (P.card : ℝ) ≤ ene d u 0 (M*4^(I-(i+1))*(4^(i+1)*b)) / (δ^2/4^(i+1)) := by
      refine energy_count hd (by positivity) _ _ P (fun c hc => ?_) fun c hc => ?_
      all_goals
        obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc'
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
        have e : k/4^i/4 = k/4^(i+1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
        simp only [e]
      · exact Finset.mem_range.2
          (div_lt_nodes hi' (Finset.mem_range.1 (Finset.mem_filter.1 hk1).1))
      · exact not_calm_ene hd hb (not_calm (by omega) hi')
    have e : M*4^(I-(i+1))*(4^(i+1)*b) = M*4^I*b := by
      rw [show M*4^(I-(i+1))*(4^(i+1)*b) = M*(4^(I-(i+1))*4^(i+1))*b by ring, ← pow_add,
        Nat.sub_add_cancel hi']
    rw [e] at h2
    unfold Curve at hu
    calc ((leafs d δ b I M u i).card : ℝ) ≤ 4*P.card := by exact_mod_cast h1
      _ ≤ 4*(Λ*((M*4^I*b:ℕ)*d)/(δ^2/4^(i+1))) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = _ := by rw [pow_succ]; field_simp; ring

end OracleCount.PriceLimit
