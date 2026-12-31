import MenuOrder.Round
import MeshExcess.UpperPoint

/-! # The cases of one knot

`osc_sq`: the squared range of α on a bin against its bias and the squared increments of α.
`weight_le`: the sum of range times squared noise over the knots is bounded by the variation, the sum
of the squared ranges, the noise at the bad points, and the terms of the levels. -/

open Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess

variable {α g : ℕ → ℝ} {A κ : ℝ} {i j k m M L r : ℕ}

/-- Sum of the squared increments of α. -/
def energy (α : ℕ → ℝ) (j : ℕ) : ℝ := ∑ l ∈ Finset.range j, (α (l+1) - α l)^2

theorem energy_sub (h : i ≤ j) :
    energy α j - energy α i = ∑ l ∈ Finset.Ico i j, (α (l+1) - α l)^2 :=
  (Finset.sum_Ico_eq_sub _ h).symm

/-- Cauchy and Schwarz. -/
theorem sub_sq_le {p q : ℕ} (hi : i ≤ p) (h : p ≤ q) (hj : q ≤ j) :
    (α q - α p)^2 ≤ ((q:ℝ)-p) * (energy α j - energy α i) := by
  have e : α q - α p = ∑ l ∈ Finset.Ico p q, (α (l+1) - α l) := (Finset.sum_Ico_sub α h).symm
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.Ico p q) (f := fun l => α (l+1) - α l)
  rw [← e, Nat.card_Ico, Nat.cast_sub h] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (Nat.cast_le.2 h)))
  rw [energy_sub (hi.trans (h.trans hj))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hi hj) fun _ _ _ => sq_nonneg _

theorem sub_sq_le' {p q : ℕ} (h1 : p ∈ Finset.Icc i j) (h2 : q ∈ Finset.Icc i j)
    (h3 : p ≤ q + r) (h4 : q ≤ p + r) :
    (α q - α p)^2 ≤ r * (energy α j - energy α i) := by
  rw [Finset.mem_Icc] at h1 h2
  have h0 : 0 ≤ energy α j - energy α i := by
    rw [energy_sub (h1.1.trans h1.2)]; positivity
  rcases le_total p q with h | h
  · refine (sub_sq_le h1.1 h h2.2).trans (mul_le_mul_of_nonneg_right ?_ h0)
    have : (q:ℝ) ≤ p + r := by exact_mod_cast h4
    linarith
  · rw [show (α q - α p)^2 = (α p - α q)^2 by ring]
    refine (sub_sq_le h2.1 h h1.2).trans (mul_le_mul_of_nonneg_right ?_ h0)
    have : (p:ℝ) ≤ q + r := by exact_mod_cast h3
    linarith

theorem osc_sq (α : ℕ → ℝ) (h : i < j) (hr : 0 < r) : osc α i j ^ 2 ≤
    8/(r:ℝ) * ∑ l ∈ Finset.Ico i j, (α l - MeshExcess.slope α i j)^2 +
      8*r*(energy α j - energy α i) := by
  set D := energy α j - energy α i with hD
  set B := ∑ l ∈ Finset.Ico i j, (α l - MeshExcess.slope α i j)^2 with hB
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hD0 : 0 ≤ D := by rw [hD, energy_sub h.le]; positivity
  have hB0 : 0 ≤ B := by positivity
  have hc : 0 ≤ 8/(r:ℝ)*B + 8*r*D := by positivity
  have key : ∀ l ∈ Finset.Icc i j, ∀ l' ∈ Finset.Icc i j,
      (α l - α l')^2 ≤ 8/(r:ℝ)*B + 8*r*D := by
    intro l hl l' hl'
    rcases le_or_gt (j - i) r with hs | hs
    · rw [Finset.mem_Icc] at hl hl'
      have h1 := sub_sq_le' (α := α) (r := r) (i := i) (j := j)
        (Finset.mem_Icc.2 hl') (Finset.mem_Icc.2 hl) (by omega) (by omega)
      have : 0 ≤ 8/(r:ℝ)*B + 7*r*D := by positivity
      linarith
    · have one {q : ℕ} (hq : q ∈ Finset.Icc i j) :
          (α q - MeshExcess.slope α i j)^2 ≤ 2/(r:ℝ)*B + 2*r*D := by
        have hq' := Finset.mem_Icc.1 hq
        obtain ⟨a, h1, h2, h3, h4⟩ : ∃ a, i ≤ a ∧ a + r ≤ j ∧ a ≤ q ∧ q ≤ a + r := by
          by_cases h : q + r ≤ j
          · exact ⟨q, hq'.1, h, le_rfl, by omega⟩
          · exact ⟨j - r, by omega, by omega, by omega, by omega⟩
        have h5 : ∀ p ∈ Finset.Ico a (a+r), (α q - MeshExcess.slope α i j)^2 ≤
            2*(α p - MeshExcess.slope α i j)^2 + 2*(r*D) := fun p hp => by
          rw [Finset.mem_Ico] at hp
          have := sub_sq_le' (α := α) (r := r) (i := i) (j := j) (p := p) (q := q)
            (Finset.mem_Icc.2 ⟨by omega, by omega⟩) hq (by omega) (by omega)
          nlinarith [sq_nonneg ((α p - MeshExcess.slope α i j) - (α q - α p))]
        have h6 := Finset.sum_le_sum h5
        rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
          Nat.add_sub_cancel_left, nsmul_eq_mul] at h6
        have h7 : ∑ p ∈ Finset.Ico a (a+r), (α p - MeshExcess.slope α i j)^2 ≤ B :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h1 h2) fun _ _ _ =>
            sq_nonneg _
        have h8 : (r:ℝ) * (α q - MeshExcess.slope α i j)^2 ≤ r*(2/(r:ℝ)*B + 2*r*D) := by
          have e : r*(2/(r:ℝ)*B + 2*r*D) = 2*B + r*(2*(r*D)) := by field_simp
          rw [e]; linarith
        exact le_of_mul_le_mul_left h8 hr0
      have h1 := one hl
      have h2 := one hl'
      have e : 8/(r:ℝ)*B + 8*r*D = 4*(2/(r:ℝ)*B + 2*r*D) := by ring
      rw [e]
      nlinarith [sq_nonneg ((α l - MeshExcess.slope α i j) + (α l' - MeshExcess.slope α i j))]
  have h1 : osc α i j ≤ √(8/(r:ℝ)*B + 8*r*D) :=
    osc_le (Real.sqrt_nonneg _) fun l hl l' hl' => Real.le_sqrt_of_sq_le (key l hl l' hl')
  calc osc α i j ^ 2 ≤ √(8/(r:ℝ)*B + 8*r*D) ^ 2 := pow_le_pow_left₀ (osc_nonneg _ _ _) h1 2
    _ = _ := Real.sq_sqrt hc

theorem ranges_le (A : ℝ) (α g : ℕ → ℝ) (hr : 0 < r) (M : ℕ) :
    ranges A α g M ≤ 32/(r:ℝ) * chainBase A α g M + 32*r*energy α M := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have h1 : ranges A α g M ≤ knotSum (taxed A α g)
      (fun i k j => 2*osc α i k ^ 2 + 2*osc α k j ^ 2) M :=
    knotSum_mono fun i k j _ _ _ => by nlinarith [sq_nonneg (osc α i k - osc α k j)]
  have h2 := knotSum_pair_le (c := taxed A α g) (f := fun i j => 2*osc α i j ^ 2) (m := M)
    fun i j _ _ => by positivity
  have h3 : binSum (taxed A α g) (fun i j => 2*osc α i j ^ 2) M ≤ binSum (taxed A α g)
      (fun i j => 16/(r:ℝ) * base α g i j + 16*r*(energy α j - energy α i)) M := by
    refine binSum_mono fun i j h _ => ?_
    have h4 := osc_sq α h hr
    have h5 : ∑ l ∈ Finset.Ico i j, (α l - MeshExcess.slope α i j)^2 ≤ base α g i j := by
      have := len_pos h
      have : 0 ≤ (psum g j - psum g i)^2 / ((j:ℝ) - i) := by positivity
      rw [base_eq α g h]; linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 16/(r:ℝ) by positivity)
    have e : 16/(r:ℝ) = 2*(8/(r:ℝ)) := by ring
    rw [e] at h6 ⊢
    linarith
  rw [binSum_add, binSum_mul _ (base α g), binSum_mul _ (fun i j => energy α j - energy α i),
    binSum_telescope] at h3
  have : energy α 0 = 0 := by simp [energy]
  rw [this] at h3
  unfold chainBase
  have e : 32/(r:ℝ) = 2*(16/(r:ℝ)) := by ring
  rw [e]
  linarith

/-! ### Levels -/

/-- The window of level m is calm. -/
def calmL (A : ℝ) (k m : ℕ) : Set (ℕ → ℝ) := calm k (16^m) (A*8^m)

/-- Level m-1 is not calm. -/
def rareL (A : ℝ) (k m : ℕ) : Set (ℕ → ℝ) := if m = 1 then univ else (calmL A k (m-1))ᶜ

/-- A bad point: not regular, or large noise next to k, or level L is not calm. -/
def badL (A : ℝ) (Reg : ℕ → Prop) (M k L : ℕ) : Set (ℕ → ℝ) :=
  {g | ¬ Reg k ∨ 4^L ≤ cell2 g k ∨ (16^L < k ∧ k + 16^L < M ∧ g ∉ calmL A k L)}

/-- A knot with small ranges has long bins. -/
theorem room (h : 0 < jump A α k M g) {R : ℕ} (hR : 2 * jump A α k M g * (R+1) ≤ 1) :
    ∃ i j, i + R < k ∧ k + R < j ∧ j ≤ M ∧ taxed A α g i k + taxed A α g k j ≤ taxed A α g i j ∧
      (jump A α k M g = osc α i k + osc α k j) ∧
      ∀ f f' : ℕ → ℕ → ℝ, (∀ a b, a < b → b ≤ M → (b ≤ i ∨ j ≤ a) → f a b = f' a b) →
        binSum (taxed A α g) f M - binSum (taxed A α g) f' M =
          (f i k - f' i k) + (f k j - f' k j) := by
  rcases knot_cases (taxed A α g) k M with h1 | ⟨i, j, h1, h2, h3, h4, h5, h6⟩
  · rw [jump, h1 fun i q j => osc α i q + osc α q j] at h; exact absurd h (lt_irrefl _)
  have e : jump A α k M g = osc α i k + osc α k j := h5 fun i q j => osc α i q + osc α q j
  have h7 := (taxed_knot h1 h2 h4).2
  rw [← e] at h7
  have ha := len_pos h1
  have hb := len_pos h2
  have h8 : 0 < 1/((k:ℝ)-i) := by positivity
  have h9 : 0 < 1/((j:ℝ)-k) := by positivity
  have key {x : ℝ} (hx : 0 < x) (h : 1/x < 2 * jump A α k M g) : (R:ℝ) + 1 < x := by
    by_contra hc
    push Not at hc
    have a1 := one_div_le_one_div_of_le hx hc
    have a2 : 2 * jump A α k M g ≤ 1/((R:ℝ)+1) := by
      rw [le_div_iff₀ (by positivity)]; exact hR
    linarith
  have k1 := key ha (by linarith)
  have k2 := key hb (by linarith)
  refine ⟨i, j, ?_, ?_, h3, h4, e, h6⟩
  · have : (i:ℝ) + R < k := by linarith
    exact_mod_cast this
  · have : (k:ℝ) + R < j := by linarith
    exact_mod_cast this

/-- A flagged knot with small ranges, with first calm level m. -/
def levelSet (A Λ : ℝ) (α : ℕ → ℝ) (Reg : ℕ → Prop) (M k m : ℕ) : Set (ℕ → ℝ) :=
  {g | Reg k ∧ 0 < jump A α k M g ∧ jump A α k M g ≤ Λ ∧ mark A g k = 1 ∧
    g ∈ calmL A k m ∧ g ∈ rareL A k m}

def levelT (A Λ : ℝ) (α : ℕ → ℝ) (Reg : ℕ → Prop) (M k m : ℕ) (g : ℕ → ℝ) : ℝ :=
  if g ∈ levelSet A Λ α Reg M k m then jump A α k M g * cell2 g k else 0

theorem levelT_nonneg (A Λ : ℝ) (α : ℕ → ℝ) (Reg : ℕ → Prop) (M k m : ℕ) (g : ℕ → ℝ) :
    0 ≤ levelT A Λ α Reg M k m g := by
  unfold levelT; split_ifs
  · exact mul_nonneg (jump_nonneg _ _ _ _ _) (cell2_nonneg _ _)
  · exact le_rfl

theorem point_le (hκ : 0 < κ) (hA : 0 ≤ A) (hL : 1 ≤ L) (hr : 2*(4^L/κ)*(16^L+1) ≤ 1)
    (Reg : ℕ → Prop) (hk : k ≠ 0) (g : ℕ → ℝ) :
    jump A α k M g * cell2 g k ≤ 2*A^2 * jump A α k M g + κ * jump A α k M g ^ 2 +
      1/κ * (badL A Reg M k L).indicator (fun g => cell2 g k ^ 2) g +
      ∑ m ∈ Finset.Icc 1 L, levelT A (4^L/κ) α Reg M k m g := by
  have hs : 0 ≤ ∑ m ∈ Finset.Icc 1 L, levelT A (4^L/κ) α Reg M k m g :=
    Finset.sum_nonneg fun m _ => levelT_nonneg _ _ _ _ _ _ _ _
  have hb : 0 ≤ 1/κ * (badL A Reg M k L).indicator (fun g => cell2 g k ^ 2) g :=
    mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) _)
  have hl := jump_nonneg A α k M g
  have hw := cell2_nonneg g k
  set l := jump A α k M g with hldef
  set w := cell2 g k with hwdef
  have h0 : 0 ≤ 2*A^2*l := by positivity
  have h1 : 0 ≤ κ*l^2 := by positivity
  by_cases c1 : mark A g k = 1
  swap
  · have h2 : w ≤ 2*A^2 := by
      unfold mark at c1
      rw [ite_eq_right hk] at c1
      split_ifs at c1 with c
      · exact (c1 rfl).elim
      · push Not at c
        have a := pow_le_pow_left₀ (abs_nonneg _) c.1 2
        have b := pow_le_pow_left₀ (abs_nonneg _) c.2 2
        rw [sq_abs] at a b
        rw [hwdef, cell2]; linarith
    have := mul_le_mul_of_nonneg_left h2 hl
    linarith
  by_cases c2 : g ∈ badL A Reg M k L
  · rw [indicator_of_mem c2]
    have h3 : 0 ≤ 1/κ * (κ*l - w)^2 := by positivity
    have h4 : 1/κ * (κ*l - w)^2 = κ*l^2 - 2*(l*w) + 1/κ*w^2 := by field_simp; ring
    have : 0 ≤ l*w := by positivity
    change _ ≤ _ + _ + 1/κ * w^2 + _
    linarith
  simp only [badL, mem_ofPred_eq, not_or, not_le, not_not, not_and] at c2
  obtain ⟨c3, c4, c5'⟩ := c2
  by_cases c6 : l ≤ 4^L/κ
  swap
  · push Not at c6
    rw [div_lt_iff₀ hκ] at c6
    have := mul_le_mul_of_nonneg_left (c4.le.trans c6.le) hl
    linarith
  rcases hl.eq_or_lt with h | hpos
  · rw [← h] at h0 h1 ⊢; linarith
  have c5 : g ∈ calmL A k L := by
    obtain ⟨i, j, h1, h2, h3, -⟩ := room (R := 16^L) hpos (by
      push_cast
      refine le_trans ?_ hr
      gcongr)
    exact c5' (by omega) (by omega)
  have hex : ∃ m, 1 ≤ m ∧ g ∈ calmL A k m := ⟨L, hL, c5⟩
  obtain ⟨hm1, hm2⟩ := Nat.find_spec hex
  set m := Nat.find hex with hm
  have hmL : m ≤ L := Nat.find_min' hex ⟨hL, c5⟩
  have hrare : g ∈ rareL A k m := by
    unfold rareL
    split_ifs with h7
    · exact mem_univ g
    · have h8 := Nat.find_min hex (m := m-1) (by omega)
      exact fun h9 => h8 ⟨by omega, h9⟩
  have hin : g ∈ levelSet A (4^L/κ) α Reg M k m := ⟨c3, hpos, c6, c1, hm2, hrare⟩
  have h7 := Finset.single_le_sum (f := fun m => levelT A (4^L/κ) α Reg M k m g)
    (fun m _ => levelT_nonneg _ _ _ _ _ _ _ _) (Finset.mem_Icc.2 ⟨hm1, hmL⟩)
  have h8 : levelT A (4^L/κ) α Reg M k m g = l*w := by rw [levelT, ite_eq_left hin]
  rw [h8] at h7
  linarith

/-- **Bound for every sample.** -/
theorem weight_le (hκ : 0 < κ) (hA : 0 ≤ A) (hL : 1 ≤ L) (hr : 2*(4^L/κ)*(16^L+1) ≤ 1)
    (Reg : ℕ → Prop) (g : ℕ → ℝ) (M : ℕ) :
    weight A α g M ≤ 4*A^2 * var α M + κ * ranges A α g M +
      1/κ * ∑ k ∈ Finset.Ico 1 M, (badL A Reg M k L).indicator (fun g => cell2 g k ^ 2) g +
      ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ Finset.Ico 1 M, levelT A (4^L/κ) α Reg M k m g := by
  have tot (h : ℕ → ℕ → ℕ → ℝ) : ∑ k ∈ Finset.Ico 1 M,
      knotSum (taxed A α g) (fun i q j => if q = k then h i q j else 0) M =
      knotSum (taxed A α g) h M := by
    rw [← knot_total]
    refine Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_
    · rw [Finset.mem_Ico] at hk; exact Finset.mem_Icc.2 ⟨hk.1, hk.2.le⟩
    · have : k = M := by rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico] at hk'; omega
      subst this
      rcases knot_cases (taxed A α g) k k with h1 | ⟨i, j, h1, h2, h3, -⟩
      · exact h1 h
      · omega
  have e1 : weight A α g M = ∑ k ∈ Finset.Ico 1 M, jump A α k M g * cell2 g k := by
    rw [weight, ← tot]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [jump, mul_comm, ← knotSum_mul]
    refine knotSum_congr fun i q j _ _ _ => ?_
    split_ifs with h
    · rw [h]; ring
    · rw [mul_zero]
  have e2 : ranges A α g M = ∑ k ∈ Finset.Ico 1 M, jump A α k M g ^ 2 := by
    rw [ranges, ← tot]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases knot_cases (taxed A α g) k M with h | ⟨i, j, -, -, -, -, h, -⟩
    · rw [jump, h fun i q j => (osc α i q + osc α q j)^2, h fun i q j => osc α i q + osc α q j]
      ring
    · rw [jump, h fun i q j => (osc α i q + osc α q j)^2, h fun i q j => osc α i q + osc α q j]
  have e3 : ∑ k ∈ Finset.Ico 1 M, jump A α k M g ≤ 2*var α M := by
    unfold jump
    rw [tot fun i q j => osc α i q + osc α q j]
    exact jumps_le _ _ _
  have h1 := Finset.sum_le_sum fun k (hk : k ∈ Finset.Ico 1 M) =>
    point_le (α := α) (M := M) (k := k) hκ hA hL hr Reg (by have := (Finset.mem_Ico.1 hk).1; omega) g
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm (s := Finset.Ico 1 M), ← e1, ← e2] at h1
  have := mul_le_mul_of_nonneg_left e3 (show 0 ≤ 2*A^2 by positivity)
  linarith

/-- Every knot lies in at most 2R+1 windows. -/
theorem nearby_sum (A : ℝ) (α : ℕ → ℝ) (R M : ℕ) (s : Finset ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ s, nearby A α k R M g ≤ (2*R+1) * (2*var α M) := by
  unfold nearby
  rw [← knotSum_sum s (taxed A α g)
    (fun k i q j => if k ≤ q + R ∧ q ≤ k + R then osc α i q + osc α q j else 0) M]
  have h1 : knotSum (taxed A α g) (fun i q j =>
      ∑ k ∈ s, if k ≤ q + R ∧ q ≤ k + R then osc α i q + osc α q j else 0) M ≤
      knotSum (taxed A α g) (fun i q j => (2*R+1) * (osc α i q + osc α q j)) M := by
    refine knotSum_mono fun i q j h2 h3 _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pair_nonneg α i q j)
    have h4 : (s.filter fun k => k ≤ q + R ∧ q ≤ k + R) ⊆ Finset.Icc (q-R) (q+R) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      omega
    have h5 := Finset.card_le_card h4
    rw [Nat.card_Icc] at h5
    have h6 : (s.filter fun k => k ≤ q + R ∧ q ≤ k + R).card ≤ 2*R+1 := by omega
    exact_mod_cast h6
  rw [knotSum_mul _ (fun i q j => osc α i q + osc α q j)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (jumps_le _ _ _) (by positivity))

end OracleCount.MenuOrder
