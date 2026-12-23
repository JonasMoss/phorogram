module

public import MeshExcess.UpperCompare
public import MeshExcess.UpperSwap
public import Mathlib.Algebra.Order.Chebyshev

/-! # A fresh path near one knot

`oracle/notes/wip/mesh-upper.md`, sections 5 and 6, for one knot k and one window of R cells on
each side.

* `fresh k R g h`: the path g with fresh noise from h in the window. The sums over both halves of
  the window stay.
* `fresh_law`: (`fresh k R g h`, `fresh k R h g`) has the law of two independent paths.
* `knotLen η k M g`: the length of the two bins at k, or 0 if k is no interior knot.
* `fresh_knot`: Lemma 6 for the fresh path. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk
variable {η : ℝ} {g h : ℕ → ℝ} {k R M : ℕ}

/-- The cells to the left of k. -/
def lblock (k R : ℕ) : Finset ℕ := Finset.Ico (k-R) k

/-- The cells to the right of k. -/
def rblock (k R : ℕ) : Finset ℕ := Finset.Ico k (k+R)

theorem blocks_disjoint {l : ℕ} (h : l ∈ lblock k R) : l ∉ rblock k R := by
  simp only [lblock, rblock, Finset.mem_Ico] at h ⊢; omega

/-- The path g with fresh noise from h next to k. -/
def fresh (k R : ℕ) (g h : ℕ → ℝ) : ℕ → ℝ := mix (lblock k R) (mix (rblock k R) g h) h

theorem bmean_mix_right (g h : ℕ → ℝ) :
    bmean (lblock k R) (mix (rblock k R) g h) = bmean (lblock k R) g := by
  unfold bmean
  rw [Finset.sum_congr rfl fun l hl => mix_of_notMem g h (blocks_disjoint hl)]

theorem fresh_left {l : ℕ} (g h : ℕ → ℝ) (hl : l ∈ lblock k R) :
    fresh k R g h l = bmean (lblock k R) g + h l - bmean (lblock k R) h := by
  rw [fresh, mix_of_mem _ _ hl, bmean_mix_right]

theorem fresh_right {l : ℕ} (g h : ℕ → ℝ) (hl : l ∈ rblock k R) :
    fresh k R g h l = bmean (rblock k R) g + h l - bmean (rblock k R) h := by
  rw [fresh, mix_of_notMem _ _ fun h => blocks_disjoint h hl, mix_of_mem _ _ hl]

theorem fresh_off {l : ℕ} (g h : ℕ → ℝ) (h1 : l ∉ lblock k R) (h2 : l ∉ rblock k R) :
    fresh k R g h l = g l := by
  rw [fresh, mix_of_notMem _ _ h1, mix_of_notMem _ _ h2]

theorem fresh_eq (g h : ℕ → ℝ) : fresh k R g h =
    mix (lblock k R) (mix (rblock k R) g h) (mix (rblock k R) h g) := by
  funext l
  by_cases hl : l ∈ lblock k R
  · rw [fresh_left g h hl, mix_of_mem _ _ hl, bmean_mix_right, bmean_mix_right,
      mix_of_notMem _ _ (blocks_disjoint hl)]
  · rw [fresh, mix_of_notMem _ _ hl, mix_of_notMem _ _ hl]

theorem fresh_measurable (k R : ℕ) :
    Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) => fresh k R p.1 p.2 :=
  (mix_measurable (lblock k R)).comp
    (f := fun p : (ℕ → ℝ) × (ℕ → ℝ) => (mix (rblock k R) p.1 p.2, p.2))
    ((mix_measurable (rblock k R)).prodMk measurable_snd)

theorem fresh_pair_measurable (k R : ℕ) : Measurable
    fun p : (ℕ → ℝ) × (ℕ → ℝ) => (fresh k R p.1 p.2, fresh k R p.2 p.1) :=
  (fresh_measurable k R).prodMk ((fresh_measurable k R).comp
    (f := fun p : (ℕ → ℝ) × (ℕ → ℝ) => (p.2, p.1)) measurable_swap)

/-- Fresh path and rest have the law of two independent paths. -/
theorem fresh_law (k R : ℕ) :
    (gaussLaw.prod gaussLaw).map (fun p => (fresh k R p.1 p.2, fresh k R p.2 p.1)) =
      gaussLaw.prod gaussLaw := by
  have hM (s : Finset ℕ) : Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
      (mix s p.1 p.2, mix s p.2 p.1) :=
    (mix_measurable s).prodMk ((mix_measurable s).comp measurable_swap)
  conv_rhs => rw [← mix_law (lblock k R), ← mix_law (rblock k R),
    Measure.map_map (hM _) (hM _)]
  congr 1
  funext p
  exact Prod.ext (fresh_eq _ _) (fresh_eq _ _)

theorem bmean_fresh_left (g h : ℕ → ℝ) :
    bmean (lblock k R) (fresh k R g h) = bmean (lblock k R) g := by
  rw [fresh, mix_mean, bmean_mix_right]

theorem bmean_fresh_right (g h : ℕ → ℝ) :
    bmean (rblock k R) (fresh k R g h) = bmean (rblock k R) g := by
  rw [← mix_mean (rblock k R) g h]
  unfold bmean
  rw [Finset.sum_congr rfl fun l hl => ?_]
  rw [fresh, mix_of_notMem _ _ fun h => blocks_disjoint h hl]

theorem fresh_fresh (g h : ℕ → ℝ) : fresh k R (fresh k R g h) (fresh k R h g) = g := by
  funext l
  by_cases h1 : l ∈ lblock k R
  · rw [fresh_left _ _ h1, bmean_fresh_left, bmean_fresh_left, fresh_left _ _ h1]; ring
  by_cases h2 : l ∈ rblock k R
  · rw [fresh_right _ _ h2, bmean_fresh_right, bmean_fresh_right, fresh_right _ _ h2]; ring
  · rw [fresh_off _ _ h1 h2, fresh_off _ _ h1 h2]

/-- The paths g and Z differ as the two fresh parts do. -/
theorem fresh_diff (g h : ℕ → ℝ) (l : ℕ) (hl : l ∈ lblock k R ∨ l ∈ rblock k R) :
    g l - fresh k R g h l = fresh k R h g l - h l := by
  rcases hl with hl | hl
  · rw [fresh_left _ _ hl, fresh_left _ _ hl]; ring
  · rw [fresh_right _ _ hl, fresh_right _ _ hl]; ring

/-! ### Sums of the fresh path -/

theorem card_lblock (hR : R ≤ k) : (lblock k R).card = R := by
  rw [lblock, Nat.card_Ico]; omega

theorem card_rblock : (rblock k R).card = R := by
  rw [rblock, Nat.card_Ico]; omega

theorem fresh_sum_left (g h : ℕ → ℝ) :
    ∑ l ∈ lblock k R, fresh k R g h l = ∑ l ∈ lblock k R, g l := by
  rw [← card_mul_bmean, bmean_fresh_left, card_mul_bmean]

theorem fresh_sum_right (g h : ℕ → ℝ) :
    ∑ l ∈ rblock k R, fresh k R g h l = ∑ l ∈ rblock k R, g l := by
  rw [← card_mul_bmean, bmean_fresh_right, card_mul_bmean]

theorem psum_split (g : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    psum g b = psum g a + ∑ l ∈ Finset.Ico a b, g l := by
  rw [← psum_sub g h]; ring

theorem fresh_psum_low {q : ℕ} (g h : ℕ → ℝ) (hq : q + R ≤ k) :
    psum (fresh k R g h) q = psum g q := by
  unfold psum
  refine Finset.sum_congr rfl fun l hl => fresh_off _ _ ?_ ?_ <;>
    simp only [lblock, rblock, Finset.mem_Ico, Finset.mem_range] at * <;> omega

theorem fresh_psum_mid (g h : ℕ → ℝ) (hR : R ≤ k) :
    psum (fresh k R g h) k = psum g k := by
  rw [psum_split _ (Nat.sub_le k R), psum_split g (Nat.sub_le k R),
    fresh_psum_low g h (by omega)]
  exact congrArg _ (fresh_sum_left g h)

theorem fresh_psum_high {q : ℕ} (g h : ℕ → ℝ) (hR : R ≤ k) (hq : k + R ≤ q) :
    psum (fresh k R g h) q = psum g q := by
  rw [psum_split _ hq, psum_split g hq, psum_split _ (Nat.le_add_right k R),
    psum_split g (Nat.le_add_right k R), fresh_psum_mid g h hR]
  congr 1
  · exact congrArg _ (fresh_sum_right g h)
  · refine Finset.sum_congr rfl fun l hl => fresh_off _ _ ?_ ?_ <;>
      simp only [lblock, rblock, Finset.mem_Ico] at * <;> omega

/-- Sum of the squares in the window. -/
def wsq (k R : ℕ) (h : ℕ → ℝ) : ℝ := ∑ l ∈ lblock k R, h l ^ 2 + ∑ l ∈ rblock k R, h l ^ 2

theorem wsq_nonneg (k R : ℕ) (h : ℕ → ℝ) : 0 ≤ wsq k R h := by unfold wsq; positivity

theorem part_sum_sq {s t : Finset ℕ} (hts : t ⊆ s) (x y : ℕ → ℝ) :
    (∑ l ∈ t, (x l - y l))^2 ≤ s.card * (2 * ∑ l ∈ s, x l ^ 2 + 2 * ∑ l ∈ s, y l ^ 2) := by
  calc (∑ l ∈ t, (x l - y l))^2 ≤ t.card * ∑ l ∈ t, (x l - y l)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ s.card * ∑ l ∈ s, (x l - y l)^2 := by
      refine mul_le_mul (by exact_mod_cast Finset.card_le_card hts)
        (Finset.sum_le_sum_of_subset_of_nonneg hts fun _ _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun l _ => by nlinarith [sq_nonneg (x l + y l)]

/-- The distance of the two paths. -/
theorem fresh_dist (g h : ℕ → ℝ) (hR : R ≤ k) (q : ℕ) :
    (psum g q - psum (fresh k R g h) q)^2 ≤ 2*R * (wsq k R (fresh k R h g) + wsq k R h) := by
  have h0 := wsq_nonneg k R (fresh k R h g)
  have h1 := wsq_nonneg k R h
  have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg _
  have hz : 0 ≤ 2*R * (wsq k R (fresh k R h g) + wsq k R h) := by positivity
  rcases le_or_gt (q+R) k with h2 | h2
  · rw [fresh_psum_low g h h2, sub_self]; simpa using hz
  rcases le_or_gt (k+R) q with h3 | h3
  · rw [fresh_psum_high g h hR h3, sub_self]; simpa using hz
  rcases le_or_gt q k with h4 | h4
  · have hsub : Finset.Ico (k-R) q ⊆ lblock k R := Finset.Ico_subset_Ico_right h4
    rw [psum_split g (show k-R ≤ q by omega), psum_split (fresh k R g h) (show k-R ≤ q by omega),
      fresh_psum_low g h (by omega), add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun l hl => fresh_diff g h l (Or.inl (hsub hl))]
    refine (part_sum_sq hsub _ _).trans ?_
    rw [card_lblock hR]
    have h5 : 0 ≤ ∑ l ∈ rblock k R, fresh k R h g l ^ 2 := by positivity
    have h6 : 0 ≤ ∑ l ∈ rblock k R, h l ^ 2 := by positivity
    have := mul_nonneg hR0 (add_nonneg h5 h6)
    unfold wsq; linarith
  · have hsub : Finset.Ico k q ⊆ rblock k R := Finset.Ico_subset_Ico_right h3.le
    rw [psum_split g h4.le, psum_split (fresh k R g h) h4.le,
      fresh_psum_mid g h hR, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun l hl => fresh_diff g h l (Or.inr (hsub hl))]
    refine (part_sum_sq hsub _ _).trans ?_
    rw [card_rblock]
    have h5 : 0 ≤ ∑ l ∈ lblock k R, fresh k R h g l ^ 2 := by positivity
    have h6 : 0 ≤ ∑ l ∈ lblock k R, h l ^ 2 := by positivity
    have := mul_nonneg hR0 (add_nonneg h5 h6)
    unfold wsq; linarith

theorem fresh_flag {q : ℕ} (g h : ℕ → ℝ) (hq : q + R ≤ k ∨ k + R < q) :
    flag (fresh k R g h) q = flag g q := by
  unfold flag
  split_ifs with h0
  · rfl
  all_goals
    have e : fresh k R g h (q-1) = g (q-1) := by
      refine fresh_off _ _ ?_ ?_ <;>
      simp only [lblock, rblock, Finset.mem_Ico] <;> omega
    simp_all

/-! ### One knot -/

/-- Length of the two bins at k, or 0. -/
def knotLen (η : ℝ) (k M : ℕ) (g : ℕ → ℝ) : ℝ :=
  knotSum (taxCost η g) (fun i q j => if q = k then (j:ℝ) - i else 0) M

theorem knotLen_nonneg (η : ℝ) (k M : ℕ) (g : ℕ → ℝ) : 0 ≤ knotLen η k M g := by
  refine knotSum_nonneg fun i q j h1 h2 _ => ?_
  split_ifs
  · exact (len_pos (h1.trans h2)).le
  · exact le_rfl

theorem knotLen_le (η : ℝ) (k M : ℕ) (g : ℕ → ℝ) : knotLen η k M g ≤ 2 * M := by
  refine le_trans (knotSum_mono fun i q j h1 h2 _ => ?_) (knotSum_length (taxCost η g) M)
  split_ifs
  · exact le_rfl
  · exact (len_pos (h1.trans h2)).le

/-- If the bins at k are not too long, they are not too short, and the window is inside [0,M]. -/
theorem knot_room {Λ : ℝ} (hη : 0 < η) (hΛ : 2*η*Λ*(R+1) ≤ 1) (g : ℕ → ℝ) {i j : ℕ}
    (h1 : i < k) (h2 : k < j) (hl : (j:ℝ) - i ≤ Λ)
    (ho : taxCost η g i k + taxCost η g k j ≤ taxCost η g i j) : i + R < k ∧ k + R < j := by
  obtain ⟨h3, -, -⟩ := tax_knot hη g h1 h2 ho
  have ha := len_pos h1
  have hb := len_pos h2
  have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg _
  have key (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ Λ) (h : 1 ≤ 2*η*(a*b)) :
      (R:ℝ) + 1 ≤ a := by
    by_contra hc
    push Not at hc
    have h4 : 2*η*(a*b) ≤ 2*η*(a*Λ) := by
      have : a*b ≤ a*Λ := mul_le_mul_of_nonneg_left (by linarith) ha.le
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2*η by positivity)
      linarith
    have h5 : a*(2*η*Λ) < (R+1)*(2*η*Λ) := by
      refine mul_lt_mul_of_pos_right hc ?_
      have : 0 < Λ := by linarith
      positivity
    linarith
  have h4 := key _ _ ha hb (by linarith) h3
  have h5 := key _ _ hb ha (by linarith) (by rw [mul_comm ((j:ℝ) - k)]; exact h3)
  constructor
  · have : (i:ℝ) + R + 1 ≤ k := by linarith
    exact_mod_cast this
  · have : (k:ℝ) + R + 1 ≤ j := by linarith
    exact_mod_cast this

/-- **Lemma 6 for the fresh path.** -/
theorem fresh_knot {Λ : ℝ} (hη : 0 < η) (hΛ : 2*η*Λ*(R+1) ≤ 1) (hR : R ≤ k) (g h : ℕ → ℝ)
    (hl : knotLen η k M g ≤ Λ) (h1 : flag g k = 1) (h0 : flag (fresh k R g h) k = 0) :
    knotLen η k M g ≤ (3 + 12*R * (wsq k R (fresh k R h g) + wsq k R h)) *
      near η k R M (fresh k R g h) := by
  have hw : 0 ≤ 2*R * (wsq k R (fresh k R h g) + wsq k R h) := by
    have := wsq_nonneg k R (fresh k R h g)
    have := wsq_nonneg k R h
    positivity
  rcases knot_cases (taxCost η g) k M with h2 | ⟨i, j, h2, h3, h4, h5, h6, h7⟩
  · rw [knotLen, h2 fun i _ j => (j:ℝ) - i]
    refine mul_nonneg ?_ (near_nonneg _ _ _ _ _)
    linarith
  · have e : knotLen η k M g = (j:ℝ) - i := h6 fun i _ j => (j:ℝ) - i
    rw [e] at hl ⊢
    obtain ⟨h8, h9⟩ := knot_room hη hΛ g h2 h3 hl h5
    have h10 := compare_knot (H := √(2*R * (wsq k R (fresh k R h g) + wsq k R h))) hη hR
      (fun q hq => by
        rcases hq with hq | hq | rfl
        · exact fresh_psum_low g h hq
        · exact fresh_psum_high g h hR hq
        · exact fresh_psum_mid g h hR)
      (fun q hq => fresh_flag g h hq)
      (fun q => Real.abs_le_sqrt (fresh_dist g h hR q)) h1 h0 h8.le h9 h4 h7
    rw [Real.sq_sqrt hw] at h10
    refine h10.trans_eq ?_
    ring

end OracleCount.MeshExcess
