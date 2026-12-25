module

public import TameBins.SureBlow
public import TameBins.ProfileLlnRows
import Mathlib.Tactic

/-!
# The law of large numbers, almost surely: statistics that change little

A sum of bounded terms, each of which depends on the observations in a short interval only, changes
little with one observation. This holds for the numbers of points in the stretches, the entries of
the best lists, the bad stretches, and the stretches without guards up to a fixed distance.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount
open TameBins.Sparse (num)
open TameBins.Sparse.Prob (Spread pts)
open TameBins.Profile.Lln

variable {n : ℕ} {Y : ℝ} {Z Z' : Fin n → ℝ}

open Classical in
/-- **Sums of local terms.** `T j` is the set of places that the term `j` depends on, and each place
is in at most `c` of them. -/
theorem lip_sum {ι : Type*} (A : Finset ι) {g : ι → (Fin n → ℝ) → ℝ} {b : ℝ} {c : ℕ}
    (hg : ∀ j ∈ A, ∀ Z, 0 ≤ g j Z ∧ g j Z ≤ b) (hb : 0 ≤ b) (T : ι → Set ℝ)
    (hT : ∀ x, (A.filter fun j => x ∈ T j).card ≤ c)
    (hl : ∀ j ∈ A, ∀ (i : Fin n) (Z Z' : Fin n → ℝ), (∀ k, k ≠ i → Z k = Z' k) → Z i ∉ T j →
      Z' i ∉ T j → g j Z = g j Z') :
    Lip (2 * c * b) (fun Z => ∑ j ∈ A, g j Z) ∧ Lip (2 * c * b) fun Z => -∑ j ∈ A, g j Z := by
  have key : ∀ (i : Fin n) (Z Z' : Fin n → ℝ), (∀ k, k ≠ i → Z k = Z' k) →
      ∑ j ∈ A, g j Z ≤ ∑ j ∈ A, g j Z' + 2 * c * b := by
    intro i Z Z' h
    have h1 : ∀ j ∈ A, g j Z ≤ g j Z' + ((if Z i ∈ T j then b else 0) +
        if Z' i ∈ T j then b else 0) := fun j hj => by
      have g1 := (hg j hj Z).2
      have g2 := (hg j hj Z').1
      by_cases h2 : Z i ∈ T j
      · rw [ite_eq_left h2]; split_ifs <;> linarith
      · by_cases h3 : Z' i ∈ T j
        · rw [ite_eq_left h3, ite_eq_right h2]; linarith
        · rw [hl j hj i Z Z' h h2 h3, ite_eq_right h2, ite_eq_right h3]; linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h4 : (((A.filter fun j => Z i ∈ T j).card : ℕ) : ℝ) ≤ c := by exact_mod_cast hT (Z i)
    have h5 : (((A.filter fun j => Z' i ∈ T j).card : ℕ) : ℝ) ≤ c := by exact_mod_cast hT (Z' i)
    nlinarith [mul_le_mul_of_nonneg_right h4 hb, mul_le_mul_of_nonneg_right h5 hb]
  exact ⟨key, fun i Z Z' h => by
    have := key i Z' Z fun k hk => (h k hk).symm
    simp only; linarith⟩

/-- Numbers in a set that are close to each other. -/
theorem card_close {A : Finset ℕ} {w : ℕ} (h : ∀ i ∈ A, ∀ j ∈ A, j ≤ i + w) : A.card ≤ w + 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  refine (Finset.card_le_card (t := Finset.Icc (A.min' hA) (A.min' hA + w)) fun j hj => ?_).trans
    (by simp only [Nat.card_Icc]; omega)
  exact Finset.mem_Icc.2 ⟨A.min'_le j hj, h _ (A.min'_mem hA) j hj⟩

theorem pts_congr {i : Fin n} {T : Set ℝ} (h : ∀ k, k ≠ i → Z k = Z' k) (h1 : Z i ∉ T)
    (h2 : Z' i ∉ T) : pts Y Z ∩ T = pts Y Z' ∩ T := by
  have key : ∀ {Z Z' : Fin n → ℝ}, (∀ k, k ≠ i → Z k = Z' k) → Z i ∉ T →
      pts Y Z ∩ T ⊆ pts Y Z' ∩ T := by
    rintro Z Z' h h1 x ⟨⟨⟨k, rfl⟩, h3⟩, h4⟩
    have hk : k ≠ i := fun hk => h1 (hk ▸ h4)
    exact ⟨⟨⟨k, (h k hk).symm⟩, h3⟩, h4⟩
  exact (key h h1).antisymm (key (fun k hk => (h k hk).symm) h2)

theorem num_congr {i : Fin n} {I T : Set ℝ} (hI : I ⊆ T) (h : ∀ k, k ≠ i → Z k = Z' k)
    (h1 : Z i ∉ T) (h2 : Z' i ∉ T) : num (pts Y Z) I = num (pts Y Z') I := by
  rw [num, num, ← inter_eq_right.2 hI, ← inter_assoc, ← inter_assoc, pts_congr h h1 h2]

/-- The points in the stretch `j`, seen from its left end. -/
def row (Y : ℝ) (L : ℕ) (Z : Fin n → ℝ) (j : ℕ) : Set ℝ := seen (pts Y Z) ((j * L : ℕ) : ℝ) L

theorem row_congr {i : Fin n} {L j : ℕ} (h : ∀ k, k ≠ i → Z k = Z' k) (h1 : Z i ∉ stretch L j)
    (h2 : Z' i ∉ stretch L j) : row Y L Z j = row Y L Z' j := by
  rw [row, row, seen, seen]
  exact congrArg _ (pts_congr h h1 h2)

open Classical in
theorem stretch_card {L : ℕ} (A : Finset ℕ) (x : ℝ) :
    (A.filter fun j => x ∈ stretch L j).card ≤ 1 := by
  refine Finset.card_le_one.2 fun i hi j hj => ?_
  have h1 := (Finset.mem_filter.1 hi).2
  have h2 := (Finset.mem_filter.1 hj).2
  have key : ∀ i j : ℕ, x ∈ stretch L i → x ∈ stretch L j → i ≤ j := fun i j h1 h2 => by
    by_contra h
    have h3 : (((j + 1) * L : ℕ) : ℝ) ≤ ((i * L : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right L (by omega)
    rw [add_mul, one_mul, Nat.cast_add] at h3
    linarith [h1.1, h2.2]
  exact le_antisymm (key i j h1 h2) (key j i h2 h1)

/-- A sum over the stretches. -/
theorem lip_rows {L : ℕ} (A : Finset ℕ) {F : ℕ → Set ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hF : ∀ j x, 0 ≤ F j x ∧ F j x ≤ b) :
    Lip (2 * b) (fun Z : Fin n → ℝ => ∑ j ∈ A, F j (row Y L Z j)) ∧
      Lip (2 * b) fun Z : Fin n → ℝ => -∑ j ∈ A, F j (row Y L Z j) := by
  have h := lip_sum (n := n) A (g := fun j Z => F j (row Y L Z j)) (c := 1)
    (fun j _ Z => hF j _) hb (stretch L) (stretch_card A) fun j _ i Z Z' h h1 h2 => by
      simp only [row_congr h h1 h2]
  simpa using h

/-! ### Guards up to a distance -/

/-- The guards of the site `b` from the distance `s` on, up to the distance `R`. -/
def GuardsTo (Ξ : Set ℝ) (G s R b : ℕ) : Prop := ∀ m : ℕ, s ≤ m → m < R →
  (num Ξ (Ioc (b - m - 1) b) : ℝ) ≤ 3 / 2 * m + 20 ∧
  (num Ξ (Ioc (b + 2 * G + 1) (b + 2 * G + 1 + m + 1)) : ℝ) ≤ 20 + 2 * m

/-- `Watch` with guards up to the distance `R`. -/
def WatchTo (G H K W q R : ℕ) (Ξ : Set ℝ) (a : ℕ) : Prop :=
  (∀ b ∈ Finset.Icc a (a + q * q * W), GuardsTo Ξ G (q * W) R b) ∧
    ∀ b ∈ (nearLeft K q ∪ nearRight K q).image fun t => a + (t * W + H), GuardsTo Ξ G H R b

variable {G H K W q R a : ℕ} {Ξ : Set ℝ}

theorem GuardsTo.all {s b : ℕ} (h : GuardsTo Ξ G s R b) (h' : GuardsAt Ξ G R b) :
    GuardsAt Ξ G s b := fun m hm => by
  rcases lt_or_ge m R with h1 | h1
  exacts [h m hm h1, h' m h1]

/-- The sites near the ends are in the stretch. -/
theorem site_mem (h : Shape' G H K W q) {b : ℕ}
    (hb : b ∈ (nearLeft K q ∪ nearRight K q).image fun t => a + (t * W + H)) :
    b ∈ Finset.Icc a (a + q * q * W) := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨s1, s2, s3, s4⟩ := h.sizes
  have h1 : t + 1 ≤ q * q := by
    rcases Finset.mem_union.1 ht with ht | ht
    · have := (Finset.mem_Ico.1 ht).2; omega
    · have := (Finset.mem_Ico.1 ht).2
      have := h.room
      omega
  have h2 := Nat.mul_le_mul_right W h1
  rw [add_mul, one_mul] at h2
  have h3 := h.window
  exact Finset.mem_Icc.2 ⟨by omega, by omega⟩

theorem WatchTo.all (hs : Shape' G H K W q) (h : WatchTo G H K W q R Ξ a)
    (h' : ∀ b ∈ Finset.Icc a (a + q * q * W), GuardsAt Ξ G R b) : Watch G H K W q Ξ a :=
  ⟨fun b hb => (h.1 b hb).all (h' b hb), fun b hb => (h.2 b hb).all (h' b (site_mem hs hb))⟩

theorem WatchTo.of (h : Watch G H K W q Ξ a) : WatchTo G H K W q R Ξ a :=
  ⟨fun b hb m hm _ => h.1 b hb m hm, fun b hb m hm _ => h.2 b hb m hm⟩

/-- The places that matter for the guards of the stretch that starts at `a`. -/
def zone (G L R a : ℕ) : Set ℝ := Ioc ((a : ℝ) - R - 1) (a + L + 2 * G + 1 + R + 1)

theorem guards_congr {i : Fin n} {L s b : ℕ} (hb : b ∈ Finset.Icc a (a + L))
    (h : ∀ k, k ≠ i → Z k = Z' k) (h1 : Z i ∉ zone G L R a) (h2 : Z' i ∉ zone G L R a) :
    GuardsTo (pts Y Z) G s R b ↔ GuardsTo (pts Y Z') G s R b := by
  obtain ⟨b1, b2⟩ := Finset.mem_Icc.1 hb
  have b1' : (a : ℝ) ≤ b := by exact_mod_cast b1
  have b2' : (b : ℝ) ≤ a + L := by exact_mod_cast b2
  refine forall_congr' fun m => forall_congr' fun _ => forall_congr' fun hm => ?_
  have hm' : (m : ℝ) + 1 ≤ R := by exact_mod_cast hm
  have hG := G.cast_nonneg (α := ℝ)
  have hR := R.cast_nonneg (α := ℝ)
  have hm0 := m.cast_nonneg (α := ℝ)
  rw [num_congr (Ioc_subset_Ioc (by linarith) (by linarith)) h h1 h2,
    num_congr (I := Ioc ((b : ℝ) + 2 * G + 1) _) (Ioc_subset_Ioc (by linarith) (by linarith)) h h1 h2]

theorem watch_congr {i : Fin n} (hs : Shape' G H K W q) (h : ∀ k, k ≠ i → Z k = Z' k)
    (h1 : Z i ∉ zone G (q * q * W) R a) (h2 : Z' i ∉ zone G (q * q * W) R a) :
    WatchTo G H K W q R (pts Y Z) a ↔ WatchTo G H K W q R (pts Y Z') a := by
  refine and_congr (forall₂_congr fun b hb => guards_congr hb h h1 h2)
    (forall₂_congr fun b hb => guards_congr (site_mem hs hb) h h1 h2)

open Classical in
theorem zone_card {L : ℕ} (hL : 0 < L) (A : Finset ℕ) (x : ℝ) :
    (A.filter fun j => x ∈ zone G L R (j * L)).card ≤ 2 * R + 2 * G + 5 := by
  refine card_close (w := 2 * R + 2 * G + 4) fun i hi j hj => ?_
  have h1 := (Finset.mem_filter.1 hi).2
  have h2 := (Finset.mem_filter.1 hj).2
  by_contra h
  have h3 : i * L + L + (2 * R + 2 * G + 4) ≤ j * L := by
    have h4 : i + 1 + (2 * R + 2 * G + 4) ≤ j := by omega
    have h5 := Nat.mul_le_mul_right L h4
    have h6 := Nat.le_mul_of_pos_right (2 * R + 2 * G + 4) hL
    rw [add_mul, add_mul, one_mul] at h5
    omega
  have h4 : ((i * L : ℕ) : ℝ) + L + (2 * R + 2 * G + 4) ≤ ((j * L : ℕ) : ℝ) := by exact_mod_cast h3
  linarith [h1.2, h2.1]

open Classical in
/-- The number of stretches without guards. -/
theorem lip_watch (hs : Shape' G H K W q) (hL : 0 < q * q * W) (A : Finset ℕ) :
    Lip (2 * (2 * R + 2 * G + 5 : ℕ)) fun Z : Fin n → ℝ =>
      ((A.filter fun j => ¬WatchTo G H K W q R (pts Y Z) (j * (q * q * W))).card : ℝ) := by
  have h := (lip_sum (n := n) A
    (g := fun j Z => if ¬WatchTo G H K W q R (pts Y Z) (j * (q * q * W)) then 1 else 0) (b := 1)
    (c := 2 * R + 2 * G + 5) (fun j _ Z => by split_ifs <;> simp) zero_le_one
    (fun j => zone G (q * q * W) R (j * (q * q * W))) (zone_card hL A) fun j _ i Z Z' h h1 h2 => by
      simp only [watch_congr hs h h1 h2]).1
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

end TameBins.Sure
