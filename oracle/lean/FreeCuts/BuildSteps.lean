module

public import Mathlib

/-!
# The choice of the notches

An infinite sequence of steps. In step `k` a sample size `n k` is chosen first, large enough for
the flats that are left. Then one short notch is cut into one flat, away from the finitely many
places that matter for `n 0, …, n k`.
-/

open Set Filter
noncomputable section
@[expose] public section
namespace FreeCuts

/-- What is known after some steps: the flats, the notches so far, the places to avoid, and a
bound for the lengths of later notches. -/
structure Plan where
  flats : Finset (ℝ × ℝ)
  notches : Finset (ℝ × ℝ)
  avoid : Finset ℝ
  small : ℝ

/-- The places `α + (i/c)(β-α)`, `0 ≤ i ≤ c ≤ n`, in a flat `[α,β]`. -/
def places (n : ℕ) (I : ℝ × ℝ) : Finset ℝ :=
  (Finset.Icc 1 n).biUnion fun c => (Finset.range (c+1)).image fun i : ℕ =>
    I.1 + (i : ℝ) / c * (I.2 - I.1)

/-- The places to avoid once the sample size `n` is chosen. -/
def Plan.avoid' (S : Plan) (n : ℕ) : Finset ℝ := S.avoid ∪ S.flats.biUnion (places n)

/-- The bound for later notches once the sample size `n` is chosen. -/
def Plan.small' (S : Plan) (n : ℕ) : ℝ := min S.small (1 / (4 * (n : ℝ) ^ 2))

/-- Cut the notch `J` into the flat `I`. -/
def Plan.next (S : Plan) (n : ℕ) (I J : ℝ × ℝ) : Plan where
  flats := insert (I.1, J.1) (insert (J.2, I.2) (S.flats.erase I))
  notches := insert J S.notches
  avoid := S.avoid' n
  small := S.small' n

/-- The interval `(x,y)` meets a notch. -/
def Plan.Hit (S : Plan) (x y : ℝ) : Prop := ∃ J ∈ S.notches, (Ioo x y ∩ Icc J.1 J.2).Nonempty

/-- What holds after every step. -/
structure Plan.Ok (S : Plan) : Prop where
  small_pos : 0 < S.small
  small_le : S.small ≤ 1
  nonempty : S.flats.Nonempty
  flat : ∀ I ∈ S.flats, 0 ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ 1
  apart : ∀ I ∈ S.flats, ∀ I' ∈ S.flats, I = I' ∨ I.2 ≤ I'.1 ∨ I'.2 ≤ I.1
  notch : ∀ J ∈ S.notches, 0 < J.1 ∧ J.1 < J.2 ∧ J.2 < 1
  notch_flat : ∀ J ∈ S.notches, ∀ I ∈ S.flats, J.2 ≤ I.1 ∨ I.2 ≤ J.1
  left : ∀ I ∈ S.flats, I.1 = 0 ∨ ∃ J ∈ S.notches, J.2 = I.1
  right : ∀ I ∈ S.flats, I.2 = 1 ∨ ∃ J ∈ S.notches, J.1 = I.2
  cover : ∀ x y, 0 ≤ x → x < y → y ≤ 1 → S.Hit x y ∨ ∃ I ∈ S.flats, I.1 ≤ x ∧ y ≤ I.2
  total : ∑ I ∈ S.flats, (I.2 - I.1) + ∑ J ∈ S.notches, (J.2 - J.1) = 1

/-- Step `k`: the sample size `n`, the flat `I` that is cut, and the notch `J`. The interval `B` is
hit by a notch after the step. -/
structure Step (P : Plan → ℕ → ℕ → Prop) (k : ℕ) (B : ℝ × ℝ) (S : Plan) (n : ℕ) (I J : ℝ × ℝ) :
    Prop where
  size : k + 1 ≤ n
  large : P S k n
  flat : I ∈ S.flats
  inside : I.1 < J.1 ∧ J.1 < J.2 ∧ J.2 < I.2
  short : ∀ d ∈ S.avoid' n, ∀ y ∈ Icc J.1 J.2,
    J.2 - J.1 ≤ S.small' n / 2 ^ (k + 2) * (y - d) ^ 2
  hit : 0 ≤ B.1 → B.1 < B.2 → B.2 ≤ 1 → (S.next n I J).Hit B.1 B.2

variable {P : Plan → ℕ → ℕ → Prop} {S : Plan} {k n : ℕ} {B I J : ℝ × ℝ}

/-- At the start there is one flat, the whole interval. -/
def start : Plan := ⟨{(0, 1)}, ∅, ∅, 1⟩

theorem start_ok : start.Ok := by
  refine ⟨one_pos, le_rfl, by simp [start], ?_, ?_, by simp [start], by simp [start], ?_, ?_, ?_, ?_⟩
  · simp [start]
  · simp [start]
  · simp [start]
  · simp [start]
  · intro x y h1 _ h2; right; simpa [start] using ⟨h1, h2⟩
  · simp [start]

theorem small'_pos (h : S.Ok) (hn : 1 ≤ n) : 0 < S.small' n := by
  have := h.small_pos
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Plan.small'; positivity

theorem exists_step (h : S.Ok) (hP : ∀ᶠ n in atTop, P S k n) (B : ℝ × ℝ) :
    ∃ n I J, Step P k B S n I J := by
  obtain ⟨n, hPn, hn⟩ := (hP.and (eventually_ge_atTop (k+1))).exists
  -- an interval in a flat, inside `B` if possible
  obtain ⟨I, hI, a, b, ha, hab, hb, hB⟩ : ∃ I ∈ S.flats, ∃ a b : ℝ, I.1 ≤ a ∧ a < b ∧ b ≤ I.2 ∧
      (0 ≤ B.1 → B.1 < B.2 → B.2 ≤ 1 → S.Hit B.1 B.2 ∨ (B.1 ≤ a ∧ b ≤ B.2)) := by
    by_cases hc : (0 ≤ B.1 ∧ B.1 < B.2 ∧ B.2 ≤ 1) ∧ ¬ S.Hit B.1 B.2
    · obtain ⟨I, hI, h1, h2⟩ := (h.cover _ _ hc.1.1 hc.1.2.1 hc.1.2.2).resolve_left hc.2
      exact ⟨I, hI, B.1, B.2, h1, hc.1.2.1, h2, fun _ _ _ => .inr ⟨le_rfl, le_rfl⟩⟩
    · obtain ⟨I, hI⟩ := h.nonempty
      refine ⟨I, hI, I.1, I.2, le_rfl, (h.flat I hI).2.1, le_rfl, fun h1 h2 h3 => .inl ?_⟩
      by_contra h4; exact hc ⟨⟨h1, h2, h3⟩, h4⟩
  let D : Finset ℝ := insert a (insert b (S.avoid' n))
  obtain ⟨y, hy, hyD⟩ := (Ioo_infinite hab).exists_notMem_finset D
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 D.finite_toSet.isClosed.isOpen_compl y
    (by simpa using hyD)
  have hfar : ∀ d ∈ D, r ≤ |y - d| := fun d hd => by
    by_contra hc
    exact hball (show d ∈ Metric.ball y r by
      rw [Metric.mem_ball, dist_comm, Real.dist_eq]; exact not_le.1 hc) hd
  have hs := small'_pos h (Nat.succ_le_iff.2 (by omega) : 1 ≤ n)
  let ε := min (r / 2) (S.small' n / 2 ^ (k + 2) * (r / 2) ^ 2)
  have hε : 0 < ε := by positivity
  have hεr : ε ≤ r / 2 := min_le_left _ _
  have hra := hfar a (by simp [D])
  have hrb := hfar b (by simp [D])
  rw [abs_of_pos (sub_pos.2 hy.1)] at hra
  rw [abs_of_neg (sub_neg.2 hy.2)] at hrb
  refine ⟨n, I, (y, y + ε), hn, hPn, hI, ⟨ha.trans_lt hy.1, by simp [hε], ?_⟩, ?_, ?_⟩
  · simp only; linarith
  · intro d hd z hz
    have h1 := hfar d (by simp [D, hd])
    have h2 : r / 2 ≤ |z - d| := by
      have h3 : |z - y| ≤ ε := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
      have h4 := abs_sub_abs_le_abs_sub (y - d) (y - z)
      rw [show y - d - (y - z) = z - d by ring, abs_sub_comm y z] at h4
      linarith
    calc (y + ε) - y = ε := by ring
      _ ≤ S.small' n / 2 ^ (k + 2) * (r / 2) ^ 2 := min_le_right _ _
      _ ≤ S.small' n / 2 ^ (k + 2) * (z - d) ^ 2 := by
        rw [← sq_abs (z - d)]; gcongr
  · intro h1 h2 h3
    rcases hB h1 h2 h3 with ⟨J, hJ, h4⟩ | ⟨h4, h5⟩
    · exact ⟨J, by simp [Plan.next, hJ], h4⟩
    · exact ⟨(y, y + ε), by simp [Plan.next], y, ⟨h4.trans_lt hy.1, hy.2.trans_le h5⟩, le_rfl,
        by simp [hε.le]⟩

theorem Step.ok (h : S.Ok) (st : Step P k B S n I J) : (S.next n I J).Ok := by
  obtain ⟨i1, i2, i3⟩ := st.inside
  obtain ⟨f1, f2, f3⟩ := h.flat I st.flat
  have old : ∀ I' ∈ S.flats.erase I, I'.2 ≤ I.1 ∨ I.2 ≤ I'.1 := fun I' h' => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 h'
    exact ((h.apart I' h2 I st.flat).resolve_left h1)
  have hn : 1 ≤ n := by have := st.size; omega
  refine ⟨small'_pos h hn, (min_le_left _ _).trans h.small_le, by simp [Plan.next], ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro K hK
    simp only [Plan.next, Finset.mem_insert] at hK
    rcases hK with rfl | rfl | hK
    · exact ⟨f1, i1, by simp only; linarith⟩
    · exact ⟨by simp only; linarith, i3, f3⟩
    · exact h.flat K (Finset.mem_of_mem_erase hK)
  · intro K hK K' hK'
    simp only [Plan.next, Finset.mem_insert] at hK hK'
    rcases hK with rfl | rfl | hK <;> rcases hK' with rfl | rfl | hK'
    · exact .inl rfl
    · right; left; exact i2.le
    · rcases old K' hK' with h1 | h1
      · right; right; exact h1
      · right; left; exact (i2.le.trans i3.le).trans h1
    · right; right; exact i2.le
    · exact .inl rfl
    · rcases old K' hK' with h1 | h1
      · right; right; exact h1.trans (i1.le.trans i2.le)
      · right; left; exact h1
    · rcases old K hK with h1 | h1
      · right; left; exact h1
      · right; right; exact (i2.le.trans i3.le).trans h1
    · rcases old K hK with h1 | h1
      · right; left; exact h1.trans (i1.le.trans i2.le)
      · right; right; exact h1
    · exact h.apart K (Finset.mem_of_mem_erase hK) K' (Finset.mem_of_mem_erase hK')
  · intro K hK
    simp only [Plan.next, Finset.mem_insert] at hK
    rcases hK with rfl | hK
    · exact ⟨f1.trans_lt i1, i2, i3.trans_le f3⟩
    · exact h.notch K hK
  · intro K hK K' hK'
    simp only [Plan.next, Finset.mem_insert] at hK hK'
    rcases hK with rfl | hK
    · rcases hK' with rfl | rfl | hK'
      · right; exact le_rfl
      · left; exact le_rfl
      · rcases old K' hK' with h1 | h1
        · right; exact h1.trans i1.le
        · left; exact i3.le.trans h1
    · rcases hK' with rfl | rfl | hK'
      · rcases h.notch_flat K hK I st.flat with h1 | h1
        · left; exact h1
        · right; exact (i2.le.trans i3.le).trans h1
      · rcases h.notch_flat K hK I st.flat with h1 | h1
        · left; exact h1.trans (i1.le.trans i2.le)
        · right; exact h1
      · exact h.notch_flat K hK K' (Finset.mem_of_mem_erase hK')
  · intro K hK
    simp only [Plan.next, Finset.mem_insert] at hK ⊢
    rcases hK with rfl | rfl | hK
    · rcases h.left I st.flat with h1 | ⟨J', h1, h2⟩
      · exact .inl h1
      · exact .inr ⟨J', .inr h1, h2⟩
    · exact .inr ⟨J, .inl rfl, rfl⟩
    · rcases h.left K (Finset.mem_of_mem_erase hK) with h1 | ⟨J', h1, h2⟩
      · exact .inl h1
      · exact .inr ⟨J', .inr h1, h2⟩
  · intro K hK
    simp only [Plan.next, Finset.mem_insert] at hK ⊢
    rcases hK with rfl | rfl | hK
    · exact .inr ⟨J, .inl rfl, rfl⟩
    · rcases h.right I st.flat with h1 | ⟨J', h1, h2⟩
      · exact .inl h1
      · exact .inr ⟨J', .inr h1, h2⟩
    · rcases h.right K (Finset.mem_of_mem_erase hK) with h1 | ⟨J', h1, h2⟩
      · exact .inl h1
      · exact .inr ⟨J', .inr h1, h2⟩
  · intro x y hx hxy hy
    rcases h.cover x y hx hxy hy with ⟨J', h1, h2⟩ | ⟨K, h1, h2, h3⟩
    · exact .inl ⟨J', by simp [Plan.next, h1], h2⟩
    · by_cases hK : K = I
      · subst hK
        rcases le_or_gt y J.1 with h4 | h4
        · exact .inr ⟨(K.1, J.1), by simp [Plan.next], h2, h4⟩
        rcases le_or_gt J.2 x with h5 | h5
        · exact .inr ⟨(J.2, K.2), by simp [Plan.next], h5, h3⟩
        · left
          refine ⟨J, by simp [Plan.next], ?_⟩
          rcases le_or_gt J.1 x with h6 | h6
          · obtain ⟨z, hz⟩ := exists_between (lt_min hxy h5)
            have := lt_min_iff.1 hz.2
            exact ⟨z, ⟨hz.1, this.1⟩, h6.trans hz.1.le, this.2.le⟩
          · exact ⟨J.1, ⟨h6, h4⟩, le_rfl, i2.le⟩
      · exact .inr ⟨K, by simp [Plan.next, h1, hK], h2, h3⟩
  · have n1 : (J.2, I.2) ∉ S.flats.erase I := fun h' => by
      have := old _ h'; simp only at this; rcases this with h1 | h1 <;> linarith
    have n2 : (I.1, J.1) ∉ insert (J.2, I.2) (S.flats.erase I) := fun h' => by
      rcases Finset.mem_insert.1 h' with h1 | h1
      · have := congrArg Prod.fst h1; simp only at this; linarith
      · have := old _ h1; simp only at this; rcases this with h1 | h1 <;> linarith
    have n3 : J ∉ S.notches := fun h' => by
      rcases h.notch_flat J h' I st.flat with h1 | h1 <;> linarith
    have := h.total
    rw [← Finset.add_sum_erase _ _ st.flat] at this
    simp only [Plan.next]
    rw [Finset.sum_insert n2, Finset.sum_insert n1, Finset.sum_insert n3]
    simp only; linarith

/-- **All choices.** If `P S k n` holds for all large `n`, there is an infinite sequence of
steps. -/
theorem exists_steps (hP : ∀ S : Plan, S.Ok → ∀ k, ∀ᶠ n in atTop, P S k n) (B : ℕ → ℝ × ℝ) :
    ∃ (S : ℕ → Plan) (n : ℕ → ℕ) (I J : ℕ → ℝ × ℝ), S 0 = start ∧ (∀ k, (S k).Ok) ∧
      (∀ k, Step P k (B k) (S k) (n k) (I k) (J k)) ∧
      ∀ k, S (k+1) = (S k).next (n k) (I k) (J k) := by
  choose! n I J h using fun (k : ℕ) (S : Plan) (hS : S.Ok) => exists_step hS (hP S hS k) (B k)
  let S : ℕ → Plan := fun k => Nat.rec start (fun k S => S.next (n k S) (I k S) (J k S)) k
  have hS : ∀ k, (S k).Ok := fun k => by
    induction k with
    | zero => exact start_ok
    | succ k ih => exact (h k (S k) ih).ok ih
  exact ⟨S, fun k => n k (S k), fun k => I k (S k), fun k => J k (S k), rfl, hS,
    fun k => h k _ (hS k), fun _ => rfl⟩

end FreeCuts
