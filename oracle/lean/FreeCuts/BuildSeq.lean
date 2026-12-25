module

public import FreeCuts.BuildSteps

/-! # Properties of the infinite sequence of notches -/

open Set Filter Topology
noncomputable section
@[expose] public section
namespace FreeCuts

/-- The result of all steps. `B` lists the intervals that have to be hit. -/
structure Steps (P : Plan → ℕ → ℕ → Prop) (B : ℕ → ℝ × ℝ) (S : ℕ → Plan) (n : ℕ → ℕ)
    (I J : ℕ → ℝ × ℝ) : Prop where
  zero : S 0 = start
  ok : ∀ k, (S k).Ok
  step : ∀ k, Step P k (B k) (S k) (n k) (I k) (J k)
  succ : ∀ k, S (k+1) = (S k).next (n k) (I k) (J k)

variable {P : Plan → ℕ → ℕ → Prop} {B : ℕ → ℝ × ℝ} {S : ℕ → Plan} {n : ℕ → ℕ}
  {I J : ℕ → ℝ × ℝ} {j k : ℕ}

namespace Steps

theorem lt (h : Steps P B S n I J) (k : ℕ) : (J k).1 < (J k).2 := (h.step k).inside.2.1

/-- Every later flat lies in an earlier one. -/
theorem nested (h : Steps P B S n I J) (hkj : k ≤ j) : ∀ K ∈ (S j).flats,
    ∃ K' ∈ (S k).flats, K'.1 ≤ K.1 ∧ K.2 ≤ K'.2 := by
  induction j, hkj using Nat.le_induction with
  | base => exact fun K hK => ⟨K, hK, le_rfl, le_rfl⟩
  | succ j _ ih =>
    intro K hK
    rw [h.succ] at hK
    simp only [Plan.next, Finset.mem_insert] at hK
    obtain ⟨i1, i2, i3⟩ := (h.step j).inside
    obtain ⟨K', h1, h2, h3⟩ := ih _ (h.step j).flat
    rcases hK with rfl | rfl | hK
    · exact ⟨K', h1, h2, by simp only; linarith⟩
    · exact ⟨K', h1, by simp only; linarith, h3⟩
    · exact ih K (Finset.mem_of_mem_erase hK)

/-- Every later notch lies in the inside of a flat. -/
theorem inside (h : Steps P B S n I J) (hkj : k ≤ j) :
    ∃ K ∈ (S k).flats, K.1 < (J j).1 ∧ (J j).2 < K.2 := by
  obtain ⟨K, h1, h2, h3⟩ := h.nested hkj _ (h.step j).flat
  obtain ⟨i1, _, i3⟩ := (h.step j).inside
  exact ⟨K, h1, h2.trans_lt i1, i3.trans_le h3⟩

theorem mem_notches (h : Steps P B S n I J) (hjk : j < k) : J j ∈ (S k).notches := by
  induction k, hjk using Nat.le_induction with
  | base => rw [h.succ]; simp [Plan.next]
  | succ k _ ih => rw [h.succ]; simp [Plan.next, ih]

theorem notches (h : Steps P B S n I J) (k : ℕ) :
    ∀ K, K ∈ (S k).notches ↔ ∃ j < k, J j = K := by
  induction k with
  | zero => simp [h.zero, start]
  | succ k ih =>
    intro K
    rw [h.succ]
    simp only [Plan.next, Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨k, k.lt_succ_self, rfl⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | rfl
      · exact .inr ⟨j, h1, rfl⟩
      · exact .inl rfl

/-- Notches are disjoint, with a gap between them. -/
theorem disjoint (h : Steps P B S n I J) (hjk : j ≠ k) : (J j).2 < (J k).1 ∨ (J k).2 < (J j).1 := by
  wlog hlt : j < k generalizing j k
  · exact (this hjk.symm (by omega)).symm
  obtain ⟨i1, _, i3⟩ := (h.step k).inside
  rcases (h.ok k).notch_flat _ (h.mem_notches hlt) _ (h.step k).flat with h1 | h1
  · exact .inl (h1.trans_lt i1)
  · exact .inr (i3.trans_le h1)

theorem range (h : Steps P B S n I J) (k : ℕ) : 0 < (J k).1 ∧ (J k).2 < 1 := by
  have := (h.ok (k+1)).notch _ (h.mem_notches k.lt_succ_self)
  exact ⟨this.1, this.2.2⟩

theorem avoid_mono (h : Steps P B S n I J) (hkj : k ≤ j) :
    (S k).avoid' (n k) ⊆ (S j).avoid' (n j) := by
  induction j, hkj using Nat.le_induction with
  | base => exact subset_rfl
  | succ j _ ih =>
    refine ih.trans fun d hd => ?_
    have : (S (j+1)).avoid = (S j).avoid' (n j) := by rw [h.succ]; rfl
    rw [Plan.avoid', this]; exact Finset.mem_union_left _ hd

theorem small_mono (h : Steps P B S n I J) (hkj : k ≤ j) :
    (S j).small' (n j) ≤ (S k).small' (n k) := by
  induction j, hkj using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine le_trans ?_ ih
    have : (S (j+1)).small = (S j).small' (n j) := by rw [h.succ]; rfl
    rw [← this]; exact min_le_left _ _

theorem size (h : Steps P B S n I J) (k : ℕ) : k + 1 ≤ n k := (h.step k).size

theorem small_le (h : Steps P B S n I J) (k : ℕ) : (S k).small' (n k) ≤ 1 :=
  (min_le_left _ _).trans (h.ok k).small_le

theorem small_pos (h : Steps P B S n I J) (k : ℕ) : 0 < (S k).small' (n k) :=
  small'_pos (h.ok k) (by have := h.size k; omega)

/-- Later notches are short compared with their distance to the places of an earlier stage. -/
theorem short (h : Steps P B S n I J) (hkj : k ≤ j) {K : ℝ × ℝ} (hK : K ∈ (S k).flats) {d y : ℝ}
    (hd : d ∈ places (n k) K) (hy : y ∈ Icc (J j).1 (J j).2) :
    (J j).2 - (J j).1 ≤ 1 / (4 * (n k : ℝ) ^ 2) / 2 ^ (j + 2) * (y - d) ^ 2 := by
  have hd' : d ∈ (S k).avoid' (n k) :=
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨K, hK, hd⟩)
  refine ((h.step j).short d (h.avoid_mono hkj hd') y hy).trans ?_
  have := (h.small_mono hkj).trans (min_le_right (S k).small _)
  gcongr

theorem length_le (h : Steps P B S n I J) (j : ℕ) : (J j).2 - (J j).1 ≤ 1 / 2 ^ (j + 2) := by
  have h0 : (S 0).flats = {(0, 1)} := by rw [h.zero]; rfl
  have hr := h.range j
  have hl := h.lt j
  have hn := h.size 0
  have := h.short (Nat.zero_le j) (K := (0, 1)) (by rw [h0]; simp) (d := 0) (y := (J j).1)
    (by simp only [places, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
        exact ⟨1, ⟨le_rfl, by omega⟩, 0, by omega, by simp⟩) ⟨le_rfl, hl.le⟩
  refine this.trans ?_
  have h1 : (1 : ℝ) ≤ n 0 := by exact_mod_cast (by omega : 1 ≤ n 0)
  have h2 : 1 / (4 * (n 0 : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have h3 : ((J j).1 - 0) ^ 2 ≤ 1 := by rw [sub_zero]; nlinarith
  calc _ ≤ 1 / 2 ^ (j+2) * (1 : ℝ) := by gcongr
    _ = _ := mul_one _

theorem summable (h : Steps P B S n I J) : Summable fun j => (J j).2 - (J j).1 := by
  refine Summable.of_nonneg_of_le (fun j => (sub_pos.2 (h.lt j)).le) h.length_le ?_
  have := (summable_geometric_two).mul_left (1/4 : ℝ)
  refine this.congr fun j => ?_
  rw [pow_add, one_div_pow]; field_simp; norm_num

/-- The flats keep at least half of the interval. -/
theorem half (h : Steps P B S n I J) (k : ℕ) : 1 / 2 ≤ ∑ K ∈ (S k).flats, (K.2 - K.1) := by
  have h1 := (h.ok k).total
  have h2 : ∑ K ∈ (S k).notches, (K.2 - K.1) ≤ ∑ j ∈ Finset.range k, ((J j).2 - (J j).1) := by
    have : (S k).notches ⊆ (Finset.range k).image J := fun K hK => by
      obtain ⟨j, hj, rfl⟩ := (h.notches k K).1 hK
      exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hj)
    refine (Finset.sum_le_sum_of_subset_of_nonneg this fun K hK _ => ?_).trans
      (Finset.sum_image_le_of_nonneg fun K hK => ?_)
    all_goals
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hK
      exact (sub_pos.2 (h.lt j)).le
  have h3 : ∀ k : ℕ, ∑ j ∈ Finset.range k, (1 : ℝ) / 2 ^ (j+2) ≤ 1/2 - 1/2^(k+1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have e1 : (1:ℝ) / 2^(k+1) = 2 * (1 / 2^(k+2)) := by rw [pow_succ 2 (k+1)]; field_simp
      have e2 : (1:ℝ) / 2^(k+1+1) = 1 / 2^(k+2) := rfl
      linarith
  have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range k) => h.length_le j
  have h5 := h3 k
  have : (0:ℝ) < 1/2^(k+1) := by positivity
  linarith

/-- If the list `B` contains all rational intervals, every interval meets a notch. -/
theorem dense (h : Steps P B S n I J) (hB : ∀ p q : ℚ, ∃ k, B k = ((p : ℝ), (q : ℝ))) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) : ∃ j, (Ioo x y ∩ Icc (J j).1 (J j).2).Nonempty := by
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hxy
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
  obtain ⟨k, hk⟩ := hB p q
  have hh := (h.step k).hit
  rw [hk] at hh
  obtain ⟨K, hK, z, hz1, hz2⟩ := hh (hx.trans hp1.le) hq1 (hq2.le.trans hy)
  rw [← h.succ] at hK
  obtain ⟨j, _, rfl⟩ := (h.notches _ _).1 hK
  exact ⟨j, z, ⟨hp1.trans hz1.1, hz1.2.trans hq2⟩, hz2⟩

/-- The flats become short. -/
theorem flats_short (h : Steps P B S n I J) (hB : ∀ p q : ℚ, ∃ k, B k = ((p : ℝ), (q : ℝ)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ K ∈ (S k).flats, K.2 - K.1 ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNε : 2 / N < ε := by rw [div_lt_iff₀ hN0]; rw [div_lt_iff₀ hε] at hN; linarith
  have h1 : ∀ i ∈ Finset.range N, ∃ j, (Ioo ((i:ℝ)/N) (((i:ℝ)+1)/N) ∩
      Icc (J j).1 (J j).2).Nonempty := fun i hi => by
    have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hi
    exact h.dense hB (by positivity) (by gcongr; linarith) (by rw [div_le_one hN0]; exact hi')
  choose! m hm using h1
  filter_upwards [eventually_gt_atTop ((Finset.range N).sup m)] with k hk K hK
  by_contra hc
  rw [not_le] at hc
  obtain ⟨f1, f2, f3⟩ := (h.ok k).flat K hK
  -- a cell inside the flat
  let i := ⌈K.1 * N⌉₊
  have i1 : K.1 * N ≤ i := Nat.le_ceil _
  have i2 : (i : ℝ) < K.1 * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have i3 : K.1 ≤ (i:ℝ)/N := by rw [le_div_iff₀ hN0]; exact i1
  have i4 : ((i:ℝ)+1)/N < K.2 := by
    rw [div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hN0] at hNε
    nlinarith
  have i5 : i < N := by
    have : ((i:ℝ)+1)/N < 1 := i4.trans_le f3
    rw [div_lt_one hN0] at this
    exact_mod_cast (by linarith : (i:ℝ) < N)
  obtain ⟨z, hz1, hz2⟩ := hm i (Finset.mem_range.2 i5)
  have hj : m i < k := (Finset.le_sup (f := m) (Finset.mem_range.2 i5)).trans_lt hk
  rcases (h.ok k).notch_flat _ (h.mem_notches hj) K hK with h2 | h2
  · linarith [hz2.2, hz1.1]
  · linarith [hz2.1, hz1.2]

end Steps

/-- Such a sequence of steps exists, and every interval meets a notch. -/
theorem exists_seq (hP : ∀ S : Plan, S.Ok → ∀ k, ∀ᶠ n in atTop, P S k n) :
    ∃ B S n I J, Steps P B S n I J ∧ ∀ p q : ℚ, ∃ k, B k = ((p : ℝ), (q : ℝ)) := by
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ)
  let B : ℕ → ℝ × ℝ := fun k => ((e k).1, (e k).2)
  obtain ⟨S, n, I, J, h0, h1, h2, h3⟩ := exists_steps hP B
  exact ⟨B, S, n, I, J, ⟨h0, h1, h2, h3⟩, fun p q => by
    obtain ⟨k, hk⟩ := he (p, q); exact ⟨k, by simp [B, hk]⟩⟩

end FreeCuts
