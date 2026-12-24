module

public import FreeCuts.Excess

/-!
# Optimal histograms for a density that wiggles with period 1/n

Let `f = 1 + g` on [0,1], where `g` has period `1/n`, mean zero, and `|g| ≤ κ < 1/2`. The function 1
is the only optimal histogram. So the optimal partitions are those with all knots `(t, i)` on the
diagonal `t = i/n`.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {κ : ℝ} {p q : Knot} {s : List Knot}

/-- `f` is a density on [0,1] that wiggles around 1 with period `1/n` and amplitude at most `κ`:
`f = 1 + g` on [0,1], where `g` has period `1/n`, mean zero over a period, and `|g| ≤ κ`. -/
structure IsWiggle (f : ℝ → ℝ) (n : ℕ) (κ : ℝ) : Prop where
  density : IsDensity f
  wiggle : ∃ g : ℝ → ℝ, Function.Periodic g (1 / n) ∧ ∫ x in (0 : ℝ)..1 / n, g x = 0 ∧
    (∀ x, |g x| ≤ κ) ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = 1 + g x

/-- The wiggles cancel over whole periods, so the mass of a bin differs from its length by at most
`κ` times the step of the deviation. -/
theorem IsWiggle.abs_integral_le (hn : 0 < n) (hf : IsWiggle f n κ) (h0 : 0 ≤ p.1)
    (h : p.1 < q.1) (h1 : q.1 ≤ 1) :
    |(∫ x in p.1..q.1, f x) - (q.1 - p.1)| ≤ κ * |dev n q - dev n p| := by
  obtain ⟨g, hg, h2, h3, h4⟩ := hf.wiggle
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hT : (0 : ℝ) < 1 / n := by positivity
  have i0 : IntervalIntegrable g volume 0 (0 + 1 / n) := by
    have hle : (1 : ℝ) / n ≤ 1 := by
      rw [div_le_one n0]; exact_mod_cast hn
    have : IntervalIntegrable (fun x => f x - 1) volume 0 (0 + 1 / n) :=
      hf.density.integrable.intervalIntegrable.sub intervalIntegrable_const
    refine this.congr fun x hx => ?_
    rw [zero_add, uIoc_of_le hT.le] at hx
    simp only [h4 x ⟨hx.1.le, hx.2.trans hle⟩]; ring
  have hi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable hT.ne' i0 a b
  have e1 : (∫ x in p.1..q.1, f x) - (q.1 - p.1) = ∫ x in p.1..q.1, g x := by
    have : ∫ x in p.1..q.1, f x = ∫ x in p.1..q.1, (1 + g x) := by
      refine intervalIntegral.integral_congr fun x hx => h4 x ?_
      rw [uIcc_of_le h.le] at hx; exact ⟨h0.trans hx.1, hx.2.trans h1⟩
    rw [this, intervalIntegral.integral_add intervalIntegrable_const (hi _ _)]
    simp
  set k : ℤ := (q.2 : ℤ) - p.2 with hk
  have e2 : ∫ x in p.1..p.1 + k • (1 / (n : ℝ)), g x = 0 := by
    rw [hg.intervalIntegral_add_zsmul_eq k p.1 hi, hg.intervalIntegral_add_eq p.1 0,
      zero_add, h2, smul_zero]
  have e3 : ∫ x in p.1..q.1, g x = ∫ x in p.1 + k • (1 / (n : ℝ))..q.1, g x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _), e2, zero_add]
  rw [e1, e3]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := p.1 + k • (1 / (n : ℝ)))
    (b := q.1) (f := g) (C := κ) fun x _ => by simpa using h3 x
  rw [Real.norm_eq_abs] at this
  refine this.trans_eq ?_
  rw [← abs_neg (q.1 - _)]
  congr 2
  simp only [dev, hk, zsmul_eq_mul]; push_cast; ring

/-- A bin costs at least `(1-2κ) (Δdev)²/h` more than the function 1. -/
theorem IsWiggle.le_binExcess (hn : 0 < n) (hf : IsWiggle f n κ) (h0 : 0 ≤ p.1)
    (h : p.1 < q.1) (h1 : q.1 ≤ 1) :
    (1 - 2 * κ) * (dev n q - dev n p) ^ 2 / (q.1 - p.1) ≤ binExcess f n p q := by
  have := hf.abs_integral_le hn h0 h h1
  have hh : 0 < q.1 - p.1 := sub_pos.2 h
  unfold binExcess
  gcongr
  have h2 := (le_abs_self _).trans ((abs_mul (dev n q - dev n p)
    ((∫ x in p.1..q.1, f x) - (q.1 - p.1))).trans_le
      (mul_le_mul_of_nonneg_left this (abs_nonneg _)))
  have h3 : |dev n q - dev n p| * (κ * |dev n q - dev n p|) = κ * (dev n q - dev n p) ^ 2 := by
    rw [← sq_abs (dev n q - dev n p)]; ring
  rw [h3] at h2; linarith

theorem IsWiggle.excess_nonneg (hn : 0 < n) (hκ : κ < 1 / 2) (hf : IsWiggle f n κ)
    (s : List Knot) (p : Knot) (hs : (p :: s).IsChain fun p q => p.1 < q.1 ∧ p.2 ≤ q.2)
    (h01 : ∀ q ∈ p :: s, q.1 ∈ Icc (0 : ℝ) 1) :
    0 ≤ excess f n (p :: s) ∧
      (excess f n (p :: s) ≤ 0 → ∀ q ∈ p :: s, dev n q = dev n p) := by
  induction s generalizing p with
  | nil => simp [excess]
  | cons q s ih =>
    rw [List.isChain_cons_cons] at hs
    obtain ⟨i1, i2⟩ := ih q hs.2 fun r hr => h01 r (List.mem_cons_of_mem _ hr)
    have hb := hf.le_binExcess hn (h01 p (by simp)).1 hs.1.1 (h01 q (by simp)).2
    have hh : 0 < q.1 - p.1 := sub_pos.2 hs.1.1
    have hk : 0 < 1 - 2 * κ := by linarith
    have h3 : 0 ≤ (1 - 2 * κ) * (dev n q - dev n p) ^ 2 / (q.1 - p.1) := by positivity
    rw [excess]
    refine ⟨by linarith, fun h r hr => ?_⟩
    have h4 : (1 - 2 * κ) * (dev n q - dev n p) ^ 2 / (q.1 - p.1) = 0 := by linarith
    have h5 : dev n q = dev n p := by
      rw [div_eq_zero_iff, mul_eq_zero, or_iff_left hh.ne', or_iff_right hk.ne'] at h4
      exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h4)
    rcases List.mem_cons.1 hr with rfl | hr
    · rfl
    · exact (i2 (by linarith) r hr).trans h5

theorem excess_eq_zero (s : List Knot) (h : ∀ p ∈ s, dev n p = 0) : excess f n s = 0 := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    cases s with
    | nil => rfl
    | cons q s =>
      rw [excess, ih fun r hr => h r (List.mem_cons_of_mem _ hr), binExcess, h p (by simp),
        h q (by simp)]
      simp

theorem IsPartition.place_mem (h : IsPartition X s) : ∀ p ∈ s, p.1 ∈ Icc (0 : ℝ) 1 := by
  have hc : s.IsChain fun p q => p.1 < q.1 := h.chain.imp fun _ _ h => h.1
  have : IsTrans Knot fun p q => p.1 < q.1 := ⟨fun _ _ _ h1 h2 => lt_trans h1 h2⟩
  have hp := List.isChain_iff_pairwise.1 hc
  intro p hp'
  constructor
  · obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.first
    rcases List.mem_cons.1 hp' with rfl | h2
    · simp
    · exact ((List.pairwise_cons.1 hp).1 p h2).le
  · obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.1 h.last
    rcases List.mem_append.1 hp' with h2 | h2
    · exact ((List.pairwise_append.1 hp).2.2 p h2 (1, n) (by simp)).le
    · simp at h2; simp [h2]

/-- The histogram 1, as one bin. -/
theorem isPartition_one (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1) :
    IsPartition X [((0 : ℝ), 0), ((1 : ℝ), n)] := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp [below, fun i => (hX i).1.le]
  · simp [below, upto, fun i => (hX i).2.le, Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin n)]

/-- **The optimal partitions** are those with all knots on the diagonal. -/
theorem IsWiggle.isOptimal_iff (hn : 0 < n) (hκ : κ < 1 / 2) (hf : IsWiggle f n κ)
    (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1) :
    IsOptimal f X s ↔ IsPartition X s ∧ ∀ p ∈ s, dev n p = 0 := by
  have key : ∀ s, IsPartition X s → 0 ≤ excess f n s ∧
      (excess f n s ≤ 0 → ∀ p ∈ s, dev n p = 0) := by
    intro s hs
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hs.first
    have := hf.excess_nonneg hn hκ t _ hs.chain hs.place_mem
    simpa [dev] using this
  constructor
  · intro h
    refine ⟨h.1, (key s h.1).2 ?_⟩
    have h1 := h.2 _ (isPartition_one hX)
    rw [h.1.loss_eq hn hf.density, (isPartition_one hX).loss_eq hn hf.density,
      excess_eq_zero [((0 : ℝ), 0), ((1 : ℝ), n)] (by
        have : (n : ℝ) ≠ 0 := by positivity
        simp [dev, this])] at h1
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun s' hs' => ?_⟩
    rw [h1.loss_eq hn hf.density, hs'.loss_eq hn hf.density, excess_eq_zero s h2]
    linarith [(key s' hs').1]

/-! ## Counting the bins -/

theorem bins_eq_length (s : List Knot) (p : Knot)
    (h : (p :: s).IsChain fun p q => p.2 < q.2) : bins (p :: s) = s.length := by
  induction s generalizing p with
  | nil => rfl
  | cons q s ih =>
    rw [List.isChain_cons_cons] at h
    rw [bins, ih q h.2, ite_eq_left h.1, List.length_cons]; omega

/-- A partition of a nonempty sample has an occupied bin. -/
theorem IsPartition.one_le_bins (hn : 0 < n) (h : IsPartition X s) : 1 ≤ bins s := by
  by_contra h0
  have key : ∀ (s : List Knot) (p : Knot), (p :: s).IsChain (fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) →
      bins (p :: s) = 0 → ((p :: s).getLast (by simp)).2 = p.2 := by
    intro s
    induction s with
    | nil => simp
    | cons q s ih =>
      intro p hc hb
      rw [List.isChain_cons_cons] at hc
      rw [bins] at hb
      have h1 : ¬ p.2 < q.2 := fun h => by rw [ite_eq_left h] at hb; omega
      rw [List.getLast_cons (by simp : q :: s ≠ []), ih q hc.2 (by omega)]
      have := hc.1.2; omega
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.first
  have h1 := key t _ h.chain (by omega)
  have h2 := h.last
  rw [List.getLast?_eq_some_getLast (by simp), Option.some_inj] at h2
  rw [h2] at h1; simp at h1; omega

/-- The numbers `0 < i < n` for which exactly `i` observations are below `i/n`. -/
def levels (X : Fin n → ℝ) : Finset ℕ :=
  (Finset.Ioo 0 n).filter fun i : ℕ => below X ((i : ℝ) / n) = i

/-- The knots on the diagonal, from `(0,0)` to `(1,n)`. -/
def diagonal (X : Fin n → ℝ) : List Knot :=
  ((List.range (n + 1)).filter fun i : ℕ => below X ((i : ℝ) / n) = i).map
    fun i : ℕ => ((i : ℝ) / n, i)

theorem below_zero (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1) : below X 0 = 0 := by
  simp [below, fun i => (hX i).1.le]

theorem below_one (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1) : below X 1 = n := by
  simp [below, fun i => (hX i).2]

theorem card_diagonal (hn : 0 < n) (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1) :
    ((Finset.range (n + 1)).filter fun i : ℕ => below X ((i : ℝ) / n) = i).card =
      (levels X).card + 2 := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have : (Finset.range (n + 1)).filter (fun i : ℕ => below X ((i : ℝ) / n) = i) =
      insert 0 (insert n (levels X)) := by
    ext i
    simp only [levels, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : i = 0
      · exact .inl h3
      by_cases h4 : i = n
      · exact .inr (.inl h4)
      exact .inr (.inr ⟨by omega, h2⟩)
    · rintro (rfl | rfl | h)
      · simp [below_zero hX]
      · simp [div_self n0, below_one hX]
      · exact ⟨by omega, h.2⟩
  rw [this, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
  · simp [levels]
  · simp [levels]; omega

theorem isPartition_diagonal (hn : 0 < n) (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1) :
    IsPartition X (diagonal X) := by
  have n0 : (0 : ℝ) < n := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine List.Pairwise.isChain ?_
    rw [diagonal, List.pairwise_map]
    refine (List.pairwise_lt_range.filter _).imp fun {a b} h => ⟨?_, h.le⟩
    have : (a : ℝ) < b := by exact_mod_cast h
    simp only; gcongr
  · rw [diagonal, List.range_succ_eq_map, List.filter_cons_of_pos (by simp [below_zero hX])]
    simp
  · rw [diagonal, List.range_succ, List.filter_append, List.filter_cons_of_pos
      (by simp [div_self n0.ne', below_one hX])]
    simp [div_self n0.ne']
  · intro p hp
    simp only [diagonal, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨i, ⟨_, h⟩, rfl⟩ := hp
    exact ⟨h.le, h.ge.trans (below_le_upto _ _)⟩

theorem bins_diagonal (hn : 0 < n) (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1) :
    bins (diagonal X) = 1 + (levels X).card := by
  have h1 := card_diagonal hn hX
  have h2 : (diagonal X).length = (levels X).card + 2 := by
    rw [← h1, diagonal, List.length_map]; rfl
  have hc : (diagonal X).IsChain fun p q => p.2 < q.2 := by
    refine List.Pairwise.isChain ?_
    rw [diagonal, List.pairwise_map]
    exact List.pairwise_lt_range.filter _
  revert h2 hc
  cases diagonal X with
  | nil => simp
  | cons p s => intro h2 hc; rw [bins_eq_length s p hc]; simp at h2; omega

/-- Without observations at multiples of `1/n`, a partition with knots on the diagonal has at most
one bin more than there are levels. -/
theorem bins_le_levels (hn : 0 < n) (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1)
    (hX' : ∀ i, ∀ k : ℕ, X i ≠ k / n) (h : IsPartition X s) (hd : ∀ p ∈ s, dev n p = 0) :
    bins s ≤ 1 + (levels X).card := by
  have n0 : (0 : ℝ) < n := by positivity
  have hd' : ∀ p ∈ s, p.1 = (p.2 : ℝ) / n := fun p hp => (sub_eq_zero.1 (hd p hp)).symm
  have hc : s.IsChain fun p q => p.2 < q.2 := by
    refine h.chain.imp_of_mem_imp ?_
    intro p q hp hq hpq
    have := hpq.1
    rw [hd' p hp, hd' q hq, div_lt_div_iff_of_pos_right n0] at this
    exact_mod_cast this
  have : IsTrans Knot fun p q => p.2 < q.2 := ⟨fun _ _ _ h1 h2 => lt_trans h1 h2⟩
  have hp := List.isChain_iff_pairwise.1 hc
  have hnd : (s.map Prod.snd).Nodup := by
    rw [List.Nodup, List.pairwise_map]; exact hp.imp fun h => h.ne
  have hsub : (s.map Prod.snd).toFinset ⊆
      (Finset.range (n + 1)).filter fun i : ℕ => below X ((i : ℝ) / n) = i := by
    intro i hi
    simp only [List.mem_toFinset, List.mem_map] at hi
    obtain ⟨p, hp, rfl⟩ := hi
    have h1 := h.count p hp
    have h2 : upto X p.1 = below X p.1 := by
      unfold upto below; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => h.lt_of_ne ?_, le_of_lt⟩
      rw [hd' p hp]; exact hX' i _
    rw [Finset.mem_filter, Finset.mem_range, ← hd' p hp]
    exact ⟨Nat.lt_succ_of_le (h1.2.trans (upto_le _ _)), le_antisymm h1.1 (h2 ▸ h1.2)⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map, card_diagonal hn hX] at hcard
  cases s with
  | nil => simp [bins]
  | cons p s => rw [bins_eq_length s p hc]; simp at hcard; omega

/-- **The numbers of bins for a wiggling density.** Let `f = 1 + g` on [0,1], where `g` has period
`1/n`, mean zero and `|g| ≤ κ < 1/2`. If no observation is a multiple of `1/n`, some optimal
histogram has one bin, and the greatest number of bins is one plus the number of `0 < i < n`
for which exactly `i` observations are below `i/n`. -/
theorem IsWiggle.mMin_mMax (hn : 0 < n) (hκ : κ < 1 / 2) (hf : IsWiggle f n κ)
    (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1) (hX' : ∀ i, ∀ k : ℕ, X i ≠ k / n) :
    mMin f X = 1 ∧
      mMax f X = 1 + ((Finset.Ioo 0 n).filter fun i : ℕ => below X ((i : ℝ) / n) = i).card := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have h1 : IsOptimal f X [((0 : ℝ), 0), ((1 : ℝ), n)] :=
    (hf.isOptimal_iff hn hκ hX).2 ⟨isPartition_one hX, by simp [dev, n0]⟩
  have h2 : IsOptimal f X (diagonal X) :=
    (hf.isOptimal_iff hn hκ hX).2 ⟨isPartition_diagonal hn hX, by
      intro p hp
      simp only [diagonal, List.mem_map] at hp
      obtain ⟨i, _, rfl⟩ := hp
      simp [dev]⟩
  constructor
  · refine le_antisymm (h1.mMin_le.trans (by simp [bins, hn])) ?_
    obtain ⟨s, hs, hs'⟩ := h1.exists_mMin
    exact hs' ▸ hs.1.one_le_bins hn
  · refine le_antisymm ?_ ((bins_diagonal hn hX).ge.trans h2.le_mMax)
    obtain ⟨s, hs, hs'⟩ := h1.exists_mMax
    rw [← hs']
    have := (hf.isOptimal_iff hn hκ hX).1 hs
    exact bins_le_levels hn hX hX' this.1 this.2

end FreeCuts
