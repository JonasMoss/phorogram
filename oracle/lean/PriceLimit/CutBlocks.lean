module

public import PriceLimit.BinCount
import Mathlib.Tactic

/-! # Lemma A4: the cost of thinning on blocks

Cut the cells 0, …, kb-1 into k blocks of b cells. The cost of thinning a set is the sum of the
costs in the blocks, up to two prices for each block that contains a point (`mrg_blocks`). So it is
at most of the order of the number of these blocks (`mrg_visited`). -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

variable {s d : ℝ} {K Y Z : Finset ℕ} {p q a c x b k i : ℕ}

/-! ### Cutting a set at the ends of a block -/

/-- The points of K in the block [a,c), with its ends. -/
def cutB (K : Finset ℕ) (a c : ℕ) : Finset ℕ := insert a (insert c (K ∩ Finset.Ico a c))

theorem mem_cutB {y : ℕ} : y ∈ cutB K a c ↔ y = a ∨ y = c ∨ (y ∈ K ∧ a ≤ y ∧ y < c) := by
  simp [cutB]

theorem lo_cut (hp : p ∈ K) (hpx : p ≤ x) (ha : a ≤ x) (hc : x < c) :
    lo (cutB K a c) x = max a (lo K x) := by
  have h1 := lo_le K x
  refine le_antisymm ?_ (max_le (le_lo (mem_cutB.2 (.inl rfl)) ha) ?_)
  · have h2 := lo_mem (mem_cutB.2 (.inl rfl) : a ∈ cutB K a c) ha
    have h3 := lo_le (cutB K a c) x
    rcases mem_cutB.1 h2 with h4 | h4 | h4
    · exact h4.le.trans (le_max_left _ _)
    · omega
    · exact (le_lo h4.1 h3).trans (le_max_right _ _)
  · rcases le_total (lo K x) a with h2 | h2
    · exact h2.trans (le_lo (mem_cutB.2 (.inl rfl)) ha)
    · exact le_lo (mem_cutB.2 (.inr (.inr ⟨lo_mem hp hpx, h2, by omega⟩))) h1

theorem hi_cut (hq : q ∈ K) (hxq : x < q) (ha : a ≤ x) (hc : x < c) :
    hi (cutB K a c) x = min c (hi K x) := by
  have h1 := lt_hi hq hxq
  have hc' : c ∈ cutB K a c := mem_cutB.2 (.inr (.inl rfl))
  refine le_antisymm (le_min (hi_le hc' hc) ?_) ?_
  · rcases le_or_gt c (hi K x) with h2 | h2
    · exact (hi_le hc' hc).trans h2
    · exact hi_le (mem_cutB.2 (.inr (.inr ⟨hi_mem hq hxq, by omega, h2⟩))) h1
  · obtain ⟨h2, h3⟩ := hi_spec hc' hc
    rcases mem_cutB.1 h2 with h4 | h4 | h4
    · omega
    · rw [h4]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (hi_le h4.1 h3)

/-- For intervals g ⊂ I the difference of the squared lengths gets smaller in a block. -/
theorem sq_cut {l l' u u' a c : ℝ} (h1 : l' ≤ l) (h2 : u ≤ u') (h3 : max a l ≤ min c u) :
    (min c u' - max a l')^2 - (min c u - max a l)^2 ≤ (u'-l')^2 - (u-l)^2 := by
  have e1 : max a l' ≤ max a l := max_le_max_left _ h1
  have e2 : min c u ≤ min c u' := min_le_min_left _ h2
  have e3 : max a l - max a l' ≤ l - l' := by
    rcases le_total a l with h | h
    · rw [max_eq_right h]; linarith [le_max_right a l']
    · rw [max_eq_left h]; linarith [le_max_left a l']
  have e4 : min c u' - min c u ≤ u' - u := by
    rcases le_total c u with h | h
    · rw [min_eq_left h]; linarith [min_le_left c u']
    · rw [min_eq_right h]; linarith [min_le_right c u']
  have e5 : min c u - max a l ≤ u - l := by linarith [min_le_right c u, le_max_right a l]
  have f1 : (min c u' - max a l')^2 - (min c u - max a l)^2 =
      ((min c u' - min c u) + (max a l - max a l')) *
        ((min c u' - min c u) + (max a l - max a l') + 2*(min c u - max a l)) := by ring
  have f2 : (u'-l')^2 - (u-l)^2 = ((u'-u) + (l-l')) * ((u'-u) + (l-l') + 2*(u-l)) := by ring
  rw [f1, f2]
  refine mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

/-- Cutting K and Z in a block does not increase the difference of the cubes. -/
theorem cub_cut (hd : 0 < d) (hKZ : K ⊆ Z) (hp : p ∈ K) (hq : q ∈ K) (ha : p ≤ a) (hc : c ≤ q) :
    cub d (cutB K a c) a c - cub d (cutB Z a c) a c ≤ cub d K a c - cub d Z a c := by
  unfold cub tot
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.mem_Ico] at hx
  have hx1 := ha.trans hx.1
  have hx2 := hx.2.trans_le hc
  rw [lo_cut hp hx1 hx.1 hx.2, lo_cut (hKZ hp) hx1 hx.1 hx.2, hi_cut hq hx2 hx.1 hx.2,
    hi_cut (hKZ hq) hx2 hx.1 hx.2]
  have h1 : lo K x ≤ lo Z x := le_lo (hKZ (lo_mem hp hx1)) (lo_le K x)
  have h2 : hi Z x ≤ hi K x := hi_le (hKZ (hi_mem hq hx2)) (lt_hi hq hx2)
  have h3 := lo_le Z x
  have h4 := lt_hi (hKZ hq) hx2
  have h5 : max a (lo Z x) ≤ min c (hi Z x) := by omega
  have h6 := sq_cut (a := (a:ℝ)) (c := (c:ℝ)) (l := (lo Z x:ℝ)) (l' := (lo K x:ℝ))
    (u := (hi Z x:ℝ)) (u' := (hi K x:ℝ)) (by exact_mod_cast h1) (by exact_mod_cast h2)
    (by exact_mod_cast h5)
  unfold pen wid
  push_cast
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ d^3/12 by positivity)
  simp only [zero_div, add_zero]
  linarith

/-! ### Sums over the blocks -/

theorem cub_sum (d : ℝ) (Z : Finset ℕ) (b k : ℕ) :
    cub d Z 0 (k*b) = ∑ i ∈ Finset.range k, cub d Z (i*b) ((i+1)*b) := by
  induction k with
  | zero => simp [cub, tot_self]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, cub_add d Z (Nat.zero_le (k*b)) (by nlinarith)]

theorem cnt_sum (Z : Finset ℕ) (b k : ℕ) :
    cnt Z 0 (k*b) = ∑ i ∈ Finset.range k, cnt Z (i*b) ((i+1)*b) := by
  induction k with
  | zero => simp [cnt_self]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, cnt_add Z (Nat.zero_le (k*b)) (by nlinarith)]

/-- The points of the cut set, without the first one. -/
theorem cnt_cut (hac : a < c) : (cnt (cutB K a c) a c : ℝ) - 1 ≤ cnt K a c ∧
    (a ∈ K → cnt (cutB K a c) a c = cnt K a c) := by
  have e : cutB K a c ∩ Finset.Ico a c = insert a (K ∩ Finset.Ico a c) := by
    ext y
    simp only [Finset.mem_inter, mem_cutB, Finset.mem_insert, Finset.mem_Ico]
    constructor
    · rintro ⟨h | h | h, h1⟩
      · exact .inl h
      · omega
      · exact .inr h
    · rintro (h | h)
      · exact ⟨.inl h, by omega⟩
      · exact ⟨.inr (.inr h), h.2⟩
  unfold cnt
  rw [e]
  refine ⟨?_, fun h => ?_⟩
  · have := Finset.card_insert_le a (K ∩ Finset.Ico a c)
    have h : ((insert a (K ∩ Finset.Ico a c)).card : ℝ) ≤ (K ∩ Finset.Ico a c).card + 1 := by
      exact_mod_cast this
    linarith
  · rw [Finset.insert_eq_of_mem (Finset.mem_inter.2 ⟨h, Finset.mem_Ico.2 ⟨le_rfl, hac⟩⟩)]

/-- **A4, lower half.** -/
theorem blocks_lower (hs : 0 ≤ s) (hd : 0 < d) (hb : 0 < b) (hk : 0 < k) (h0 : 0 ∈ Z)
    (hm : k*b ∈ Z) : ∑ i ∈ Finset.range k, (mrg s d (cutB Z (i*b) ((i+1)*b)) (i*b) ((i+1)*b) - s) ≤
      mrg s d Z 0 (k*b) - s := by
  obtain ⟨K, hK, h1, h2, he⟩ := exists_mrg s d h0 hm
  have hkb : 0 < k*b := Nat.mul_pos hk hb
  have hlt (i : ℕ) : i*b < (i+1)*b := by nlinarith
  have hle {i : ℕ} (h : i ∈ Finset.range k) : (i+1)*b ≤ k*b :=
    Nat.mul_le_mul_right b (Finset.mem_range.1 h)
  have hst (i : ℕ) (hik : i ∈ Finset.range k) :
      mrg s d (cutB Z (i*b) ((i+1)*b)) (i*b) ((i+1)*b) - s ≤
        (cub d K (i*b) ((i+1)*b) - cub d Z (i*b) ((i+1)*b)) +
          s * ((cnt K (i*b) ((i+1)*b) : ℝ) - if i = 0 then 1 else 0) := by
    have m1 : i*b ∈ cutB K (i*b) ((i+1)*b) := mem_cutB.2 (.inl rfl)
    have m2 : (i+1)*b ∈ cutB K (i*b) ((i+1)*b) := mem_cutB.2 (.inr (.inl rfl))
    have h3 : cutB K (i*b) ((i+1)*b) ⊆ cutB Z (i*b) ((i+1)*b) := fun y hy => by
      rcases mem_cutB.1 hy with h | h | h
      · exact mem_cutB.2 (.inl h)
      · exact mem_cutB.2 (.inr (.inl h))
      · exact mem_cutB.2 (.inr (.inr ⟨hK h.1, h.2⟩))
    have h4 := mrg_le_of (s := s) (d := d) h3 m1 m2
    rw [tot_pen_cnt s d m1 m2 (hlt i).le] at h4
    have h5 := cub_cut hd hK h1 h2 (Nat.zero_le (i*b)) (hle hik)
    have h6 : (cnt (cutB K (i*b) ((i+1)*b)) (i*b) ((i+1)*b) : ℝ) - 1 ≤
        cnt K (i*b) ((i+1)*b) - if i = 0 then 1 else 0 := by
      by_cases hz : i = 0
      · subst hz
        rw [(cnt_cut (hlt 0)).2 (by simpa using h1)]; simp
      · simpa [hz] using (cnt_cut (K := K) (hlt i)).1
    have h7 := mul_le_mul_of_nonneg_left h6 hs
    linarith
  refine (Finset.sum_le_sum hst).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← cub_sum, ← cub_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Nat.cast_sum, ← cnt_sum, he, tot_pen_cnt s d h1 h2 hkb.le]
  simp [hk]
  ring

theorem block_unique {j : ℕ} (h1 : i*b ≤ x) (h2 : x < (i+1)*b) (h3 : j*b ≤ x)
    (h4 : x < (j+1)*b) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have : (i+1)*b ≤ j*b := Nat.mul_le_mul_right b h
    omega
  · exact h
  · have : (j+1)*b ≤ i*b := Nat.mul_le_mul_right b h
    omega

/-- **A4, upper half.** V contains the blocks with a point of Y. -/
theorem blocks_upper (hs : 0 ≤ s) (hd : 0 < d) (hb : 0 < b) (hk : 0 < k)
    (hY : Y ⊆ Finset.range (k*b)) :
    mrg s d (insert 0 (insert (k*b) Y)) 0 (k*b) - s ≤
      ∑ i ∈ Finset.range k, (mrg s d (cutB Y (i*b) ((i+1)*b)) (i*b) ((i+1)*b) - s) +
        2*s*((Finset.range k).filter fun i =>
          (Y ∩ Finset.Ico (i*b) ((i+1)*b)).Nonempty).card := by
  classical
  set Z := insert 0 (insert (k*b) Y) with hZ
  set V := (Finset.range k).filter fun i => (Y ∩ Finset.Ico (i*b) ((i+1)*b)).Nonempty with hV
  have hkb : 0 < k*b := Nat.mul_pos hk hb
  have hlt (i : ℕ) : i*b < (i+1)*b := by nlinarith
  have hle {i : ℕ} (h : i ∈ Finset.range k) : (i+1)*b ≤ k*b :=
    Nat.mul_le_mul_right b (Finset.mem_range.1 h)
  have m1 (i : ℕ) (K : Finset ℕ) : i*b ∈ cutB K (i*b) ((i+1)*b) := mem_cutB.2 (.inl rfl)
  have m2 (i : ℕ) (K : Finset ℕ) : (i+1)*b ∈ cutB K (i*b) ((i+1)*b) :=
    mem_cutB.2 (.inr (.inl rfl))
  -- the optimal sets of the blocks, and the first and the last point of Y in a block
  choose K hK k1 k2 he using fun i : ℕ => exists_mrg s d (m1 i Y) (m2 i Y)
  have hfl (i : ℕ) : ∃ f l, i ∈ V → f ∈ Y ∩ Finset.Ico (i*b) ((i+1)*b) ∧
      l ∈ Y ∩ Finset.Ico (i*b) ((i+1)*b) ∧ ∀ y ∈ Y ∩ Finset.Ico (i*b) ((i+1)*b), f ≤ y ∧ y ≤ l := by
    by_cases h : i ∈ V
    · have h1 := (Finset.mem_filter.1 h).2
      exact ⟨_, _, fun _ => ⟨Finset.min'_mem _ h1, Finset.max'_mem _ h1, fun y hy =>
        ⟨Finset.min'_le _ _ hy, Finset.le_max' _ _ hy⟩⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose f l hfl using hfl
  let P (i : ℕ) : Finset ℕ := (K i ∩ (Y ∩ Finset.Ico (i*b) ((i+1)*b))) ∪ {f i, l i}
  have hP {i : ℕ} (h : i ∈ V) : P i ⊆ Y ∩ Finset.Ico (i*b) ((i+1)*b) := by
    refine Finset.union_subset Finset.inter_subset_right ?_
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨(hfl i h).1, (hfl i h).2.1⟩
  let T : Finset ℕ := insert 0 (insert (k*b) (V.biUnion P))
  have hT0 : 0 ∈ T := by simp [T]
  have hTm : k*b ∈ T := by simp [T]
  have hTP {i y : ℕ} (h : i ∈ V) (hy : y ∈ P i) : y ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, h, hy⟩))
  have hTZ : T ⊆ Z := by
    refine Finset.insert_subset_insert _ (Finset.insert_subset_insert _ ?_)
    rw [Finset.biUnion_subset]
    exact fun i h => (hP h).trans Finset.inter_subset_left
  -- the block of a point of Y
  have hbl {y : ℕ} (hy : y ∈ Y) : y/b ∈ V ∧ y ∈ Y ∩ Finset.Ico (y/b*b) ((y/b+1)*b) := by
    have h1 := Finset.mem_range.1 (hY hy)
    have h2 : y ∈ Y ∩ Finset.Ico (y/b*b) ((y/b+1)*b) :=
      Finset.mem_inter.2 ⟨hy, Finset.mem_Ico.2 ⟨Nat.div_mul_le_self y b, by
        have := Nat.lt_div_mul_add (a := y) hb; nlinarith⟩⟩
    exact ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul hb).2 h1), y, h2⟩, h2⟩
  have hZY {y : ℕ} (hy : y ∈ Z) : y = 0 ∨ y = k*b ∨ y ∈ Y := by simpa [hZ] using hy
  -- cell by cell
  have hcell (i : ℕ) (hik : i ∈ Finset.range k) (x : ℕ) (hx1 : i*b ≤ x) (hx2 : x < (i+1)*b) :
      wid d (lo T x) (hi T x) ^ 2 - wid d (lo Z x) (hi Z x) ^ 2 ≤
        wid d (lo (K i) x) (hi (K i) x) ^ 2 -
          wid d (lo (cutB Y (i*b) ((i+1)*b)) x) (hi (cutB Y (i*b) ((i+1)*b)) x) ^ 2 := by
    have hx3 : x < k*b := hx2.trans_le (hle hik)
    have hZ0 : 0 ∈ Z := by simp [hZ]
    have hZm : k*b ∈ Z := by simp [hZ]
    have z1 := lo_mem hZ0 (Nat.zero_le x)
    have z2 := lo_le Z x
    obtain ⟨z3, z4⟩ := hi_spec hZm hx3
    by_cases hcore : i ∈ V ∧ f i ≤ x ∧ x < l i
    · obtain ⟨hiV, c1, c2⟩ := hcore
      obtain ⟨f1, f2, -⟩ := hfl i hiV
      have f3 := Finset.mem_Ico.1 (Finset.mem_inter.1 f1).2
      have f4 := Finset.mem_Ico.1 (Finset.mem_inter.1 f2).2
      have t1 : f i ∈ T := hTP hiV (by simp [P])
      have t2 : l i ∈ T := hTP hiV (by simp [P])
      have a1 : lo (K i) x ≤ lo T x := by
        have h1 := lo_mem (k1 i) hx1
        have h2 := lo_le (K i) x
        rcases mem_cutB.1 (hK i h1) with h | h | h
        · rw [h]; exact f3.1.trans (le_lo t1 c1)
        · omega
        · refine le_lo (hTP hiV (Finset.mem_union_left _ ?_)) h2
          exact Finset.mem_inter.2 ⟨h1, Finset.mem_inter.2 ⟨h.1, Finset.mem_Ico.2 h.2⟩⟩
      have a2 : hi T x ≤ hi (K i) x := by
        obtain ⟨h1, h2⟩ := hi_spec (k2 i) hx2
        rcases mem_cutB.1 (hK i h1) with h | h | h
        · omega
        · rw [h]; exact (hi_le t2 c2).trans f4.2.le
        · refine hi_le (hTP hiV (Finset.mem_union_left _ ?_)) h2
          exact Finset.mem_inter.2 ⟨h1, Finset.mem_inter.2 ⟨h.1, Finset.mem_Ico.2 h.2⟩⟩
      have a3 : lo Z x ≤ lo (cutB Y (i*b) ((i+1)*b)) x := by
        have h1 : f i ≤ lo Z x := le_lo (hTZ t1) c1
        refine le_lo (mem_cutB.2 ?_) z2
        rcases hZY z1 with h | h | h
        · exact .inl (by omega)
        · omega
        · exact .inr (.inr ⟨h, by omega, by omega⟩)
      have a4 : hi (cutB Y (i*b) ((i+1)*b)) x ≤ hi Z x := by
        have h1 : hi Z x ≤ l i := hi_le (hTZ t2) c2
        have h2 := hle hik
        refine hi_le (mem_cutB.2 ?_) z4
        rcases hZY z3 with h | h | h
        · omega
        · omega
        · exact .inr (.inr ⟨h, by omega, by omega⟩)
      have b1 := wid_le hd a1 a2
      have b2 := wid_le hd a3 a4
      have b3 := wid_nonneg hd ((lo_le T x).trans (lt_hi hTm hx3).le)
      have b4 := wid_nonneg hd
        ((lo_le (cutB Y (i*b) ((i+1)*b)) x).trans (lt_hi (m2 i Y) hx2).le)
      linarith [pow_le_pow_left₀ b3 b1 2, pow_le_pow_left₀ b4 b2 2]
    · have a1 : lo Z x ∈ T := by
        rcases hZY z1 with h | h | h
        · rw [h]; exact hT0
        · rw [h]; exact hTm
        · obtain ⟨h1, h2⟩ := hbl h
          obtain ⟨-, h3, h4⟩ := hfl _ h1
          rcases (h4 _ h2).2.eq_or_lt with h5 | h5
          · rw [h5]; exact hTP h1 (by simp [P])
          · exfalso
            have h6 : x < l (lo Z x / b) := by
              by_contra h7
              have := le_lo (hTZ (hTP h1 (by simp [P] : l (lo Z x / b) ∈ P (lo Z x / b))))
                (not_lt.1 h7)
              omega
            have h7 := Finset.mem_Ico.1 (Finset.mem_inter.1 h2).2
            have h8 := Finset.mem_Ico.1 (Finset.mem_inter.1 h3).2
            have h9 := block_unique (h7.1.trans z2) (h6.trans h8.2) hx1 hx2
            rw [h9] at h1 h4 h6 h2
            exact hcore ⟨h1, (h4 _ h2).1.trans z2, h6⟩
      have a2 : hi Z x ∈ T := by
        rcases hZY z3 with h | h | h
        · omega
        · rw [h]; exact hTm
        · obtain ⟨h1, h2⟩ := hbl h
          obtain ⟨h3, -, h4⟩ := hfl _ h1
          rcases (h4 _ h2).1.eq_or_lt with h5 | h5
          · rw [← h5]; exact hTP h1 (by simp [P])
          · exfalso
            have h6 : f (hi Z x / b) ≤ x := by
              by_contra h7
              have := hi_le (hTZ (hTP h1 (by simp [P] : f (hi Z x / b) ∈ P (hi Z x / b))))
                (not_le.1 h7)
              omega
            have h7 := Finset.mem_Ico.1 (Finset.mem_inter.1 h2).2
            have h8 := Finset.mem_Ico.1 (Finset.mem_inter.1 h3).2
            have h9 := block_unique (h8.1.trans h6) (z4.trans h7.2) hx1 hx2
            rw [h9] at h1 h4 h6 h2
            exact hcore ⟨h1, h6, z4.trans_le (h4 _ h2).2⟩
      have a3 : lo T x = lo Z x := le_antisymm
        (le_lo (hTZ (lo_mem hT0 (Nat.zero_le x))) (lo_le T x)) (le_lo a1 z2)
      have a4 : hi T x = hi Z x := le_antisymm (hi_le a2 z4)
        (hi_le (hTZ (hi_mem hTm hx3)) (lt_hi hTm hx3))
      rw [a3, a4, sub_self, sub_nonneg]
      exact pow_le_pow_left₀ (wid_cell_nonneg hd (m2 i Y) hx2)
        (wid_mono hd (hK i) (k1 i) (k2 i) hx1 hx2) 2
  have hcub : cub d T 0 (k*b) - cub d Z 0 (k*b) ≤ ∑ i ∈ Finset.range k,
      (cub d (K i) (i*b) ((i+1)*b) - cub d (cutB Y (i*b) ((i+1)*b)) (i*b) ((i+1)*b)) := by
    rw [cub_sum, cub_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hik => ?_
    unfold cub tot
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mem_Ico] at hx
    have h1 := mul_le_mul_of_nonneg_left (hcell i hik x hx.1 hx.2) (show 0 ≤ d/12 by positivity)
    unfold pen
    simp only [zero_div, add_zero]
    linarith
  -- the number of points
  have hPc (i : ℕ) (hiV : i ∈ V) : (P i).card ≤ cnt (K i) (i*b) ((i+1)*b) + 1 := by
    obtain ⟨f1, -, f3⟩ := hfl i hiV
    have h1 : i*b ∈ K i ∩ Finset.Ico (i*b) ((i+1)*b) :=
      Finset.mem_inter.2 ⟨k1 i, Finset.mem_Ico.2 ⟨le_rfl, hlt i⟩⟩
    have h2 : P i ⊆ insert (f i) (insert (l i)
        ((K i ∩ Finset.Ico (i*b) ((i+1)*b)).erase (i*b))) := by
      intro y hy
      rcases Finset.mem_union.1 hy with h | h
      · obtain ⟨h3, h4⟩ := Finset.mem_inter.1 h
        by_cases h5 : y = i*b
        · have h6 := (f3 y h4).1
          have h7 := (Finset.mem_Ico.1 (Finset.mem_inter.1 f1).2).1
          exact Finset.mem_insert.2 (.inl (by omega))
        · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
          exact Finset.mem_erase.2 ⟨h5, Finset.mem_inter.2 ⟨h3, (Finset.mem_inter.1 h4).2⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h <;> simp [h]
    have h3 := (Finset.card_le_card h2).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
    have h4 := Finset.card_pos.2 ⟨_, h1⟩
    rw [Finset.card_erase_of_mem h1] at h3
    unfold cnt
    omega
  have hTc : cnt T 0 (k*b) ≤ 1 + ∑ i ∈ V, (cnt (K i) (i*b) ((i+1)*b) + 1) := by
    have h1 : T ∩ Finset.Ico 0 (k*b) ⊆ insert 0 (V.biUnion P) := by
      intro y hy
      obtain ⟨h2, h3⟩ := Finset.mem_inter.1 hy
      have h4 := (Finset.mem_Ico.1 h3).2
      simp only [T, Finset.mem_insert] at h2 ⊢
      rcases h2 with h | h | h
      · exact .inl h
      · omega
      · exact .inr h
    have h2 := (Finset.card_le_card h1).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right Finset.card_biUnion_le 1))
    have h3 := Finset.sum_le_sum hPc
    unfold cnt at h3 ⊢
    omega
  have hs1 := mrg_le_of (s := s) (d := d) hTZ hT0 hTm
  rw [tot_pen_cnt s d hT0 hTm hkb.le] at hs1
  have hs2 : ∑ i ∈ Finset.range k, (mrg s d (cutB Y (i*b) ((i+1)*b)) (i*b) ((i+1)*b) - s) =
      ∑ i ∈ Finset.range k, (cub d (K i) (i*b) ((i+1)*b) -
        cub d (cutB Y (i*b) ((i+1)*b)) (i*b) ((i+1)*b)) +
          s * ∑ i ∈ Finset.range k, ((cnt (K i) (i*b) ((i+1)*b) : ℝ) - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he i, tot_pen_cnt s d (k1 i) (k2 i) (hlt i).le]
    ring
  have hs3 : ∑ i ∈ V, ((cnt (K i) (i*b) ((i+1)*b) : ℝ) - 1) ≤
      ∑ i ∈ Finset.range k, ((cnt (K i) (i*b) ((i+1)*b) : ℝ) - 1) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => ?_
    have : (1:ℝ) ≤ cnt (K i) (i*b) ((i+1)*b) := by exact_mod_cast one_le_cnt (k1 i) (hlt i)
    linarith
  have hs4 : (cnt T 0 (k*b) : ℝ) - 1 ≤
      ∑ i ∈ V, ((cnt (K i) (i*b) ((i+1)*b) : ℝ) - 1) + 2 * V.card := by
    have h1 : (cnt T 0 (k*b) : ℝ) ≤ 1 + ∑ i ∈ V, ((cnt (K i) (i*b) ((i+1)*b) : ℝ) + 1) := by
      exact_mod_cast hTc
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  rw [hs2]
  have hs5 := mul_le_mul_of_nonneg_left (hs4.trans (add_le_add_left hs3 _)) hs
  linarith

/-- **A4, (2.1): k blocks of b cells.** Y is the set of contacts without the ends. -/
theorem mrg_blocks (hs : 0 ≤ s) (hd : 0 < d) (hb : 0 < b) (hk : 0 < k)
    (Y : Finset ℕ) (hY : Y ⊆ Finset.range (k*b)) :
    let r := mrg s d (insert 0 (insert (k*b) Y)) 0 (k*b) - s - ∑ i ∈ Finset.range k,
      (mrg s d (insert (i*b) (insert ((i+1)*b) (Y ∩ Finset.Ico (i*b) ((i+1)*b))))
        (i*b) ((i+1)*b) - s)
    0 ≤ r ∧ r ≤ 2*s*((Finset.range k).filter fun i =>
      (Y ∩ Finset.Ico (i*b) ((i+1)*b)).Nonempty).card := by
  have h1 := blocks_upper hs hd hb hk hY
  have h2 := blocks_lower (Z := insert 0 (insert (k*b) Y)) hs hd hb hk (by simp) (by simp)
  have h3 : ∑ i ∈ Finset.range k, (mrg s d (cutB (insert 0 (insert (k*b) Y)) (i*b) ((i+1)*b))
      (i*b) ((i+1)*b) - s) =
      ∑ i ∈ Finset.range k, (mrg s d (cutB Y (i*b) ((i+1)*b)) (i*b) ((i+1)*b) - s) := by
    refine Finset.sum_congr rfl fun i hi' => ?_
    have h4 : (i+1)*b ≤ k*b := Nat.mul_le_mul_right b (Finset.mem_range.1 hi')
    congr 2
    ext y
    simp only [mem_cutB, Finset.mem_insert]
    constructor
    · rintro (h | h | ⟨h | h | h, h5⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inl (by omega)
      · omega
      · exact .inr (.inr ⟨h, h5⟩)
    · rintro (h | h | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨.inr (.inr h.1), h.2⟩)
  rw [h3] at h2
  intro r
  exact ⟨sub_nonneg.2 h2, sub_le_iff_le_add'.2 h1⟩

/-- **A4, (2.2): blocks of length σ.** -/
theorem mrg_visited (hd : 0 < d) (hb : 0 < b) (hk : 0 < k)
    (Y : Finset ℕ) (hY : Y ⊆ Finset.range (k*b)) :
    mrg ((b*d)^3) d (insert 0 (insert (k*b) Y)) 0 (k*b) ≤ (b*d)^3 +
      3*(b*d)^3*((Finset.range k).filter fun i =>
        (Y ∩ Finset.Ico (i*b) ((i+1)*b)).Nonempty).card := by
  have hs : 0 ≤ (b*d)^3 := by positivity
  have h1 := (mrg_blocks hs hd hb hk Y hY).2
  have hlt (i : ℕ) : i*b < (i+1)*b := by nlinarith
  have h2 : ∑ i ∈ Finset.range k,
      (mrg ((b*d)^3) d (insert (i*b) (insert ((i+1)*b) (Y ∩ Finset.Ico (i*b) ((i+1)*b))))
        (i*b) ((i+1)*b) - (b*d)^3) ≤ (b*d)^3 * ((Finset.range k).filter fun i =>
          (Y ∩ Finset.Ico (i*b) ((i+1)*b)).Nonempty).card := by
    have h0 : (b*d)^3 * (((Finset.range k).filter fun i =>
        (Y ∩ Finset.Ico (i*b) ((i+1)*b)).Nonempty).card : ℝ) = ∑ i ∈ Finset.range k,
          if (Y ∩ Finset.Ico (i*b) ((i+1)*b)).Nonempty then (b*d)^3 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h0]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · have h3 := mrg_le_one (s := (b*d)^3) (Z := insert (i*b) (insert ((i+1)*b)
        (Y ∩ Finset.Ico (i*b) ((i+1)*b)))) hd (by simp) (by simp) (hlt i)
      have h4 : wid d (i*b) ((i+1)*b) = b*d := by unfold wid; push_cast; ring
      rw [h4] at h3
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.1 h]
      exact (sub_eq_zero.2 (mrg_pair hs hd (hlt i))).le
  linarith

end OracleCount.PriceLimit
