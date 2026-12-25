module

public import TameBins.GreedyLimit

/-!
# The greedy rule for a set of points

`IsBin X s t c`: the greedy bin of the point set `X` that starts at `s` ends at `t` and has `c`
points. `Bins X s l u`: the greedy bins from `s` on are those of the list `l`, and the last one ends
at `u`. `Upto X T l`: the list `l` has all greedy bins from `0` on that end in `(0, T]`. The bins
of `GreedyLimit` are these bins for the partial sums of the gaps.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Greedy

variable {X Y : Set ℝ} {s t u a : ℝ} {c d : ℕ} {l m : List (ℝ × ℕ)}

/-- The number of points in `(s, t]`. -/
def count (X : Set ℝ) (s t : ℝ) : ℕ := (X ∩ Ioc s t).ncard

/-- The bin `(s, t]` is allowed: `1 ≤ c ≤ 2 (t - s)` for its count `c`. -/
def Fits (X : Set ℝ) (s t : ℝ) : Prop := 1 ≤ count X s t ∧ (count X s t : ℝ) ≤ 2 * (t - s)

/-- The greedy bin that starts at `s` ends at `t` and has `c` points: `t` is the first place at
which the bin is allowed. -/
structure IsBin (X : Set ℝ) (s t : ℝ) (c : ℕ) : Prop where
  count_eq : count X s t = c
  fits : Fits X s t
  first : ∀ t' < t, ¬Fits X s t'

/-- A list of consecutive greedy bins from `s` to `u`, given by their ends and counts. -/
inductive Bins (X : Set ℝ) : ℝ → List (ℝ × ℕ) → ℝ → Prop
  | nil (s : ℝ) : Bins X s [] s
  | cons {s t u : ℝ} {c : ℕ} {l : List (ℝ × ℕ)} : IsBin X s t c → Bins X t l u →
      Bins X s ((t, c) :: l) u

/-- The list of all greedy bins from `0` on that end in `(0, T]`. -/
def Upto (X : Set ℝ) (T : ℝ) (l : List (ℝ × ℕ)) : Prop :=
  ∃ u ≤ T, Bins X 0 l u ∧ ∀ t c, IsBin X u t c → T < t

theorem Fits.lt (h : Fits X s t) : s < t := by
  have : (1 : ℝ) ≤ count X s t := by exact_mod_cast h.1
  linarith [h.2]

theorem IsBin.lt (h : IsBin X s t c) : s < t := h.fits.lt

theorem IsBin.pos (h : IsBin X s t c) : 1 ≤ c := h.count_eq ▸ h.fits.1

theorem IsBin.half_le (h : IsBin X s t c) : (c : ℝ) / 2 ≤ t - s := by
  have := h.fits.2
  rw [h.count_eq] at this; linarith

theorem IsBin.unique (h : IsBin X s t c) (h' : IsBin X s u d) : t = u ∧ c = d := by
  have e : t = u := le_antisymm (not_lt.1 fun H => h.first u H h'.fits)
    (not_lt.1 fun H => h'.first t H h.fits)
  subst e
  exact ⟨rfl, h.count_eq.symm.trans h'.count_eq⟩

theorem count_congr (h : X ∩ Ioc s u = Y ∩ Ioc s u) (ht : t ≤ u) : count X s t = count Y s t := by
  have : ∀ Z : Set ℝ, Z ∩ Ioc s t = Z ∩ Ioc s u ∩ Ioc s t := fun Z => by
    rw [inter_assoc, inter_eq_right.2 (Ioc_subset_Ioc_right ht)]
  rw [count, count, this X, this Y, h]

/-- The greedy bin only depends on the points in it. -/
theorem IsBin.congr (h : IsBin X s t c) (hXY : X ∩ Ioc s t = Y ∩ Ioc s t) : IsBin Y s t c := by
  have hc := fun (t' : ℝ) (ht : t' ≤ t) => count_congr hXY ht
  refine ⟨(hc t le_rfl).symm.trans h.count_eq, ?_, fun t' ht hf => h.first t' ht ?_⟩
  · have := h.fits
    rwa [Fits, hc t le_rfl] at this
  · rwa [Fits, hc t' ht.le]

theorem count_shift (a : ℝ) (X : Set ℝ) (s t : ℝ) :
    count ((a + ·) '' X) (a + s) (a + t) = count X s t := by
  have : (a + ·) '' X ∩ Ioc (a + s) (a + t) = (a + ·) '' (X ∩ Ioc s t) := by
    rw [image_inter (add_right_injective a), image_const_add_Ioc]
  rw [count, count, this, ncard_image_of_injective _ (add_right_injective a)]

/-- Greedy bins move with the points. -/
theorem IsBin.shift (h : IsBin X s t c) (a : ℝ) : IsBin ((a + ·) '' X) (a + s) (a + t) c := by
  refine ⟨(count_shift a X s t).trans h.count_eq, ?_,
    fun t' ht hf => h.first (t' - a) (by linarith) ?_⟩
  · have := h.fits
    rw [Fits, count_shift]; exact ⟨this.1, by linarith [this.2]⟩
  · have e : t' = a + (t' - a) := by ring
    rw [e, Fits, count_shift] at hf
    exact ⟨hf.1, by linarith [hf.2]⟩

theorem Bins.le (h : Bins X s l u) : s ≤ u := by
  induction h with
  | nil => exact le_rfl
  | cons h _ ih => exact h.lt.le.trans ih

theorem Bins.congr (h : Bins X s l u) (hXY : X ∩ Ioc s u = Y ∩ Ioc s u) : Bins Y s l u := by
  induction h with
  | nil => exact .nil _
  | @cons s t u c l h h' ih =>
    have cut : ∀ {p q}, s ≤ p → q ≤ u → X ∩ Ioc p q = Y ∩ Ioc p q := fun {p q} hp hq => by
      have : ∀ Z : Set ℝ, Z ∩ Ioc p q = Z ∩ Ioc s u ∩ Ioc p q := fun Z => by
        rw [inter_assoc, inter_eq_right.2 (Ioc_subset_Ioc hp hq)]
      rw [this X, this Y, hXY]
    exact .cons (h.congr (cut le_rfl h'.le)) (ih (cut h.lt.le le_rfl))

theorem Bins.append (h : Bins X s l t) (h' : Bins X t m u) : Bins X s (l ++ m) u := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h (ih h')

/-- The list of the greedy bins up to `T` is unique. -/
theorem Upto.unique {T : ℝ} (h : Upto X T l) (h' : Upto X T m) : l = m := by
  obtain ⟨u, hu, h1, h2⟩ := h
  obtain ⟨v, hv, h3, h4⟩ := h'
  generalize (0:ℝ) = s at h1 h3
  induction h1 generalizing m with
  | nil s =>
    cases h3 with
    | nil => rfl
    | cons h h' => exact absurd (h2 _ _ h) (not_lt.2 (h'.le.trans hv))
  | cons h h' ih =>
    cases h3 with
    | nil => exact absurd (h4 _ _ h) (not_lt.2 (h'.le.trans hu))
    | cons g g' =>
      obtain ⟨rfl, rfl⟩ := h.unique g
      rw [ih hu h2 g']

/-- The greedy bins up to `T` only depend on the points in `(0, T]`. -/
theorem Upto.congr {T : ℝ} (h : Upto X T l) (hXY : X ∩ Ioc 0 T = Y ∩ Ioc 0 T) : Upto Y T l := by
  obtain ⟨u, hu, h1, h2⟩ := h
  have cut : ∀ {p q}, 0 ≤ p → q ≤ T → X ∩ Ioc p q = Y ∩ Ioc p q := fun {p q} hp hq => by
    have : ∀ Z : Set ℝ, Z ∩ Ioc p q = Z ∩ Ioc 0 T ∩ Ioc p q := fun Z => by
      rw [inter_assoc, inter_eq_right.2 (Ioc_subset_Ioc hp hq)]
    rw [this X, this Y, hXY]
  refine ⟨u, hu, h1.congr (cut le_rfl hu), fun t c h => ?_⟩
  by_contra ht
  exact ht (h2 t c (h.congr (cut h1.le (not_lt.1 ht)).symm))

/-- If `X` is finite and has a point after `s`, there is a greedy bin that starts at `s`. -/
theorem exists_isBin (hX : X.Finite) (h : ∃ x ∈ X, s < x) : ∃ t c, IsBin X s t c := by
  have hfin : ∀ t, (X ∩ Ioc s t).Finite := fun t => hX.subset inter_subset_left
  have mono : ∀ {t t'}, t ≤ t' → count X s t ≤ count X s t' := fun {t t'} h =>
    ncard_le_ncard (inter_subset_inter_right _ (Ioc_subset_Ioc_right h)) (hfin t')
  let A := {t | Fits X s t}
  have hA : A.Nonempty := by
    obtain ⟨x, hx, hsx⟩ := h
    refine ⟨max x (s + X.ncard), ?_, ?_⟩
    · exact (ncard_pos (hfin _)).2 ⟨x, hx, hsx, le_max_left _ _⟩
    · have h1 : (count X s (max x (s + X.ncard)) : ℝ) ≤ X.ncard := by
        exact_mod_cast ncard_le_ncard inter_subset_left hX
      have h2 := le_max_right x (s + X.ncard)
      have h3 : (0:ℝ) ≤ X.ncard := Nat.cast_nonneg _
      linarith
  have hb : BddBelow A := ⟨s, fun t ht => (Fits.lt ht).le⟩
  -- no point shortly after the infimum
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ x ∈ X, sInf A < x → sInf A + δ ≤ x := by
    have hf : (X ∩ Ioi (sInf A)).Finite := hX.subset inter_subset_left
    rcases (X ∩ Ioi (sInf A)).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx h =>
        absurd (show x ∈ X ∩ Ioi (sInf A) from ⟨hx, h⟩) (by simp [he])⟩
    · obtain ⟨y, hy, hmin⟩ := exists_min_image _ id hf hne
      exact ⟨y - sInf A, sub_pos.2 hy.2, fun x hx h => by
        have := hmin x ⟨hx, h⟩; simp only [id] at this; linarith⟩
  have hc : ∀ t, sInf A ≤ t → t < sInf A + δ → count X s t = count X s (sInf A) := fun t h1 h2 => by
    refine le_antisymm (ncard_le_ncard (fun x hx => ⟨hx.1, hx.2.1, ?_⟩) (hfin _)) (mono h1)
    by_contra H
    linarith [hgap x hx.1 (not_le.1 H), hx.2.2]
  have hin : Fits X s (sInf A) := by
    constructor
    · obtain ⟨t, ht, h1⟩ := exists_lt_of_csInf_lt hA (show sInf A < sInf A + δ by linarith)
      rw [← hc t (csInf_le hb ht) h1]; exact ht.1
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨t, ht, h1⟩ := exists_lt_of_csInf_lt hA
        (show sInf A < sInf A + min δ (ε / 2) by linarith [lt_min hδ (half_pos hε)])
      rw [← hc t (csInf_le hb ht) (h1.trans_le (by linarith [min_le_left δ (ε / 2)]))]
      linarith [ht.2, min_le_right δ (ε / 2)]
  exact ⟨sInf A, _, rfl, hin, fun t' ht hf => absurd (csInf_le hb hf) (not_le.2 ht)⟩

/-! ### The points of a sequence of gaps -/

variable {w : ℕ → ℝ}

/-- The observations: the partial sums of the gaps. -/
def points (w : ℕ → ℝ) : Set ℝ := range fun n => time w (n + 1)

theorem time_strictMono (hw : ∀ n, 0 < w n) : StrictMono (time w) :=
  strictMono_nat_of_lt_succ fun n => by rw [time_succ]; linarith [hw n]

theorem count_points (hw : ∀ n, 0 < w n) {n : ℕ} (h1 : time w n ≤ t) (h2 : t < time w (n + 1)) :
    count (points w) 0 t = n := by
  have hm := time_strictMono hw
  have : points w ∩ Ioc 0 t = (fun i => time w (i + 1)) '' (Finset.range n : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨⟨i, rfl⟩, -, hi⟩
      refine ⟨i, ?_, rfl⟩
      have := hm.lt_iff_lt.1 (hi.trans_lt h2)
      simp only [Finset.coe_range, mem_Iio]; omega
    · rintro ⟨i, hi, rfl⟩
      simp only [Finset.coe_range, mem_Iio] at hi
      refine ⟨⟨i, rfl⟩, ?_, (hm.monotone (by omega : i + 1 ≤ n)).trans h1⟩
      rw [← time_zero w]; exact hm (Nat.succ_pos i)
  rw [count, this, ncard_image_of_injective _ fun i j h => by simpa using hm.injective h,
    ncard_coe_finset, Finset.card_range]

/-- The facts about the first greedy bin of a sequence of positive gaps. -/
theorem size_facts (hw : ∀ n, 0 < w n) {j : ℕ} (hj : size w = j + 1) :
    time w (j + 1) ≤ len w ∧ len w < time w (j + 2) ∧ (0 < j → w 0 < 1 / 2) ∧
      ∀ i < j, time w (i + 2) ≤ (i + 1) / 2 := by
  obtain ⟨h1, h2⟩ := size_eq_succ.1 hj
  have ht : ∀ n, time w (n + 1) = w 0 + time (drop 1 w) n := fun n => by
    conv_lhs => rw [← push_drop w, time_push]
  have hs := add_state w
  have hl : len w = w 0 + state w + j / 2 := by rw [len, lenOf, hj, hs, Nat.add_sub_cancel]
  have hsmall : 0 < j → w 0 < 1 / 2 := fun h0 => by
    have h3 := h1 0 h0
    have h4 : time (drop 1 w) (0 + 1) = w 1 := by simp [time_succ, drop]
    rw [h4] at h3
    by_contra H
    have : state w = 0 := max_eq_left (by linarith)
    rw [this] at h3
    have := hw 1
    simp at h3; linarith
  refine ⟨?_, by rw [ht, hl]; linarith, hsmall, fun i hi => ?_⟩
  · rw [hl, ht]
    cases j with
    | zero => simpa using state_nonneg w
    | succ i =>
      have := h1 i (by omega)
      push_cast; linarith
  · have h3 := h1 i hi
    rw [ht]
    rw [max_eq_right (hsmall (by omega)).le] at hs
    linarith

/-- **The first greedy bin** of a sequence of positive gaps is the greedy bin of its points. -/
theorem isBin_first (hw : ∀ n, 0 < w n) (h0 : size w ≠ 0) :
    IsBin (points w) 0 (len w) (size w) := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨h1, h2, h3, h4⟩ := size_facts hw hj
  have hm := time_strictMono hw
  have hc : count (points w) 0 (len w) = size w := by rw [hj]; exact count_points hw h1 h2
  have hl : ((j : ℝ) + 1) / 2 ≤ len w := by
    rw [len, lenOf, hj]
    have := le_max_right (w 0) (1 / 2)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; linarith
  refine ⟨hc, ⟨by rw [hc]; omega, by rw [hc, hj]; push_cast; linarith⟩, fun t ht hf => ?_⟩
  have hex : ∃ n, t < time w (n + 1) := ⟨j + 1, ht.trans h2⟩
  classical
  set n := Nat.find hex with hn
  have hn2 : t < time w (n + 1) := Nat.find_spec hex
  have hnj : n ≤ j + 1 := Nat.find_min' hex (ht.trans h2)
  have hn1 : time w n ≤ t := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, time_zero]; exact hf.lt.le
    · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      rw [hi]
      exact not_lt.1 (Nat.find_min hex (show i < Nat.find hex by omega))
  have hcn := count_points hw hn1 hn2
  obtain ⟨hf1, hf2⟩ := hf
  rw [hcn] at hf1 hf2
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [hi] at hf2 hn2 hn1
  push_cast at hf2
  rcases Nat.lt_or_ge i j with hij | hij
  · linarith [h4 i hij]
  · have hij : i = j := by omega
    subst hij
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      have e : time w 1 = w 0 := by simp [time_succ]
      have e2 : len w = max (w 0) (1 / 2) := by simp [len, lenOf, hj]
      rw [e] at hn1
      rw [e2] at ht
      push_cast at hf2
      rcases le_total (w 0) (1 / 2) with h5 | h5
      · rw [max_eq_right h5] at ht; linarith
      · rw [max_eq_left h5] at ht; linarith
    · have e2 : len w = 1 / 2 + i / 2 := by
        rw [len, lenOf, hj, max_eq_right (h3 h).le, Nat.succ_eq_add_one, Nat.add_sub_cancel]
      rw [e2] at ht; linarith

theorem time_rest (w : ℕ → ℝ) (n : ℕ) :
    time (rest w) (n + 1) = time w (size w + 1 + n) - len w := by
  rw [rest, after, time_push]
  have : time w (size w + 1 + n) = time w (size w + 1) + time (drop (size w + 1) w) n := by
    simp only [time, drop, Finset.sum_range_add]
  rw [this]; ring

theorem rest_pos (hw : ∀ n, 0 < w n) (h0 : size w ≠ 0) (n : ℕ) : 0 < rest w n := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  cases n with
  | zero =>
    have := (size_facts hw hj).2.1
    rw [rest, after, push_zero, hj]; linarith
  | succ n => exact hw _

theorem points_rest (hw : ∀ n, 0 < w n) (h0 : size w ≠ 0) :
    points w ∩ Ioi (len w) = (len w + ·) '' points (rest w) := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨h1, h2, -⟩ := size_facts hw hj
  have hm := time_strictMono hw
  ext x
  constructor
  · rintro ⟨⟨i, rfl⟩, hi⟩
    have h3 := hm.lt_iff_lt.1 (h1.trans_lt hi)
    refine ⟨_, ⟨i - size w, rfl⟩, ?_⟩
    simp only [time_rest, show size w + 1 + (i - size w) = i + 1 by omega]; ring
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    simp only [time_rest]
    have e : len w + (time w (size w + 1 + i) - len w) = time w (size w + i + 1) := by
      rw [Nat.add_right_comm]; ring
    rw [e]
    exact ⟨⟨_, rfl⟩, h2.trans_le (hm.monotone (by omega))⟩

/-! ### All bins -/

/-- The gaps are positive and all greedy bins are finite. This holds almost surely. -/
def Good (w : ℕ → ℝ) : Prop := (∀ n, 0 < w n) ∧ ∀ n, binSize n w ≠ 0

theorem ae_good : ∀ᵐ w ∂gapLaw, Good w := ae_pos_gapLaw.and ae_binSize_ne_zero

theorem Good.later_pos (h : Good w) (n : ℕ) : ∀ i, 0 < later n w i := by
  induction n with
  | zero => exact h.1
  | succ n ih => rw [later_succ']; exact rest_pos ih (h.2 n)

theorem Good.points_later (h : Good w) (n : ℕ) :
    points w ∩ Ioi (cut n w) = (cut n w + ·) '' points (later n w) := by
  induction n with
  | zero =>
    simp only [cut_zero, later_zero, zero_add, image_id', inter_eq_left]
    rintro _ ⟨i, rfl⟩
    rw [mem_Ioi, ← time_zero w]
    exact time_strictMono h.1 (Nat.succ_pos i)
  | succ n ih =>
    have h1 : points w ∩ Ioi (cut (n + 1) w) =
        points w ∩ Ioi (cut n w) ∩ (cut n w + ·) '' Ioi (len (later n w)) := by
      rw [image_const_add_Ioi, inter_assoc, inter_eq_right.2 (Ioi_subset_Ioi
        (by linarith [half_le_len (later n w)])), cut_succ, binLen]
    rw [h1, ih, ← image_inter (add_right_injective _), points_rest (h.later_pos n) (h.2 n),
      image_image, later_succ', cut_succ, binLen]
    simp only [add_assoc]

/-- **The greedy bins of a sequence of gaps are the greedy bins of its points.** -/
theorem Good.isBin (h : Good w) (n : ℕ) :
    IsBin (points w) (cut n w) (cut (n + 1) w) (binSize n w) := by
  have h1 := (isBin_first (h.later_pos n) (h.2 n)).shift (cut n w)
  rw [add_zero, ← h.points_later n] at h1
  rw [cut_succ]
  refine h1.congr ?_
  rw [inter_assoc, inter_eq_right.2 fun x (hx : x ∈ Ioc _ _) => mem_Ioi.2 hx.1]

/-- The ends and the counts of the first `n` greedy bins. -/
def binList (w : ℕ → ℝ) (n : ℕ) : List (ℝ × ℕ) :=
  (List.range n).map fun i => (cut (i + 1) w, binSize i w)

theorem Good.bins (h : Good w) (n : ℕ) : Bins (points w) 0 (binList w n) (cut n w) := by
  induction n with
  | zero => simpa [binList] using Bins.nil (X := points w) 0
  | succ n ih =>
    rw [binList, List.range_succ, List.map_append]
    exact ih.append (.cons (h.isBin n) (.nil _))

theorem Good.upto (h : Good w) {T : ℝ} (hT : 0 ≤ T) :
    Upto (points w) T (binList w (number T w)) :=
  ⟨_, cut_number_le hT w, h.bins _, fun t c ht => by
    rw [ht.unique (h.isBin _) |>.1]; exact lt_cut_number T w⟩

theorem length_binList (w : ℕ → ℝ) (n : ℕ) : (binList w n).length = n := by simp [binList]

/-- The number of bins with `k` points in a list of bins. -/
def sizeCount (l : List (ℝ × ℕ)) (k : ℕ) : ℕ := l.countP fun p => p.2 = k

theorem sizeCount_binList (w : ℕ → ℝ) (T : ℝ) (k : ℕ) :
    sizeCount (binList w (number T w)) k = numberOf k T w := by
  have h : (sizeCount (binList w (number T w)) k : ℝ) = numberOf k T w := by
    rw [numberOf_eq]
    generalize number T w = n
    induction n with
    | zero => simp [binList, sizeCount]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, binList, List.range_succ, List.map_append, sizeCount,
        List.countP_append, Nat.cast_add]
      congr 1
      by_cases hk : binSize n w = k <;> simp [hk]
  exact_mod_cast h

/-- **Lemma 7 for the points.** Almost surely, for every `T` the list of the greedy bins up to `T`
exists, with about `√e / 2 * T` bins, and about `√e / 2 * sparse k * T` bins with `k` points. -/
theorem greedy_points : ∀ᵐ w ∂gapLaw, ∃ L : ℝ → List (ℝ × ℕ),
    (∀ T, 0 ≤ T → Upto (points w) T (L T)) ∧
    Tendsto (fun T => ((L T).length : ℝ) / T) atTop (𝓝 (√(Real.exp 1) / 2)) ∧
    ∀ k, 1 ≤ k → Tendsto (fun T => (sizeCount (L T) k : ℝ) / T) atTop
      (𝓝 (√(Real.exp 1) / 2 * sparse k)) := by
  filter_upwards [ae_good, greedy_lln] with w hw h
  refine ⟨fun T => binList w (number T w), fun T hT => hw.upto hT, ?_, fun k hk => ?_⟩
  · simpa only [length_binList] using h.1
  · simpa only [sizeCount_binList] using h.2 k hk

end TameBins.Greedy
