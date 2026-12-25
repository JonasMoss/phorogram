module

public import FreeCuts.NotchCuts

/-!
# One stage of the notched density

`Stage` lists what one stage of the construction in `oracle/notes/notched-density.md` must give:
flats, dips and ramps at their ends, and notches inside. The lemmas translate this into the
hypotheses of Lemmas 1 and 2 of the note.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts

/-- **One stage of the notched density**, for the sample size `n`. A flat `I` is the interval from
`I.1` to `I.2`, and the notch `j` is the interval from `(notch j).1` to `(notch j).2`. The number
`δ` is a lower bound for the lengths of the flats and of the dips at their ends. Only the field
`small` depends on `n`. The set `E` contains the ends of the dips. No observation may hit it. -/
structure Stage (f : ℝ → ℝ) (n : ℕ) (δ : ℝ) (E : Set ℝ) (flats : Finset (ℝ × ℝ))
    (notch : ℕ → ℝ × ℝ) : Prop where
  /-- `δ` is positive. -/
  pos : 0 < δ
  /-- The density is at most 3. -/
  le_three : ∀ x, f x ≤ 3
  /-- The flats lie in [0,1]. -/
  sub : ∀ I ∈ flats, 0 ≤ I.1 ∧ I.2 ≤ 1
  /-- Each flat has at least the length `δ`. -/
  long : ∀ I ∈ flats, δ ≤ I.2 - I.1
  /-- Two flats do not overlap. -/
  disj : ∀ I ∈ flats, ∀ J ∈ flats, I ≠ J → I.2 ≤ J.1 ∨ J.2 ≤ I.1
  /-- To the left of a flat there is a dip from `w` to `I.1` with `f = 0`, and to the left of the
  dip a ramp with `f ≥ 1` that has at least 1/8 of the length of the dip. -/
  dipLeft : ∀ I ∈ flats, I.1 ≠ 0 → ∃ w ∈ E, I.1 ∈ E ∧ δ ≤ I.1 - w ∧
    (∀ x ∈ Ioo w I.1, f x = 0) ∧ ∀ x ∈ Ioo (w - (I.1 - w) / 8) w, 1 ≤ f x
  /-- The same to the right of a flat. -/
  dipRight : ∀ I ∈ flats, I.2 ≠ 1 → ∃ w ∈ E, I.2 ∈ E ∧ δ ≤ w - I.2 ∧
    (∀ x ∈ Ioo I.2 w, f x = 0) ∧ ∀ x ∈ Ioo w (w + (w - I.2) / 8), 1 ≤ f x
  /-- The open notches are pairwise disjoint. -/
  notch_disj : Pairwise fun i j =>
    Disjoint (Ioo (notch i).1 (notch i).2) (Ioo (notch j).1 (notch j).2)
  /-- On a flat the distribution function is the identity outside the open notches. -/
  fix : ∀ I ∈ flats, ∀ x ∈ Icc I.1 I.2, (∀ j, x ∉ Ioo (notch j).1 (notch j).2) →
    ∫ t in (0 : ℝ)..x, f t = x
  /-- The notch `j` has at most the length `2^(-j-1) d²/(4n²)`, where `d` is its distance from the
  points `α + (i/c)(β - α)`, `0 ≤ i ≤ c`, `1 ≤ c ≤ n`, for all flats `[α, β]`. So it contains none
  of these points unless it is empty or a single point. -/
  small : ∀ I ∈ flats, ∀ c i j : ℕ, 1 ≤ c → c ≤ n → i ≤ c →
    ∀ x ∈ Icc (notch j).1 (notch j).2, (notch j).2 - (notch j).1 ≤
      (1 / 2) ^ (j + 1) * ((x - (I.1 + (i : ℝ) / c * (I.2 - I.1))) ^ 2 / (4 * n ^ 2))

namespace Notch

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {δ : ℝ} {flats : Finset (ℝ × ℝ)}
  {notch : ℕ → ℝ × ℝ} {I : ℝ × ℝ} {E : Set ℝ}

/-- The distribution function. -/
def cum (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, f t

theorem ii (hf : IsDensity f) (x y : ℝ) : IntervalIntegrable f volume x y :=
  hf.integrable.intervalIntegrable

theorem reg (hf : IsDensity f) (h3 : ∀ x, f x ≤ 3) : Reg f (cum f) := by
  have hi : ∀ x y, ∫ t in x..y, f t = cum f y - cum f x := fun x y =>
    (intervalIntegral.integral_interval_sub_left (ii hf 0 y) (ii hf 0 x)).symm
  refine ⟨hi, fun x y h => ?_, fun x y h => ?_, by simp [cum], hf.total⟩
  · have := intervalIntegral.integral_nonneg (μ := volume) h fun t _ => hf.nonneg t
    linarith [hi x y]
  · have := intervalIntegral.integral_mono_on h (ii hf x y)
      (intervalIntegrable_const (c := (3 : ℝ))) fun t _ => h3 t
    rw [hi, intervalIntegral.integral_const, smul_eq_mul] at this; linarith

/-- Where the density is at least 1, the distribution function has slope at least 1. -/
theorem ramp_ge (hf : IsDensity f) (h3 : ∀ x, f x ≤ 3) {a b x y : ℝ}
    (h : ∀ t ∈ Ioo a b, 1 ≤ f t) (ha : a ≤ x) (hxy : x ≤ y) (hb : y ≤ b) :
    y - x ≤ cum f y - cum f x := by
  have := intervalIntegral.integral_mono_on_of_le_Ioo hxy
    (intervalIntegrable_const (c := (1 : ℝ))) (ii hf x y)
    fun t ht => h t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
  rw [(reg hf h3).int, intervalIntegral.integral_const, smul_eq_mul] at this; linarith

/-- An observation that avoids the ends of a dip and the places with `f = 0` is not in the dip. -/
theorem not_mem_dip {a b x : ℝ} (h : ∀ t ∈ Ioo a b, f t = 0) (ha : a ∈ E) (hb : b ∈ E)
    (hx : f x ≠ 0 ∧ x ∉ E) : x ∉ Icc a b := fun hi =>
  hx.1 (h x ⟨lt_of_le_of_ne hi.1 fun e => hx.2 (e ▸ ha),
    lt_of_le_of_ne hi.2 fun e => hx.2 (e ▸ hb)⟩)

theorem dip_eq (hf : IsDensity f) (h3 : ∀ x, f x ≤ 3) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, f t = 0) : cum f a = cum f b := by
  have := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) (f := f)
    (g := fun _ => (0 : ℝ)) hab h
  rw [(reg hf h3).int, intervalIntegral.integral_zero] at this; linarith

section stage
variable (hf : IsDensity f) (hS : Stage f n δ E flats notch) (hn : 0 < n) (hI : I ∈ flats)
include hS hI

theorem lt_ends : I.1 < I.2 := by linarith [hS.pos, hS.long I hI]

/-- No notch with positive length contains one of the points `α + (i/c)(β - α)`. -/
theorem point_not_mem {c i : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n) (hi : i ≤ c) {j : ℕ} {y : ℝ}
    (hy : y ∈ Ioo (notch j).1 (notch j).2) :
    I.1 + (i : ℝ) / c * (I.2 - I.1) ∉ Icc (notch j).1 (notch j).2 := by
  intro h
  have := hS.small I hI c i j hc hcn hi _ h
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    mul_zero] at this
  linarith [hy.1, hy.2]

include hn

theorem left_not_mem' {j : ℕ} {y : ℝ} (hy : y ∈ Ioo (notch j).1 (notch j).2) :
    I.1 ∉ Icc (notch j).1 (notch j).2 := by
  simpa using point_not_mem hS hI (c := 1) (i := 0) le_rfl hn (by simp) hy

theorem right_not_mem' {j : ℕ} {y : ℝ} (hy : y ∈ Ioo (notch j).1 (notch j).2) :
    I.2 ∉ Icc (notch j).1 (notch j).2 := by
  simpa using point_not_mem hS hI (c := 1) (i := 1) le_rfl hn le_rfl hy

omit hn in
/-- `F` is the identity at the points `α + (i/c)(β - α)`. -/
theorem fix_point {c i : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n) (hi : i ≤ c) :
    cum f (I.1 + (i : ℝ) / c * (I.2 - I.1)) = I.1 + (i : ℝ) / c * (I.2 - I.1) := by
  have h0 : 0 < I.2 - I.1 := sub_pos.2 (lt_ends hS hI)
  have h1 : (i : ℝ) / c ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hc)]; exact_mod_cast hi
  have h2 : 0 ≤ (i : ℝ) / c := by positivity
  exact hS.fix I hI _ ⟨by nlinarith, by nlinarith⟩ fun j hj =>
    point_not_mem hS hI hc hcn hi hj (Ioo_subset_Icc_self hj)

theorem fix_left : cum f I.1 = I.1 := by
  simpa using fix_point hS hI (c := 1) (i := 0) le_rfl hn (by simp)

theorem fix_right : cum f I.2 = I.2 := by
  simpa using fix_point hS hI (c := 1) (i := 1) le_rfl hn le_rfl

theorem notch_le {c i : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n) (hi : i ≤ c) {j : ℕ} {x : ℝ}
    (hx : x ∈ Icc (notch j).1 (notch j).2)
    (h1 : |x - (I.1 + (i : ℝ) / c * (I.2 - I.1))| ≤ 1) :
    (notch j).2 - (notch j).1 ≤ |x - (I.1 + (i : ℝ) / c * (I.2 - I.1))| := by
  refine (hS.small I hI c i j hc hcn hi x hx).trans ?_
  rw [← sq_abs]
  have d0 := abs_nonneg (x - (I.1 + (i : ℝ) / c * (I.2 - I.1)))
  generalize |x - (I.1 + (i : ℝ) / c * (I.2 - I.1))| = d at *
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have a1 : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have a2 : d ^ 2 / (4 * n ^ 2) ≤ d ^ 2 := div_le_self (sq_nonneg d) (by nlinarith)
  calc (1 / 2 : ℝ) ^ (j + 1) * (d ^ 2 / (4 * n ^ 2)) ≤ 1 * d ^ 2 :=
        mul_le_mul a1 a2 (by positivity) zero_le_one
    _ ≤ d := by nlinarith

include hf

/-- Near the left end a flat keeps at least half of its mass. -/
theorem flat_left {r : ℝ} (hr : r ∈ Icc I.1 I.2) : (r - I.1) / 2 ≤ cum f r - I.1 := by
  by_cases h : ∃ j, r ∈ Ioo (notch j).1 (notch j).2
  · obtain ⟨j, hj⟩ := h
    have hu : I.1 < (notch j).1 := by
      by_contra hc
      exact left_not_mem' hS hn hI hj ⟨not_lt.1 hc, hr.1.trans hj.2.le⟩
    have e : cum f (notch j).1 = (notch j).1 :=
      hS.fix I hI _ ⟨hu.le, hj.1.le.trans hr.2⟩ (left_not_mem hS.notch_disj hj)
    have h1 := (reg hf hS.le_three).mono _ _ hj.1.le
    have hs := hS.sub I hI
    have h2 := notch_le hS hn hI (c := 1) (i := 0) le_rfl hn (by simp)
      (left_mem_Icc.2 (hj.1.trans hj.2).le)
    simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_mul, add_zero] at h2
    rw [abs_of_pos (sub_pos.2 hu)] at h2
    have := h2 (by linarith [hj.1, hr.2])
    linarith [hj.2]
  · push Not at h
    have : cum f r = r := hS.fix I hI r hr h
    linarith [hr.1]

/-- Near the right end a flat keeps at least half of its mass. -/
theorem flat_right {r : ℝ} (hr : r ∈ Icc I.1 I.2) : (I.2 - r) / 2 ≤ I.2 - cum f r := by
  by_cases h : ∃ j, r ∈ Ioo (notch j).1 (notch j).2
  · obtain ⟨j, hj⟩ := h
    have hu : (notch j).2 < I.2 := by
      by_contra hc
      exact right_not_mem' hS hn hI hj ⟨hj.1.le.trans hr.2, not_lt.1 hc⟩
    have e : cum f (notch j).2 = (notch j).2 :=
      hS.fix I hI _ ⟨hr.1.trans hj.2.le, hu.le⟩ (right_not_mem hS.notch_disj hj)
    have h1 := (reg hf hS.le_three).mono _ _ hj.2.le
    have hs := hS.sub I hI
    have h2 := notch_le hS hn hI (c := 1) (i := 1) le_rfl hn le_rfl
      (right_mem_Icc.2 (hj.1.trans hj.2).le)
    simp only [Nat.cast_one, div_one, one_mul, add_sub_cancel] at h2
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hu)] at h2
    have := h2 (by linarith [hj.2, hr.1])
    linarith [hj.1]
  · push Not at h
    have : cum f r = r := hS.fix I hI r hr h
    linarith [hr.2]

theorem gt_left {x : ℝ} (hx : I.1 < x) : I.1 < cum f x := by
  have h0 := lt_ends hS hI
  rcases le_total x I.2 with h | h
  · linarith [flat_left hf hS hn hI ⟨hx.le, h⟩]
  · linarith [flat_left hf hS hn hI ⟨h0.le, le_rfl⟩, (reg hf hS.le_three).mono _ _ h]

/-- `F` keeps the strict order at the points `α + (i/c)(β - α)`. -/
theorem lt_point {c i : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n) (hi : i ≤ c) (hi0 : 0 < i) {x : ℝ}
    (hx : x < I.1 + (i : ℝ) / c * (I.2 - I.1)) :
    cum f x < I.1 + (i : ℝ) / c * (I.2 - I.1) := by
  have h0 : 0 < I.2 - I.1 := sub_pos.2 (lt_ends hS hI)
  have h1 : (i : ℝ) / c ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hc)]; exact_mod_cast hi
  have h2 : 0 < (i : ℝ) / c := by positivity
  have hz : I.1 < I.1 + (i : ℝ) / c * (I.2 - I.1) := by nlinarith
  have hz' : I.1 + (i : ℝ) / c * (I.2 - I.1) ≤ I.2 := by nlinarith
  have hnot := fun j y => point_not_mem hS hI hc hcn hi (j := j) (y := y)
  generalize I.1 + (i : ℝ) / c * (I.2 - I.1) = z at *
  rcases lt_or_ge x I.1 with hl | hl
  · linarith [(reg hf hS.le_three).mono _ _ hl.le, fix_left hS hn hI]
  · by_cases h : ∃ j, x ∈ Ioo (notch j).1 (notch j).2
    · obtain ⟨j, hj⟩ := h
      have hw : (notch j).2 < z := by
        by_contra hc
        exact hnot j x hj ⟨(hj.1.trans hx).le, not_lt.1 hc⟩
      have e : cum f (notch j).2 = (notch j).2 :=
        hS.fix I hI _ ⟨hl.trans hj.2.le, hw.le.trans hz'⟩ (right_not_mem hS.notch_disj hj)
      linarith [(reg hf hS.le_three).mono _ _ hj.2.le]
    · push Not at h
      have : cum f x = x := hS.fix I hI x ⟨hl, hx.le.trans hz'⟩ h
      linarith

/-- The number of observations between the left end and such a point is the same for `X` and for
`F(X)`. -/
theorem cnt_eq (X : Fin n → ℝ) {c i : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n) (hi : i ≤ c) (hi0 : 0 < i) :
    cntIoo (fun k => cum f (X k)) I.1 (I.1 + (i : ℝ) / c * (I.2 - I.1)) =
      cntIoo X I.1 (I.1 + (i : ℝ) / c * (I.2 - I.1)) := by
  unfold cntIoo
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo]
  have hF := reg hf hS.le_three
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra h; linarith [hF.mono _ _ (not_lt.1 h), fix_left hS hn hI]
    · by_contra h; linarith [hF.mono _ _ (not_lt.1 h), fix_point hS hI hc hcn hi]
  · rintro ⟨h1, h2⟩
    exact ⟨gt_left hf hS hn hI h1, lt_point hf hS hn hI hc hcn hi hi0 h2⟩

/-- So the free places can be counted with `X`. -/
theorem meetings_eq (X : Fin n → ℝ) :
    meetings (fun k => cum f (X k)) I.1 I.2 = meetings X I.1 I.2 := by
  have e : cntIoo (fun k => cum f (X k)) I.1 I.2 = cntIoo X I.1 I.2 := by
    simpa using cnt_eq hf hS hn hI X (c := 1) (i := 1) le_rfl hn le_rfl one_pos
  unfold meetings
  rw [e]
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  rw [Finset.mem_Ioo] at hj
  have hcn : cntIoo X I.1 I.2 ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  rw [cnt_eq hf hS hn hI X (by omega) hcn hj.2.le hj.1]

/-- The dip at a left end. -/
theorem leftDip (hX : ∀ i, f (X i) ≠ 0 ∧ X i ∉ E) (h : I.1 ≠ 0) :
    ∃ w, LeftDip (cum f) X δ w I.1 I.2 := by
  obtain ⟨w, hwE, hIE, h1, h2, h3⟩ := hS.dipLeft I hI h
  have hw : w ≤ I.1 := by linarith [hS.pos]
  have e := fix_left hS hn hI
  exact ⟨w, hS.pos, h1, hS.long I hI, e, (dip_eq hf hS.le_three hw h2).trans e,
    fun x y ha hxy hb => ramp_ge hf hS.le_three h3 ha hxy hb,
    fun r hr => flat_left hf hS hn hI hr, fun i => not_mem_dip h2 hwE hIE (hX i)⟩

/-- The dip at a right end. -/
theorem rightDip (hX : ∀ i, f (X i) ≠ 0 ∧ X i ∉ E) (h : I.2 ≠ 1) :
    ∃ w, RightDip (cum f) X δ w I.1 I.2 := by
  obtain ⟨w, hwE, hIE, h1, h2, h3⟩ := hS.dipRight I hI h
  have hw : I.2 ≤ w := by linarith [hS.pos]
  have e := fix_right hS hn hI
  exact ⟨w, hS.pos, h1, hS.long I hI, e, (dip_eq hf hS.le_three hw h2).symm.trans e,
    fun x y ha hxy hb => ramp_ge hf hS.le_three h3 ha hxy hb,
    fun r hr => flat_right hf hS hn hI hr, fun i => not_mem_dip h2 hIE hwE (hX i)⟩

/-- No observation is at an end of a flat. -/
theorem ends_ne (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1 ∧ f (X i) ≠ 0 ∧ X i ∉ E) (i : Fin n) :
    X i ≠ I.1 ∧ X i ≠ I.2 := by
  constructor
  · by_cases h : I.1 = 0
    · rw [h]; exact (hX i).1.1.ne'
    · obtain ⟨w, hw⟩ := leftDip hf hS hn hI (fun i => (hX i).2) h
      exact (hw.fixed (reg hf hS.le_three)).ne i
  · by_cases h : I.2 = 1
    · rw [h]; exact (hX i).1.2.ne
    · obtain ⟨w, hw⟩ := rightDip hf hS hn hI (fun i => (hX i).2) h
      exact (hw.fixed (reg hf hS.le_three)).ne i

end stage
end Notch
end FreeCuts
