module

public import FreeCuts.SymmetricGeneral

/-!
# Symmetric densities

Draw two points from a symmetric density. Half of the time the best histogram cannot decide between
one bin and two.
-/

open MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace FreeCuts

variable {f : ℝ → ℝ} {X : Fin 2 → ℝ} {s : List Knot} {κ : ℝ}

section two
variable (hf : IsDensity f) (hh : ∫ x in (0 : ℝ)..1 / 2, f x = 1 / 2)
  (hκ : ∀ x ∈ Icc (0 : ℝ) 1, |f x - 1| ≤ κ) (k1 : 16 * κ ^ 2 ≤ 3)
  (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1) (hl : ∃ i, X i < 1 / 2) (hr : ∃ i, 1 / 2 < X i)
include hf hh hκ k1 hX hl hr

omit hX in
/-- With one observation on each side of 1/2 no histogram beats the constant 1, for
`κ ≤ √3/4 = 0.433`. -/
theorem loss_ge_two (h : IsPartition X s) : -1 ≤ loss f 2 s := by
  have k0 : 0 ≤ κ := (abs_nonneg _).trans (hκ 0 (by simp))
  have k2 : κ ≤ 1 / 2 := by nlinarith
  let F : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, f x
  have F0 : F 0 = 0 := intervalIntegral.integral_same
  have F1 : F 1 = 1 := hf.total
  have Fh : F (1 / 2) = 1 / 2 := hh
  have eF : ∀ a b, ∫ x in a..b, f x = F b - F a := fun a b =>
    (intervalIntegral.integral_interval_sub_left hf.integrable.intervalIntegrable
      hf.integrable.intervalIntegrable).symm
  have B : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      (1 - κ) * (b - a) ≤ F b - F a ∧ F b - F a ≤ (1 + κ) * (b - a) := by
    intro a b h1 h2 h3
    have := abs_le.1 (mass_close hf hκ h1 h2 h3)
    rw [eF] at this
    constructor <;> linarith [this.1, this.2]
  have left : ∀ z ∈ s, z.2 = 0 → z.1 < 1 / 2 := by
    intro z hz h0
    obtain ⟨i, hi⟩ := hl
    have := (h.count z hz).1
    rw [h0, Nat.le_zero, below, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    exact (not_lt.1 (this (Finset.mem_univ i))).trans_lt hi
  have right : ∀ z ∈ s, z.2 = 2 → 1 / 2 < z.1 := by
    intro z hz h0
    obtain ⟨i, hi⟩ := hr
    have := (h.count z hz).2
    by_contra hc
    have : upto X z.1 < Fintype.card (Fin 2) :=
      Finset.card_lt_univ_of_notMem (x := i) (by simp; linarith [not_lt.1 hc])
    simp at this; omega
  have box : ∀ z ∈ s, 0 ≤ z.1 ∧ z.1 ≤ 1 := fun z hz => h.knot_bounds hz
  obtain ⟨t, rfl, ho, hlast⟩ := h.shape
  rcases loss_from_zero (f := f) t _ ho rfl (by rw [hlast]) with
    ⟨a, ha, b, hb, a2, b2, hab, e⟩ |
    ⟨a, ha, b, hb, c, hc, d, hd, a2, b2, c2, d2, hab, hbc, hcd, e⟩
  · rw [e, binLoss_both hab (by omega), eF, le_div_iff₀ (sub_pos.2 hab)]
    have h1 := (B 0 a.1 le_rfl (box a ha).1 (by linarith [(box b hb).2])).1
    have h2 := (B b.1 1 (box b hb).1 (box b hb).2 le_rfl).1
    nlinarith [(box a ha).1, (box b hb).2]
  · rw [e, binLoss_one hab (by omega), binLoss_one hcd (by omega), eF, eF]
    have ha1 := left a ha a2
    have hd1 := right d hd d2
    have a0 := (box a ha).1
    have d1 := (box d hd).2
    have B1 := B 0 a.1 le_rfl a0 (by linarith)
    have B2 := B d.1 1 (by linarith) d1 le_rfl
    have B3 := B b.1 c.1 (by linarith) hbc (by linarith)
    rcases lt_or_ge (1 / 2) b.1 with hb1 | hb1
    · -- the first bin reaches over the centre
      have B4 := B (1 / 2) b.1 (by norm_num) hb1.le (by linarith)
      have B5 := B a.1 (1 / 2) a0 ha1.le (by norm_num)
      have := cross_ineq (κ := κ) (a := 1 / 2 - a.1) (g := b.1 - 1 / 2) (m := F b.1 - 1 / 2)
        (m' := 1 / 2 - F a.1) (h := d.1 - c.1) (P := F d.1 - F c.1) k0 k1 (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      convert this using 3 <;> ring
    rcases lt_or_ge c.1 (1 / 2) with hc1 | hc1
    · -- the second bin reaches over the centre
      have B4 := B c.1 (1 / 2) (by linarith) hc1.le (by norm_num)
      have B5 := B (1 / 2) d.1 (by norm_num) hd1.le d1
      have := cross_ineq (κ := κ) (a := d.1 - 1 / 2) (g := 1 / 2 - c.1) (m := 1 / 2 - F c.1)
        (m' := F d.1 - 1 / 2) (h := b.1 - a.1) (P := F b.1 - F a.1) k0 k1 (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      rw [add_comm]
      convert this using 3 <;> ring
    · -- one bin on each side
      have B4 := B b.1 (1 / 2) (by linarith) hb1 (by norm_num)
      have B5 := B (1 / 2) c.1 (by norm_num) hc1 (by linarith)
      have h1 : -(1 / 2) ≤ (1 / 4 - (F b.1 - F a.1)) / (b.1 - a.1) := by
        rw [le_div_iff₀ (sub_pos.2 hab)]
        nlinarith [mul_nonneg (sub_nonneg.2 k2) a0, mul_nonneg (sub_nonneg.2 k2) (sub_nonneg.2 hb1)]
      have h2 : -(1 / 2) ≤ (1 / 4 - (F d.1 - F c.1)) / (d.1 - c.1) := by
        rw [le_div_iff₀ (sub_pos.2 hcd)]
        nlinarith [mul_nonneg (sub_nonneg.2 k2) (sub_nonneg.2 d1),
          mul_nonneg (sub_nonneg.2 k2) (sub_nonneg.2 hc1)]
      linarith

/-- With one observation on each side of 1/2 the best histogram has one bin or two. -/
theorem one_or_two : mMin f X = 1 ∧ mMax f X = 2 := by
  have p1 := isPartition_single hX
  have low := fun s h => loss_ge_two (s := s) hf hh hκ k1 hl hr h
  have o1 : IsOptimal f X [(0, 0), (1, 2)] := by
    refine ⟨p1, fun s hs => ?_⟩
    rw [p1.loss_eq two_pos hf, excess_single two_pos]
    linarith [low s hs]
  have c1 : below X (1 / 2) ≤ 1 := by
    obtain ⟨i, hi⟩ := hr
    have : below X (1 / 2) < Fintype.card (Fin 2) :=
      Finset.card_lt_univ_of_notMem (x := i) (by simp only [Finset.mem_filter]; grind)
    simp at this ⊢; omega
  have c2 : 1 ≤ upto X (1 / 2) := by
    obtain ⟨i, hi⟩ := hl
    exact Finset.card_pos.2 ⟨i, by simp only [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hi.le⟩⟩
  have p2 : IsPartition X ([] ++ (0, 0) :: ((1 / 2 : ℝ), 1) :: (1, 2) :: []) :=
    IsPartition.insert (u := []) (v := []) p1 (by norm_num) (by norm_num) ⟨c1, c2⟩
  have o2 : IsOptimal f X ([] ++ (0, 0) :: ((1 / 2 : ℝ), 1) :: (1, 2) :: []) := by
    refine o1.of_le p2 ?_
    rw [p1.loss_eq two_pos hf, p2.loss_eq two_pos hf, excess_single two_pos]
    norm_num [excess, binExcess, dev]
  constructor
  · obtain ⟨s, hs, hb⟩ := o1.exists_mMin
    have h1 := o1.mMin_le
    have h2 : bins [((0 : ℝ), 0), (1, 2)] = 1 := by simp [bins]
    have h3 : bins s ≠ 0 := by
      intro h0
      obtain ⟨t, rfl, ho, hlast⟩ := hs.1.shape
      have h4 := bins_succ _ _ ho
      have h5 : ({0, 2} : Finset ℕ) ⊆ counts ((0, 0) :: t) := by
        refine Finset.insert_subset (mem_counts.2 ⟨(0, 0), by simp, rfl⟩)
          (Finset.singleton_subset_iff.2 (mem_counts.2 ⟨(1, 2), ?_, rfl⟩))
        rw [← hlast]; exact List.getLast_mem _
      have h6 := Finset.card_le_card h5
      rw [Finset.card_pair (by norm_num)] at h6
      omega
    omega
  · obtain ⟨s, hs, hb⟩ := o1.exists_mMax
    have h1 := o2.le_mMax
    have h2 : bins ([] ++ ((0 : ℝ), 0) :: ((1 / 2 : ℝ), 1) :: (1, 2) :: []) = 2 := by simp [bins]
    have := hs.1.bins_le; omega

end two

/-! ## Main theorems -/

/-- **Two points from a symmetric density.** Let `f` be symmetric about 1/2 with `|f - 1| ≤ 2/5`.
If the two observations fall on different sides of 1/2, which has probability 1/2, then the single
bin and the two halves of [0,1] are both best histograms. -/
theorem symmetric_two (hf : IsDensity f) (hs : ∀ x, f (1 - x) = f x)
    (hκ : ∀ x ∈ Icc (0 : ℝ) 1, |f x - 1| ≤ 2 / 5) :
    1 / 2 ≤ sampleLaw f 2 {X | mMin f X = 1 ∧ mMax f X = 2} := by
  have hh := half_mass hf hs
  have hh' : ∫ x in (1 / 2 : ℝ)..1, f x = 1 / 2 := by
    have := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := f)
      (a := (0 : ℝ)) (b := 1 / 2) (c := 1) hf.integrable.intervalIntegrable
      hf.integrable.intervalIntegrable
    rw [hf.total] at this; linarith
  let L : Set ℝ := Ioo 0 (1 / 2)
  let R : Set ℝ := Ioo (1 / 2) 1
  let A : Set (Fin 2 → ℝ) := {X | ∀ i, X i ∈ (![L, R] : Fin 2 → Set ℝ) i}
  let B : Set (Fin 2 → ℝ) := {X | ∀ i, X i ∈ (![R, L] : Fin 2 → Set ℝ) i}
  have mL := law_Ioo hf (a := 0) (b := 1 / 2) (by norm_num)
  have mR := law_Ioo hf (a := 1 / 2) (b := 1) (by norm_num)
  rw [hh] at mL; rw [hh'] at mR
  have q : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have mA : sampleLaw f 2 A = ENNReal.ofReal (1 / 4) := by
    rw [law_box hf, Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mL, mR, q]
  have mB : sampleLaw f 2 B = ENNReal.ofReal (1 / 4) := by
    rw [law_box hf, Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mL, mR, q]
  have hB : MeasurableSet B := by
    have : B = ⋂ i, (fun X : Fin 2 → ℝ => X i) ⁻¹' (![R, L] : Fin 2 → Set ℝ) i := by
      ext X; simp [B]
    rw [this]
    refine MeasurableSet.iInter fun i => measurable_pi_apply i ?_
    fin_cases i
    exacts [measurableSet_Ioo, measurableSet_Ioo]
  have hd : Disjoint A B := by
    rw [Set.disjoint_left]; intro X h1 h2
    have a1 : X 0 ∈ L := h1 0
    have a2 : X 0 ∈ R := h2 0
    exact lt_asymm a1.2 a2.1
  have key : ∀ X : Fin 2 → ℝ, ∀ i j, X i ∈ L → X j ∈ R → (∀ k, k = i ∨ k = j) →
      mMin f X = 1 ∧ mMax f X = 2 := by
    intro X i j h1 h2 h3
    refine one_or_two hf hh hκ (by norm_num) (fun k => ?_) ⟨i, h1.2⟩ ⟨j, h2.1⟩
    rcases h3 k with rfl | rfl
    · exact ⟨h1.1.le, by linarith [h1.2]⟩
    · exact ⟨by linarith [h2.1], h2.2.le⟩
  calc (1 / 2 : ℝ≥0∞) = sampleLaw f 2 (A ∪ B) := by
        rw [measure_union hd hB, mA, mB, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        rw [show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by norm_num, ENNReal.ofReal_div_of_pos two_pos]; simp
    _ ≤ _ := measure_mono fun X hX => by
        rcases hX with hX | hX
        · exact key X 0 1 (hX 0) (hX 1) (by decide)
        · exact key X 1 0 (hX 1) (hX 0) (by decide)

/-- Half of the time the best histogram cannot decide between one bin and two. -/
theorem symmetric_two_ne (hf : IsDensity f) (hs : ∀ x, f (1 - x) = f x)
    (hκ : ∀ x ∈ Icc (0 : ℝ) 1, |f x - 1| ≤ 2 / 5) :
    1 / 2 ≤ sampleLaw f 2 {X | mMin f X ≠ mMax f X} :=
  (symmetric_two hf hs hκ).trans (measure_mono fun X hX => by
    have := hX.1; have := hX.2; simp only [mem_ofPred_eq]; omega)

/-- The density `1 + κ cos 2πx` on [0,1]. -/
def wave (κ : ℝ) : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun x => 1 + κ * Real.cos (2 * Real.pi * x)

theorem wave_close (κ : ℝ) : ∀ x ∈ Icc (0 : ℝ) 1, |wave κ x - 1| ≤ |κ| := by
  intro x hx
  rw [wave, indicator_of_mem hx, add_sub_cancel_left, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem isDensity_wave (h : |κ| ≤ 1) : IsDensity (wave κ) where
  meas := Measurable.indicator (by fun_prop) measurableSet_Icc
  nonneg x := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · linarith [(abs_le.1 ((wave_close κ x hx).trans h)).1]
    · exact (indicator_of_notMem hx _).ge
  outside x hx := indicator_of_notMem hx _
  integrable := (integrable_indicator_iff measurableSet_Icc).2
    (Continuous.integrableOn_Icc (by fun_prop))
  total := by
    have : ∫ x in (0 : ℝ)..1, wave κ x =
        ∫ x in (0 : ℝ)..1, (1 + κ * Real.cos (2 * Real.pi * x)) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le zero_le_one] at hx; exact indicator_of_mem hx _
    rw [this, intervalIntegral.integral_add (by simp)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) (by positivity)]
    simp

theorem wave_symm (κ x : ℝ) : wave κ (1 - x) = wave κ x := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · have hx' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [wave, indicator_of_mem hx, indicator_of_mem hx']
    rw [show 2 * Real.pi * (1 - x) = 2 * Real.pi - 2 * Real.pi * x by ring, Real.cos_two_pi_sub]
  · rw [wave, indicator_of_notMem hx, indicator_of_notMem fun h => hx
      ⟨by linarith [h.2], by linarith [h.1]⟩]

/-- **Example.** Two points from `1 + κ cos 2πx`, `|κ| ≤ 2/5`: half of the time the best histogram
may have one bin or two. -/
theorem wave_two (h : |κ| ≤ 2 / 5) :
    1 / 2 ≤ sampleLaw (wave κ) 2 {X | mMin (wave κ) X = 1 ∧ mMax (wave κ) X = 2} :=
  symmetric_two (isDensity_wave (h.trans (by norm_num))) (wave_symm κ) fun x hx =>
    (wave_close κ x hx).trans h

/-- **Symmetric densities and even sample sizes.** If `f` is symmetric about 1/2 and
`|f - 1| ≤ 1/(80 m²)`, then with positive probability the best histogram of `2m` observations may
have one bin or two. -/
theorem symmetric_even {m : ℕ} (hm : 0 < m) (hf : IsDensity f) (hs : ∀ x, f (1 - x) = f x)
    (hκ : ∀ x ∈ Icc (0 : ℝ) 1, |f x - 1| ≤ 1 / (80 * m ^ 2)) :
    0 < sampleLaw f (2 * m) {X | mMin f X = 1 ∧ mMax f X = 2} := by
  have e : ((m : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) = 1 / 2 := by
    have : (m : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  refine tie_pos hm (by omega) hf (fun x hx => (hκ x hx).trans_eq ?_) (by rw [e, half_mass hf hs])
  push_cast; ring

end FreeCuts
