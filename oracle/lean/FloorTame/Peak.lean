import PrunedTree.AnyTree

/-! # What a set of small mass can hold of ∫f²

`peak f t` is the largest value of ∫f² over a set A in [0,1] with ∫f ≤ t over A. For a density with poles and small t
the best A is the part next to the poles with mass t. So with t = log n / n this is of the order of Fₙ in Theorem 14 of
`oracle/entries/roughness.md`. The definition needs no list of the poles. For a bounded f it is at most t sup f. -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.PrunedTree.FloorTame
open TameRisk (L2Dens)

variable {f : ℝ → ℝ} {s t H : ℝ} {A : Set ℝ}

/-- The values of ∫f² over the measurable sets in (0,1] on which f has at most the mass t. -/
def held (f : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {v | ∃ A ⊆ Ioc (0:ℝ) 1, MeasurableSet A ∧ ∫ x in A, f x ≤ t ∧ v = ∫ x in A, f x ^ 2}

/-- The most of ∫f² that a set of mass t can hold. -/
def peak (f : ℝ → ℝ) (t : ℝ) : ℝ := sSup (held f t)

theorem held_bdd (h : L2Dens f) : BddAbove (held f t) := by
  refine ⟨∫ x in Ioc (0:ℝ) 1, f x ^ 2, ?_⟩
  rintro _ ⟨A, hA, -, -, rfl⟩
  exact setIntegral_mono_set h.int_two (ae_of_all _ fun x => sq_nonneg _) (ae_of_all _ hA)

theorem le_peak (h : L2Dens f) (hA : A ⊆ Ioc 0 1) (hm : MeasurableSet A) (ht : ∫ x in A, f x ≤ t) :
    ∫ x in A, f x ^ 2 ≤ peak f t := le_csSup (held_bdd h) ⟨A, hA, hm, ht, rfl⟩

theorem peak_le (ht : 0 ≤ t) {b : ℝ}
    (hb : ∀ A ⊆ Ioc (0:ℝ) 1, MeasurableSet A → ∫ x in A, f x ≤ t → ∫ x in A, f x ^ 2 ≤ b) : peak f t ≤ b := by
  refine csSup_le ⟨_, ∅, empty_subset _, MeasurableSet.empty, by simpa using ht, rfl⟩ ?_
  rintro _ ⟨A, hA, hm, h1, rfl⟩
  exact hb A hA hm h1

theorem peak_mono (h : L2Dens f) (hs : 0 ≤ s) (hst : s ≤ t) : peak f s ≤ peak f t :=
  peak_le hs fun _ hA hm h1 => le_peak h hA hm (h1.trans hst)

/-- A set of mass at least t has a part of mass t, which is its part up to some point. -/
theorem part_mass (h : L2Dens f) (hA : A ⊆ Ioc 0 1) (ht : 0 ≤ t) (h1 : t ≤ ∫ x in A, f x) (hm : MeasurableSet A) :
    ∃ a, ∫ x in A ∩ Iic a, f x = t := by
  have hi : Integrable (A.indicator f) := (integrable_indicator_iff hm).mpr (h.int_one.mono_set hA)
  have hc := intervalIntegral.continuous_primitive (fun a b => hi.intervalIntegrable (a := a) (b := b)) 0
  have e {a : ℝ} (ha : 0 ≤ a) : ∫ x in (0:ℝ)..a, A.indicator f x = ∫ x in A ∩ Iic a, f x := by
    rw [intervalIntegral.integral_of_le ha, setIntegral_indicator hm]
    congr 2
    ext x; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨(hA h1).1, h2⟩, h1⟩
  have e1 : A ∩ Iic 1 = A := inter_eq_left.mpr fun x hx => (hA hx).2
  have h2 := intermediate_value_Icc zero_le_one hc.continuousOn (show t ∈ Icc _ _ from ⟨by simpa using ht, by
    simp only [e zero_le_one, e1]; exact h1⟩)
  obtain ⟨a, ha, h3⟩ := h2
  exact ⟨a, (e ha.1).symm.trans h3⟩

/-- Twice the mass holds at most twice as much. -/
theorem peak_two (h : L2Dens f) (ht : 0 ≤ t) : peak f (2*t) ≤ 2 * peak f t := by
  refine peak_le (by linarith) fun A hA hm h1 => ?_
  have h0 : 0 ≤ peak f t := by simpa using le_peak h (empty_subset _) MeasurableSet.empty (by simpa using ht)
  rcases le_total t (∫ x in A, f x) with h2 | h2
  · obtain ⟨a, ha⟩ := part_mass h hA ht h2 hm
    have hm' := hm.inter (measurableSet_Iic (a := a))
    have s1 := integral_inter_add_sdiff (f := f) (μ := volume) (s := A) measurableSet_Iic (h.int_one.mono_set hA) (t := Iic a)
    have s2 := integral_inter_add_sdiff (f := fun x => f x ^ 2) (μ := volume) (s := A) measurableSet_Iic
      (h.int_two.mono_set hA) (t := Iic a)
    have b1 := le_peak h (inter_subset_left.trans hA) hm' ha.le
    have b2 := le_peak h (sdiff_subset.trans hA) (hm.diff (measurableSet_Iic (a := a))) (t := t) (by linarith)
    linarith
  · linarith [le_peak h hA hm h2]

theorem peak_pow (h : L2Dens f) (ht : 0 ≤ t) (k : ℕ) : peak f (2^k*t) ≤ 2^k * peak f t := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc _ = peak f (2*(2^k*t)) := by congr 1; ring
      _ ≤ 2 * peak f (2^k*t) := peak_two h (by positivity)
      _ ≤ 2 * (2^k * peak f t) := by gcongr
      _ = _ := by ring

/-- A multiple of the mass costs only a factor. -/
theorem peak_mul (h : L2Dens f) (c : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ t, 0 ≤ t → ∀ s, 0 ≤ s → s ≤ c*t → peak f s ≤ C * peak f t := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt c (one_lt_two (α := ℝ))
  exact ⟨2^k, by positivity, fun t ht s hs hst =>
    (peak_mono h hs (hst.trans (by gcongr))).trans (peak_pow h ht k)⟩

/-- A set of mass t holds at least t²/4. -/
theorem sq_mass (h : L2Dens f) (hA : A ⊆ Ioc 0 1) (h1 : ∫ x in A, f x = t) :
    t^2/4 ≤ ∫ x in A, f x ^ 2 := by
  have i1 := h.int_one.mono_set hA
  have i2 := h.int_two.mono_set hA
  have hv : volume.real A ≤ 1 := by
    have := measureReal_mono (μ := volume) hA (by simp)
    simpa using this
  have hf : volume A ≠ ⊤ := ((measure_mono hA).trans_lt (by simp)).ne
  have i3 : IntegrableOn (fun _ => t^2/4) A := integrableOn_const hf
  have h2 : ∫ x in A, t * f x ≤ ∫ x in A, (f x ^ 2 + t^2/4) :=
    integral_mono (i1.const_mul t) (i2.add i3) fun x => by nlinarith [sq_nonneg (f x - t/2)]
  rw [integral_const_mul, h1, integral_add i2 i3, setIntegral_const, smul_eq_mul] at h2
  nlinarith [sq_nonneg t]

theorem peak_pos (h : L2Dens f) (ht : 0 < t) (ht1 : t ≤ 1) : 0 < peak f t := by
  have e : ∫ x in Ioc (0:ℝ) 1, f x = 1 := by rw [← intervalIntegral.integral_of_le zero_le_one]; exact h.mass
  obtain ⟨a, ha⟩ := part_mass h subset_rfl ht.le (ht1.trans_eq e.symm) measurableSet_Ioc
  have h1 := sq_mass h inter_subset_left ha
  have h2 := le_peak h inter_subset_left (measurableSet_Ioc.inter measurableSet_Iic) ha.le
  have : 0 < t^2/4 := by positivity
  linarith

/-- **Above the height 2 peak(t)/t** f has at most the mass t. -/
theorem above_mass (h : L2Dens f) (ht : 0 < t) (ht1 : t ≤ 1) (hH : H = 2*peak f t/t) :
    ∫ x in Ioc 0 1 ∩ {x | H < f x}, f x ≤ t := by
  by_contra! hc
  have hp := peak_pos h ht ht1
  have hm : MeasurableSet (Ioc (0:ℝ) 1 ∩ {x | H < f x}) :=
    measurableSet_Ioc.inter (measurableSet_lt measurable_const h.meas)
  obtain ⟨a, ha⟩ := part_mass h inter_subset_left ht.le hc.le hm
  have hs : Ioc (0:ℝ) 1 ∩ {x | H < f x} ∩ Iic a ⊆ Ioc 0 1 := inter_subset_left.trans inter_subset_left
  have hm' := hm.inter (measurableSet_Iic (a := a))
  have h1 := le_peak h hs hm' ha.le
  have h2 : ∫ x in Ioc (0:ℝ) 1 ∩ {x | H < f x} ∩ Iic a, H * f x ≤
      ∫ x in Ioc (0:ℝ) 1 ∩ {x | H < f x} ∩ Iic a, f x ^ 2 := by
    refine setIntegral_mono_on ((h.int_one.mono_set hs).const_mul H) (h.int_two.mono_set hs) hm' fun x hx => ?_
    have : H < f x := hx.1.2
    nlinarith [h.nonneg x]
  have e : H*t = 2*peak f t := by rw [hH, div_mul_cancel₀ _ ht.ne']
  rw [integral_const_mul, ha] at h2
  linarith

/-- A bound with any height H. -/
theorem peak_le_height (h : L2Dens f) (ht : 0 ≤ t) (hH : 0 ≤ H) :
    peak f t ≤ (∫ x in Ioc 0 1 ∩ {x | H < f x}, f x ^ 2) + H*t := by
  refine peak_le ht fun A hA hm h1 => ?_
  have hmH : MeasurableSet {x | H < f x} := measurableSet_lt measurable_const h.meas
  have s2 := integral_inter_add_sdiff (f := fun x => f x ^ 2) (μ := volume) (s := A) hmH (h.int_two.mono_set hA)
  have b1 : ∫ x in A ∩ {x | H < f x}, f x ^ 2 ≤ ∫ x in Ioc 0 1 ∩ {x | H < f x}, f x ^ 2 :=
    setIntegral_mono_set (h.int_two.mono_set inter_subset_left) (ae_of_all _ fun x => sq_nonneg _)
      (ae_of_all _ (inter_subset_inter_left _ hA))
  have hs : A \ {x | H < f x} ⊆ Ioc 0 1 := sdiff_subset.trans hA
  have b2 : ∫ x in A \ {x | H < f x}, f x ^ 2 ≤ H*t := by
    calc _ ≤ ∫ x in A \ {x | H < f x}, H * f x := by
          refine setIntegral_mono_on (h.int_two.mono_set hs) ((h.int_one.mono_set hs).const_mul H) (hm.diff hmH) fun x hx => ?_
          have : f x ≤ H := not_lt.mp hx.2
          nlinarith [h.nonneg x]
      _ = H * ∫ x in A \ {x | H < f x}, f x := integral_const_mul _ _
      _ ≤ H*t := by
          gcongr
          exact (setIntegral_mono_set (h.int_one.mono_set hA) (ae_of_all _ h.nonneg) (ae_of_all _ sdiff_subset)).trans h1
  linarith

end OracleCount.PrunedTree.FloorTame
