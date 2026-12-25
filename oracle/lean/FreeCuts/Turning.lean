module

public import FreeCuts.Balance
public import FreeCuts.TurningDraw

/-!
# At most one free cut per turning point

By balance, `f` takes the same value (its mean) somewhere in each of the two bins beside a free
knot. So `f` is not strictly monotone between these two places, and there is a turning point
between them. The places can be chosen once for each bin, so different free knots have different
turning points.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {p q z : Knot} {s u v : List Knot}

/-- `f` can change its direction in (0,1) only at the points of `T`: it is strictly increasing or
strictly decreasing on every interval inside (0,1) that has no point of `T` in its interior. -/
def TurnsOnlyAt (f : ℝ → ℝ) (T : Finset ℝ) : Prop :=
  ∀ a b, 0 < a → b < 1 → (∀ t ∈ T, t ∉ Ioo a b) →
    StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b)

/-! ## Values equal to the mean -/

/-- A density that is continuous on (0,1) takes its mean value inside every bin. -/
theorem exists_eq_mean (hf : Integrable f) (hc : ContinuousOn f (Ioo 0 1)) (h0 : 0 ≤ p.1)
    (h : p.1 < q.1) (h1 : q.1 ≤ 1) : ∃ c ∈ Ioo p.1 q.1, f c = mean f p q := by
  have hd (x : ℝ) (hx : x ∈ Ioo p.1 q.1) :
      HasDerivAt (fun t => ∫ y in p.1..t, f y) (f x) x := by
    have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt hx.1, hx.2.trans_le h1⟩
    exact intervalIntegral.integral_hasDerivAt_right hf.intervalIntegrable
      (hf.aestronglyMeasurable.stronglyMeasurableAtFilter)
      (hc.continuousAt (isOpen_Ioo.mem_nhds hx'))
  have cont : Continuous fun t => ∫ y in p.1..t, f y :=
    intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) _
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope _ f h cont.continuousOn hd
  exact ⟨c, hc, by simpa [mean] using e⟩

/-- A place between `p` and `q` at which `f` equals its mean, if there is one. -/
def place (f : ℝ → ℝ) (p q : Knot) : ℝ :=
  if h : ∃ c ∈ Ioo p.1 q.1, f c = mean f p q then h.choose else (p.1 + q.1) / 2

theorem place_mem (f : ℝ → ℝ) (h : p.1 < q.1) : place f p q ∈ Ioo p.1 q.1 := by
  unfold place
  split_ifs with hc
  · exact hc.choose_spec.1
  · constructor <;> linarith

theorem f_place (h : ∃ c ∈ Ioo p.1 q.1, f c = mean f p q) : f (place f p q) = mean f p q := by
  rw [place, dite_eq_left h]; exact h.choose_spec.2

/-- With a place `c` in each bin, and a point of `T` between the places beside each free knot, there
are at most `#T` free knots. -/
theorem freeKnots_le_card (T : Finset ℝ) (c : Knot → Knot → ℝ)
    (hc : ∀ p q : Knot, p.1 < q.1 → c p q ∈ Ioo p.1 q.1) (s : List Knot)
    (hs : s.IsChain fun p q => p.1 < q.1)
    (hT : ∀ u p z q v, s = u ++ p :: z :: q :: v → p.2 < z.2 → z.2 < q.2 →
      height n p z = height n z q → ∃ t ∈ T, c p z < t ∧ t < c z q) :
    freeKnots n s ≤ T.card := by
  have main (s : List Knot) (p q : Knot) (hs : (p :: q :: s).IsChain fun p q => p.1 < q.1)
      (hT : ∀ u a z b v, p :: q :: s = u ++ a :: z :: b :: v → a.2 < z.2 → z.2 < b.2 →
        height n a z = height n z b → ∃ t ∈ T, c a z < t ∧ t < c z b) :
      freeKnots n (p :: q :: s) ≤ (T.filter (c p q < ·)).card := by
    induction s generalizing p q with
    | nil => simp [freeKnots]
    | cons r s ih =>
      have ih := ih q r (List.isChain_cons_cons.1 hs).2
        fun u a z b v e => hT (p :: u) a z b v (by rw [e]; rfl)
      simp only [List.isChain_cons_cons] at hs
      have hlt : c p q < c q r := (hc p q hs.1).2.trans (hc q r hs.2.1).1
      have sub : T.filter (c q r < ·) ⊆ T.filter (c p q < ·) :=
        Finset.monotone_filter_right _ fun _ _ => hlt.trans
      rw [freeKnots]
      split_ifs with h
      · obtain ⟨t, ht, h1, h2⟩ := hT [] p q r s rfl h.1 h.2.1 h.2.2
        have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).2
          ⟨t, by simp [ht, h1], by simp [h2.le]⟩)
        omega
      · have := Finset.card_le_card sub; omega
  match s, hs, hT with
  | [], _, _ => simp [freeKnots]
  | [_], _, _ => simp [freeKnots]
  | p :: q :: s, hs, hT => exact (main s p q hs hT).trans (Finset.card_filter_le _ _)

theorem IsPartition.two_bins (h : IsPartition X (u ++ p :: z :: q :: v)) :
    0 ≤ p.1 ∧ p.1 < z.1 ∧ z.1 < q.1 ∧ q.1 ≤ 1 := by
  have h' : IsPartition X ((u ++ [p]) ++ z :: q :: v) := by simpa using h
  exact ⟨h.bin.1, h.bin.2.1, h'.bin.2.1, h'.bin.2.2.1⟩

/-- A strictly increasing function has different means on two adjacent bins. -/
theorem mean_lt_mean (hf : Integrable f) (hm : StrictMonoOn f (Ioo 0 1)) (h0 : 0 ≤ p.1)
    (h1 : p.1 < z.1) (h2 : z.1 < q.1) (h3 : q.1 ≤ 1) : mean f p z < mean f z q := by
  have hz : z.1 ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt h1, h2.trans_le h3⟩
  have i (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable
  have ic (a b : ℝ) : IntervalIntegrable (fun _ => f z.1) volume a b := intervalIntegrable_const
  have a := intervalIntegral.intervalIntegral_pos_of_pos_on ((ic _ _).sub (i p.1 z.1))
    (fun x hx => sub_pos.2 (hm ⟨h0.trans_lt hx.1, hx.2.trans hz.2⟩ hz hx.2)) h1
  have b := intervalIntegral.intervalIntegral_pos_of_pos_on ((i z.1 q.1).sub (ic _ _))
    (fun x hx => sub_pos.2 (hm hz ⟨hz.1.trans hx.1, hx.2.trans_le h3⟩ hx.1)) h2
  rw [intervalIntegral.integral_sub (ic _ _) (i _ _), intervalIntegral.integral_const,
    smul_eq_mul] at a
  rw [intervalIntegral.integral_sub (i _ _) (ic _ _), intervalIntegral.integral_const,
    smul_eq_mul] at b
  calc mean f p z < f z.1 := by rw [mean, div_lt_iff₀ (sub_pos.2 h1)]; linarith
    _ < mean f z q := by rw [mean, lt_div_iff₀ (sub_pos.2 h2)]; linarith

theorem mean_neg (f : ℝ → ℝ) (p q : Knot) : mean (fun x => -f x) p q = -mean f p q := by
  simp [mean, neg_div]

/-! ## The theorems -/

/-- **At most one free cut per turning point.** Let the density `f` be continuous on (0,1) and
change its direction only at the points of the finite set `T`. Then almost surely an optimal
histogram has at most `#T` places where two adjacent occupied bins have equal height. -/
theorem at_most_one_free_cut_per_turning_point (hf : IsDensity f)
    (hc : ContinuousOn f (Ioo 0 1)) (T : Finset ℝ) (hT : TurnsOnlyAt f T) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, ∀ s, IsOptimal f X s → freeKnots n s ≤ T.card := by
  filter_upwards [balance hf n] with X hX s hs
  refine freeKnots_le_card T (place f) (fun p q => place_mem f) s
    (hs.1.chain.imp fun _ _ h => h.1) ?_
  rintro u p z q v rfl c1 c2 hh
  obtain ⟨h0, h1, h2, h3⟩ := hs.1.two_bins
  have e1 := f_place (exists_eq_mean hf.integrable hc h0 h1 (h2.le.trans h3))
  have e2 := f_place (exists_eq_mean hf.integrable hc (h0.trans h1.le) h2 h3)
  have e : f (place f p z) = f (place f z q) := by rw [e1, e2, hX u p z q v hs c1 c2 hh]
  have m1 := place_mem f h1
  have m2 := place_mem f h2
  have hlt := m1.2.trans m2.1
  by_contra! hne
  rcases hT _ _ (h0.trans_lt m1.1) (m2.2.trans_le h3)
    (fun t ht ht' => (hne t ht ht'.1).not_gt ht'.2) with hm | hm
  · exact (hm (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt).ne e
  · exact (hm (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt).ne' e

/-- **Monotone densities.** If `f` is strictly monotone on (0,1), then almost surely no optimal
histogram has two adjacent occupied bins of equal height. (`f` need not be continuous.) -/
theorem adjacent_heights_ne_of_monotone (hf : IsDensity f)
    (hm : StrictMonoOn f (Ioo 0 1) ∨ StrictAntiOn f (Ioo 0 1)) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, ∀ u p z q v, IsOptimal f X (u ++ p :: z :: q :: v) →
      p.2 < z.2 → z.2 < q.2 → height n p z ≠ height n z q := by
  filter_upwards [balance hf n] with X hX u p z q v h c1 c2 hh
  have e := hX u p z q v h c1 c2 hh
  obtain ⟨h0, h1, h2, h3⟩ := h.1.two_bins
  rcases hm with hm | hm
  · exact (mean_lt_mean hf.integrable hm h0 h1 h2 h3).ne e
  · have := mean_lt_mean hf.integrable.neg hm.neg h0 h1 h2 h3
    refine this.ne ?_
    change mean (fun x => -f x) p z = mean (fun x => -f x) z q
    rw [mean_neg, mean_neg, e]

/-- **Monotone densities.** The same statement with the number of free cuts: it is zero. -/
theorem no_free_cut_of_monotone (hf : IsDensity f)
    (hm : StrictMonoOn f (Ioo 0 1) ∨ StrictAntiOn f (Ioo 0 1)) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, ∀ s, IsOptimal f X s → freeKnots n s = 0 := by
  filter_upwards [adjacent_heights_ne_of_monotone hf hm n] with X hX s hs
  refine Nat.le_zero.1 (freeKnots_le_card ∅ (place f) (fun p q => place_mem f) s
    (hs.1.chain.imp fun _ _ h => h.1) ?_)
  rintro u p z q v rfl c1 c2 hh
  exact absurd hh (hX u p z q v hs c1 c2)

/-- **The number of bins.** Almost surely: if all optimal partitions of the sample draw the same
histogram, then their numbers of occupied bins differ by at most the number of turning points.

The theorem does not say that the optimal histogram is unique. Two different histograms can be
equally good, and then the numbers of bins can differ by more. -/
theorem mMax_le_mMin_add_card (hf : IsDensity f) (hc : ContinuousOn f (Ioo 0 1)) (T : Finset ℝ)
    (hT : TurnsOnlyAt f T) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n,
      (∀ s s', IsOptimal f X s → IsOptimal f X s' → drawing n s =ᵐ[volume] drawing n s') →
      mMax f X ≤ mMin f X + T.card := by
  filter_upwards [at_most_one_free_cut_per_turning_point hf hc T hT n] with X hX hu
  by_cases h : ∃ s, IsOptimal f X s
  · obtain ⟨s, hs⟩ := h
    obtain ⟨s₁, h1, e1⟩ := hs.exists_mMax
    obtain ⟨s₂, h2, e2⟩ := hs.exists_mMin
    have := h1.1.bins_le_of_drawing h2.1 (hu s₁ s₂ h1 h2)
    have := hX s₁ h1
    omega
  · push Not at h
    simp [mMax, h]

end FreeCuts
