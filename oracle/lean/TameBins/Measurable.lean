module

public import TameBins.LinksMove

/-!
# The counts are measurable

For a sample without ties the best contents can be found from countably many histograms: those with
knots at rational places and at the ends of `D`. For each list of knots it is a measurable event
that it is a histogram of the sample. So `least` and `greatest` agree with measurable functions for
almost every sample. No condition on the shape of `f` is needed.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins
open FreeCuts (Knot below upto loss)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s : List Knot}

theorem measurableSet_isHist (D : Set ℝ) (s : List Knot) :
    MeasurableSet {X : Fin n → ℝ | IsHist D X s} := by
  have e : {X : Fin n → ℝ | IsHist D X s} =
      {_X | Steps s ∧ (∃ p, s.head? = some p ∧ p.2 = 0) ∧ (∃ q, s.getLast? = some q ∧ q.2 = n) ∧
        ∀ p ∈ s, p.1 ∈ D} ∩
      ⋂ p ∈ {p | p ∈ s}, {X | below X p.1 ≤ p.2 ∧ p.2 ≤ upto X p.1} := by
    ext X
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨⟨h.chain, h.first, h.last, h.place⟩, h.count⟩,
      fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩⟩
  rw [e]
  refine (MeasurableSet.const _).inter (.biInter (List.finite_toSet s).countable fun p _ => ?_)
  exact (measurableSet_le (FreeCuts.measurable_below _) measurable_const).inter
    (measurableSet_le measurable_const (FreeCuts.measurable_upto _))

/-- Lists of knots at rational places and at the ends of `D`. -/
abbrev Rational (D : Set ℝ) : Type := List (places D × ℕ)

instance (D : Set ℝ) : Countable (places D) := (countable_places D).to_subtype

/-- The list of knots. -/
def Rational.knots (s : Rational D) : List Knot := s.map fun a => ((a.1 : ℝ), a.2)

theorem exists_rational (h : ∀ p ∈ s, p.1 ∈ places D) : ∃ t : Rational D, t.knots = s := by
  induction s with
  | nil => exact ⟨[], rfl⟩
  | cons p s ih =>
    obtain ⟨t, rfl⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact ⟨(⟨p.1, h p (by simp)⟩, p.2) :: t, rfl⟩

/-- The samples for which `c` belongs to the best histograms with rational knots. -/
def event (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ) (c : List ℕ) : Set (Fin n → ℝ) :=
  ⋂ k : ℕ, ⋃ s : Rational D, ({X | IsHist D X s.knots} ∩ {_X | contents s.knots = c}) ∩
    ⋂ t : Rational D, {X | IsHist D X t.knots}ᶜ ∪
      {_X | loss f n s.knots ≤ loss f n t.knots + 1 / ((k : ℝ) + 1)}

theorem measurableSet_event (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ) (c : List ℕ) :
    MeasurableSet (event f D n c) :=
  .iInter fun _ => .iUnion fun _ => ((measurableSet_isHist _ _).inter (.const _)).inter
    (.iInter fun _ => (measurableSet_isHist _ _).compl.union (.const _))

/-- For samples without ties, histograms with rational knots suffice. -/
theorem mem_event (hf : Integrable f) (hD : D.OrdConnected) (hX : Function.Injective X)
    (c : List ℕ) : X ∈ event f D n c ↔ c ∈ best f D X := by
  have hT := reaches_places hD hX
  simp only [event, mem_iInter, mem_iUnion, mem_inter_iff, mem_union, mem_compl_iff,
    mem_ofPred_eq, best, ← imp_iff_not_or]
  constructor
  · intro h ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨s, ⟨hs, hc⟩, hl⟩ := h k
    refine ⟨_, ⟨hs, fun s' h' => ?_⟩, hc⟩
    obtain ⟨t, h1, h2, -, h3⟩ := h'.move hf hT (half_pos hε)
    obtain ⟨t, rfl⟩ := exists_rational h2
    linarith [hl t h1]
  · intro h k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨s, ⟨hs, hl⟩, rfl⟩ := h _ (half_pos hk)
    obtain ⟨t, h1, h2, h3, h4⟩ := hs.move hf hT (half_pos hk)
    obtain ⟨t, rfl⟩ := exists_rational h2
    exact ⟨t, ⟨h1, h3⟩, fun u hu => by linarith [hl _ hu]⟩

/-- It is an event that a list of contents is best, up to a null set. -/
theorem nullMeasurableSet_best (hf : Density f) (hD : IsDomain f D) (n : ℕ) (c : List ℕ) :
    NullMeasurableSet {X | c ∈ best f D X} (samples f n) := by
  refine ⟨_, measurableSet_event f D n c, ?_⟩
  filter_upwards [ae_injective f n] with X hX
  exact (mem_event hf.integrable hD.interval hX c).symm

/-! ## The counts -/

open scoped Classical in
/-- The lengths of the best contents with rational knots. -/
def lengths (f : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun m => ∃ c : List ℕ, c.length = m ∧ X ∈ event f D n c

theorem measurable_lengths (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ) :
    Measurable (lengths f D : (Fin n → ℝ) → Finset ℕ) := by
  refine measurable_finset_iff.mpr fun m => measurableSet_setOfPred.mp ?_
  have e : {X : Fin n → ℝ | m ∈ lengths f D X} =
      {_X | m ∈ Finset.range (n + 1)} ∩ ⋃ c : List ℕ, {_X | c.length = m} ∩ event f D n c := by
    ext X
    simp [lengths]
  rw [e]
  exact (MeasurableSet.const _).inter
    (.iUnion fun c => (MeasurableSet.const _).inter (measurableSet_event f D n c))

theorem coe_lengths (hf : Integrable f) (hD : D.OrdConnected) (hX : Function.Injective X) :
    (lengths f D X : Set ℕ) = List.length '' best f D X := by
  ext m
  simp only [lengths, Finset.coe_filter, Finset.mem_range, mem_ofPred_eq, mem_image,
    mem_event hf hD hX]
  constructor
  · rintro ⟨-, c, h1, h2⟩; exact ⟨c, h2, h1⟩
  · rintro ⟨c, h2, h1⟩; exact ⟨by have := best_length h2; omega, c, h1, h2⟩

/-- Each function of the set of all counts is measurable, up to a null set. -/
theorem aemeasurable_lengths {E : Type*} [MeasurableSpace E] (hf : Density f) (hD : IsDomain f D)
    (n : ℕ) (φ : Set ℕ → E) :
    AEMeasurable (fun X => φ (List.length '' best f D X)) (samples f n) := by
  refine ⟨fun X => φ (lengths f D X : Set ℕ),
    (measurable_of_countable fun s : Finset ℕ => φ s).comp (measurable_lengths f D n), ?_⟩
  filter_upwards [ae_injective f n] with X hX
  rw [coe_lengths hf.integrable hD.interval hX]

/-- **The least count is measurable**, up to a null set. -/
theorem aemeasurable_least (hf : Density f) (hD : IsDomain f D) (n : ℕ) :
    AEMeasurable (fun X => least f D X) (samples f n) := aemeasurable_lengths hf hD n sInf

/-- **The greatest count is measurable**, up to a null set. -/
theorem aemeasurable_greatest (hf : Density f) (hD : IsDomain f D) (n : ℕ) :
    AEMeasurable (fun X => greatest f D X) (samples f n) := aemeasurable_lengths hf hD n sSup

/-- A statement about all best contents is an event, up to a null set. -/
theorem nullMeasurableSet_forall (hf : Density f) (hD : IsDomain f D) (n : ℕ)
    (A : List ℕ → Prop) :
    NullMeasurableSet {X | (best f D X).Nonempty ∧ ∀ c ∈ best f D X, A c} (samples f n) := by
  have e : {X : Fin n → ℝ | (best f D X).Nonempty ∧ ∀ c ∈ best f D X, A c} =
      (⋃ c, {X | c ∈ best f D X}) ∩ ⋂ c, {X | c ∈ best f D X}ᶜ ∪ {_X | A c} := by
    ext X
    simp [Set.Nonempty, imp_iff_not_or]
  rw [e]
  exact (NullMeasurableSet.iUnion fun c => nullMeasurableSet_best hf hD n c).inter
    (.iInter fun c => (nullMeasurableSet_best hf hD n c).compl.union
      (MeasurableSet.const _).nullMeasurableSet)

/-- The counts are integrable. -/
theorem integrable_counts (hf : Density f) (hD : IsDomain f D) (n : ℕ) :
    Integrable (fun X => (least f D X : ℝ)) (samples f n) ∧
      Integrable (fun X => (greatest f D X : ℝ)) (samples f n) := by
  have := hf.prob_samples n
  have hm : Measurable ((↑) : ℕ → ℝ) := measurable_of_countable _
  constructor
  · refine Integrable.of_bound (hm.comp_aemeasurable
      (aemeasurable_least hf hD n)).aestronglyMeasurable n ?_
    filter_upwards [ae_best_nonempty hf hD n] with X hX
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hX.2.2.2.2.1.trans hX.2.2.2.2.2
  · refine Integrable.of_bound (hm.comp_aemeasurable
      (aemeasurable_greatest hf hD n)).aestronglyMeasurable n ?_
    filter_upwards [ae_best_nonempty hf hD n] with X hX
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hX.2.2.2.2.2

end TameBins
