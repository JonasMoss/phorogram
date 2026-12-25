module

public import FreeCuts.NotchStage

/-!
# The gap of the notched density for a given sample

Lemma 3 of `oracle/notes/notched-density.md`. If the empirical law is close to the true one at the
two ends of a flat, then the free places of this flat add to the gap between the greatest and the
least number of bins of optimal histograms.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts
namespace Notch

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {δ τ : ℝ} {flats : Finset (ℝ × ℝ)}
  {notch : ℕ → ℝ × ℝ} {I : ℝ × ℝ} {s : List Knot} {E : Set ℝ}

/-- Both ends of the flat are knots. -/
def Ends (X : Fin n → ℝ) (s : List Knot) (I : ℝ × ℝ) : Prop :=
  (I.1, below X I.1) ∈ s ∧ (I.2, below X I.2) ∈ s

/-- No knot lies inside the flat. -/
def Clean (s : List Knot) (I : ℝ × ℝ) : Prop := ∀ k ∈ s, ¬(I.1 < k.1 ∧ k.1 < I.2)

theorem below_add {a z : ℝ} (haz : a < z) (ha : ∀ i, X i ≠ a) :
    below X z = below X a + cntIoo X a z := by
  unfold below cntIoo
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo]
    constructor
    · intro h
      rcases lt_or_gt_of_ne (ha i) with h' | h'
      · exact .inl h'
      · exact .inr ⟨h', h⟩
    · rintro (h | h)
      · exact h.trans haz
      · exact h.2
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo]
    intro i h h'; linarith [h'.1]

theorem meetings_zero {a b : ℝ} (h : cntIoo X a b = 0) : meetings X a b = 0 := by
  unfold meetings; rw [h]; simp

section stage
variable (hf : IsDensity f) (hS : Stage f n δ E flats notch) (hn : 0 < n) (hI : I ∈ flats)
  (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1 ∧ f (X i) ≠ 0 ∧ X i ∉ E)
include hf hS hn hI hX

/-- Lemma 2: good ends can be made knots. -/
theorem exists_ends (hτ : τ ≤ δ ^ 3 / 12288) (h : IsOptimal f X s)
    (h1 : Good τ (fun i => cum f (X i)) I.1) (h2 : Good τ (fun i => cum f (X i)) I.2) :
    ∃ s', IsOptimal f X s' ∧ (∀ k ∈ s, k ∈ s') ∧ Ends X s' I := by
  have hF := reg hf hS.le_three
  have hs := hS.sub I hI
  have hl := lt_ends hS hI
  have hne := ends_ne hf hS hn hI hX
  obtain ⟨s1, a1, a2, a3⟩ := add_knot (e := I.1) h hs.1 (by linarith) (fun i => (hne i).1)
    fun h0 _ u p q v hu hp hq => by
      obtain ⟨w, hw⟩ := leftDip hf hS hn hI (fun i => (hX i).2) h0.ne'
      exact hw.cut hF hn hτ h1 hu hp hq
  obtain ⟨s2, b1, b2, b3⟩ := add_knot (e := I.2) a1 (by linarith) hs.2 (fun i => (hne i).2)
    fun _ h0 u p q v hu hp hq => by
      obtain ⟨w, hw⟩ := rightDip hf hS hn hI (fun i => (hX i).2) h0.ne
      exact hw.cut hF hn hτ h2 hu hp hq
  exact ⟨s2, b1, fun k hk => b2 k (a2 k hk), b2 _ a3, b3⟩

omit hX in
/-- Lemma 1 for a flat with an observation. -/
theorem single_le (hc : below X I.1 < below X I.2) (m : List Knot)
    (hm : ((I.1, below X I.1) :: (m ++ [(I.2, below X I.2)])).IsChain Rel) :
    loss f n [(I.1, below X I.1), (I.2, below X I.2)] ≤
      loss f n ((I.1, below X I.1) :: (m ++ [(I.2, below X I.2)])) := by
  have hF := reg hf hS.le_three
  have hs := hS.sub I hI
  have := flat_le (p := (I.1, below X I.1)) (q := (I.2, below X I.2)) hn hF.int hF.mono hF.lip
    hS.notch_disj (hS.fix I hI) (hS.small I hI) (fix_left hS hn hI) (fix_right hS hn hI)
    (by simp only; linarith) hc ((below_le_upto X _).trans (upto_le X _)) hm
  simpa [loss] using this

omit hX in
/-- Lemma 1: a flat with an observation can be made a single bin. -/
theorem exists_clean (h : IsOptimal f X s) (he : Ends X s I) (hc : below X I.1 < below X I.2) :
    ∃ s', IsOptimal f X s' ∧ (∀ k ∈ s, ¬(I.1 < k.1 ∧ k.1 < I.2) → k ∈ s') ∧
      (∀ k ∈ s', k ∈ s) ∧ Clean s' I := by
  have hl := lt_ends hS hI
  obtain ⟨s', a1, a2, a3, -⟩ := swap h he.1 he.2 hl (m' := []) (by simp [Rel, hl, hc.le])
    (by simp) fun m hm _ => single_le hf hS hn hI hc m hm
  refine ⟨s', a1, a2, fun k hk => ?_, fun k hk => ?_⟩
  · rcases a3 k hk with h | h
    · simp at h
    · exact h.1
  · rcases a3 k hk with h | h
    · simp at h
    · exact h.2

/-- The single bin over a flat can be cut at all its free places. -/
theorem exists_cuts (h : IsOptimal f X s) (he : Ends X s I) (hc : below X I.1 < below X I.2)
    (hcl : Clean s I) :
    ∃ s', IsOptimal f X s' ∧ (∀ k ∈ s, k ∈ s') ∧
      (∀ k ∈ s', k ∈ s ∨ I.1 < k.1 ∧ k.1 < I.2) ∧
      bins s + meetings X I.1 I.2 ≤ bins s' := by
  have hl := lt_ends hS hI
  have hF := reg hf hS.le_three
  have hne := fun i => (ends_ne hf hS hn hI hX i).1
  have hq := below_add hl hne
  have hc0 : 0 < cntIoo X I.1 I.2 := by omega
  obtain ⟨m', b1, b2, b3, b4⟩ := exists_line (p := (I.1, below X I.1)) (q := (I.2, below X I.2))
    hF hn hl hc0 hq
    ((Finset.Ioo 0 (cntIoo X I.1 I.2)).filter fun j : ℕ =>
      cntIoo X I.1 (I.1 + (j : ℝ) / cntIoo X I.1 I.2 * (I.2 - I.1)) = j)
    (fun j hj => by simpa using (Finset.mem_filter.1 hj).1)
  have b5 : ∀ x ∈ m', I.1 < x.1 ∧ x.1 < I.2 := by
    intro x hx
    have := chain_iff.1 b1
    simp only [List.pairwise_cons, List.pairwise_append] at this
    exact ⟨(this.1 x (by simp [hx])).1, (this.2.2.2 x hx (I.2, below X I.2) (by simp)).1⟩
  obtain ⟨s', a1, a2, a3, m, a4, a5⟩ := swap h he.1 he.2 hl b1 (fun x hx => by
      have hx1 := (b5 x hx).1
      obtain ⟨j, hj, rfl⟩ := b2 x hx
      have h1 := below_add (X := X) hx1 hne
      have h2 := (Finset.mem_filter.1 hj).2
      have h3 : below X (lineKnot (I.1, below X I.1) I.2 (cntIoo X I.1 I.2) j).1 =
        (lineKnot (I.1, below X I.1) I.2 (cntIoo X I.1 I.2) j).2 := by
          rw [h1]; simp only [lineKnot]; rw [h2]
      exact ⟨h3.le, h3.ge.trans (below_le_upto X _)⟩)
    fun m hm _ => b3.trans_le (single_le hf hS hn hI hc m hm)
  have hm : m = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
    obtain ⟨h1, h2⟩ := a4 x hx
    exact hcl x h1 h2
  refine ⟨s', a1, fun k hk => a2 k hk (hcl k hk), fun k hk => ?_, ?_⟩
  · rcases a3 k hk with h | h
    · exact .inr (b5 k h)
    · exact .inl h.1
  · rw [hm, List.nil_append, b4] at a5
    unfold meetings; omega

end stage

section all
variable (hf : IsDensity f) (hS : Stage f n δ E flats notch) (hn : 0 < n)
  (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1 ∧ f (X i) ≠ 0 ∧ X i ∉ E) {G : Finset (ℝ × ℝ)} (hG : G ⊆ flats)
include hf hS hn hX hG

theorem all_ends (hτ : τ ≤ δ ^ 3 / 12288) (h : ∃ s, IsOptimal f X s)
    (h1 : ∀ I ∈ G, Good τ (fun i => cum f (X i)) I.1 ∧ Good τ (fun i => cum f (X i)) I.2) :
    ∃ s, IsOptimal f X s ∧ ∀ I ∈ G, Ends X s I := by
  induction G using Finset.induction_on with
  | empty => simpa using h
  | insert I S _ ih =>
    obtain ⟨s, a1, a2⟩ := ih ((Finset.subset_insert _ _).trans hG)
      fun J hJ => h1 J (Finset.mem_insert_of_mem hJ)
    have hI := Finset.mem_insert_self I S
    obtain ⟨s', b1, b2, b3⟩ :=
      exists_ends hf hS hn (hG hI) hX hτ a1 (h1 I hI).1 (h1 I hI).2
    refine ⟨s', b1, fun J hJ => ?_⟩
    rcases Finset.mem_insert.1 hJ with rfl | hJ
    · exact b3
    · exact ⟨b2 _ (a2 J hJ).1, b2 _ (a2 J hJ).2⟩

omit hf hn hX in
/-- The inside of a flat contains no end of a flat and no point inside another one. -/
theorem apart {I J : ℝ × ℝ} (hI : I ∈ G) (hJ : J ∈ G) :
    ¬(I.1 < J.1 ∧ J.1 < I.2) ∧ ¬(I.1 < J.2 ∧ J.2 < I.2) ∧
      (I ≠ J → ∀ x, I.1 < x ∧ x < I.2 → ¬(J.1 < x ∧ x < J.2)) := by
  have h1 := lt_ends hS (hG hI)
  have h2 := lt_ends hS (hG hJ)
  by_cases h : I = J
  · subst h; simp
  · rcases hS.disj I (hG hI) J (hG hJ) h with h | h
    · refine ⟨?_, ?_, fun _ x => ?_⟩ <;> rintro ⟨h3, h4⟩ <;> try rintro ⟨h5, h6⟩
      all_goals linarith
    · refine ⟨?_, ?_, fun _ x => ?_⟩ <;> rintro ⟨h3, h4⟩ <;> try rintro ⟨h5, h6⟩
      all_goals linarith

omit hX in
theorem all_clean (h : ∃ s, IsOptimal f X s ∧ ∀ I ∈ G, Ends X s I) (S : Finset (ℝ × ℝ))
    (hSG : S ⊆ G) : ∃ s, IsOptimal f X s ∧ (∀ I ∈ G, Ends X s I) ∧
      ∀ I ∈ S, below X I.1 < below X I.2 → Clean s I := by
  induction S using Finset.induction_on with
  | empty => obtain ⟨s, h1, h2⟩ := h; exact ⟨s, h1, h2, by simp⟩
  | insert I S _ ih =>
    obtain ⟨s, a1, a2, a3⟩ := ih ((Finset.subset_insert _ _).trans hSG)
    have hI := hSG (Finset.mem_insert_self I S)
    by_cases hc : below X I.1 < below X I.2
    · obtain ⟨s', b1, b2, b3, b4⟩ := exists_clean hf hS hn (hG hI) a1 (a2 I hI) hc
      refine ⟨s', b1, fun J hJ => ?_, fun J hJ hJ' => ?_⟩
      · have := apart hS hG hI hJ
        exact ⟨b2 _ (a2 J hJ).1 this.1, b2 _ (a2 J hJ).2 this.2.1⟩
      · rcases Finset.mem_insert.1 hJ with rfl | hJ
        · exact b4
        · exact fun k hk => a3 J hJ hJ' k (b3 k hk)
    · refine ⟨s, a1, a2, fun J hJ hJ' => ?_⟩
      rcases Finset.mem_insert.1 hJ with rfl | hJ
      · exact absurd hJ' hc
      · exact a3 J hJ hJ'

theorem all_cuts (h : IsOptimal f X s) (he : ∀ I ∈ G, Ends X s I)
    (hc : ∀ I ∈ G, below X I.1 < below X I.2 → Clean s I) (S : Finset (ℝ × ℝ)) (hSG : S ⊆ G) :
    ∃ s', IsOptimal f X s' ∧ (∀ I ∈ G, Ends X s' I) ∧
      (∀ I ∈ G, I ∉ S → below X I.1 < below X I.2 → Clean s' I) ∧
      bins s + ∑ I ∈ S, meetings X I.1 I.2 ≤ bins s' := by
  induction S using Finset.induction_on with
  | empty => exact ⟨s, h, he, fun I hI _ => hc I hI, by simp⟩
  | insert I S hIS ih =>
    obtain ⟨s', a1, a2, a3, a4⟩ := ih ((Finset.subset_insert _ _).trans hSG)
    have hI := hSG (Finset.mem_insert_self I S)
    rw [Finset.sum_insert hIS]
    by_cases hl : below X I.1 < below X I.2
    · obtain ⟨t, b1, b2, b3, b4⟩ :=
        exists_cuts hf hS hn (hG hI) hX a1 (a2 I hI) hl (a3 I hI hIS hl)
      refine ⟨t, b1, fun J hJ => ⟨b2 _ (a2 J hJ).1, b2 _ (a2 J hJ).2⟩, fun J hJ hJS hl' => ?_,
        by omega⟩
      rw [Finset.mem_insert, not_or] at hJS
      intro k hk
      rcases b3 k hk with h | h
      · exact a3 J hJ hJS.2 hl' k h
      · exact (apart hS hG hI hJ).2.2 (Ne.symm hJS.1) k.1 h
    · refine ⟨s', a1, a2, fun J hJ hJS => a3 J hJ fun h => hJS (Finset.mem_insert_of_mem h), ?_⟩
      have := below_add (lt_ends hS (hG hI)) fun i => (ends_ne hf hS hn (hG hI) hX i).1
      rw [meetings_zero (X := X) (by omega : cntIoo X I.1 I.2 = 0)]
      omega

end all
end Notch

open Notch

/-- **The gap for a given sample.** Let `f` be a density as in `Stage`, and let `U i = F(X i)` be
the sample on the uniform scale. Each flat at whose two ends the empirical law is close to the
uniform law adds its free places to the gap between the greatest and the least number of occupied
bins of optimal histograms. The bound for `τ` does not depend on `n` or on the notches. For
countable `E` the condition on the sample holds with probability one (`ae_general_position`). -/
theorem mMin_add_meetings_le {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {δ τ : ℝ} {E : Set ℝ}
    {flats : Finset (ℝ × ℝ)} {notch : ℕ → ℝ × ℝ} (hf : IsDensity f)
    (hS : Stage f n δ E flats notch) (hn : 0 < n) (hτ : τ ≤ δ ^ 3 / 12288)
    (hX : ∀ i, X i ∈ Ioo (0 : ℝ) 1 ∧ f (X i) ≠ 0 ∧ X i ∉ E) (h : ∃ s, IsOptimal f X s) :
    mMin f X + ∑ I ∈ flats.filter (fun I => Good τ (fun i => ∫ t in (0 : ℝ)..X i, f t) I.1 ∧
        Good τ (fun i => ∫ t in (0 : ℝ)..X i, f t) I.2),
      meetings (fun i => ∫ t in (0 : ℝ)..X i, f t) I.1 I.2 ≤ mMax f X := by
  set G := flats.filter (fun I => Good τ (fun i => ∫ t in (0 : ℝ)..X i, f t) I.1 ∧
    Good τ (fun i => ∫ t in (0 : ℝ)..X i, f t) I.2) with hGdef
  have hG : G ⊆ flats := Finset.filter_subset _ _
  have h1 := all_ends hf hS hn hX hG hτ h fun I hI => (Finset.mem_filter.1 hI).2
  obtain ⟨s, a1, a2, a3⟩ := all_clean hf hS hn hG h1 G subset_rfl
  obtain ⟨s', b1, -, -, b4⟩ := all_cuts hf hS hn hX hG a1 a2 a3 G subset_rfl
  have e : ∑ I ∈ G, meetings (fun i => ∫ t in (0 : ℝ)..X i, f t) I.1 I.2 =
      ∑ I ∈ G, meetings X I.1 I.2 :=
    Finset.sum_congr rfl fun I hI => meetings_eq hf hS hn (hG hI) X
  rw [e]
  exact (Nat.add_le_add_right a1.mMin_le _).trans (b4.trans b1.le_mMax)

/-- With probability one all observations lie in (0,1), at places with `f ≠ 0`, and avoid a given
countable set. -/
theorem ae_general_position {f : ℝ → ℝ} (hf : IsDensity f) {E : Set ℝ}
    (hE : E.Countable) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, ∀ i, X i ∈ Ioo (0 : ℝ) 1 ∧ f (X i) ≠ 0 ∧ X i ∉ E := by
  set μ : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (f x) with hμ
  have hm : Measurable fun x => ENNReal.ofReal (f x) := hf.meas.ennreal_ofReal
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hf.integrable.lintegral_lt_top)
  have h1 : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) 1 ∧ f x ≠ 0 ∧ x ∉ E := by
    rw [hμ, ae_withDensity_iff hm]
    have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    have h1 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff]
    filter_upwards [h0, h1, hE.ae_notMem volume] with x h0 h1 h2 hx
    have hx' : f x ≠ 0 := by rintro h; rw [h] at hx; simp at hx
    have : x ∈ Icc (0 : ℝ) 1 := by by_contra h; exact hx' (hf.outside x h)
    exact ⟨⟨lt_of_le_of_ne this.1 (Ne.symm h0), lt_of_le_of_ne this.2 h1⟩, hx', h2⟩
  rw [ae_all_iff]
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ) (i := i)).eventually h1

end FreeCuts
