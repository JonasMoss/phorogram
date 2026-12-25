module

public import TameBins.LinksExist

/-!
# Best histograms: small moves of the knots

The loss is continuous in the places of the knots. So the knots can be moved to a given set of
places and counts, at a cost as small as we like, and the contents stay the same. Two such sets are
used: counts of the observations strictly to the left, and rational places.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins
open FreeCuts (Knot below upto loss binLoss height)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s : List Knot} {p q : Knot}
  {T : Set Knot}

theorem tendsto_mass (hf : Integrable f) (a b : ℝ) :
    Tendsto (fun x : ℝ × ℝ => ∫ y in x.1..x.2, f y) (𝓝 (a, b)) (𝓝 (∫ y in a..b, f y)) := by
  have hi : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun _ _ => hf.intervalIntegrable
  have hc : Continuous fun t => ∫ x in (0 : ℝ)..t, f x := intervalIntegral.continuous_primitive hi 0
  have e : (fun x : ℝ × ℝ => ∫ y in x.1..x.2, f y) =
      fun x => (∫ y in (0 : ℝ)..x.2, f y) - ∫ y in (0 : ℝ)..x.1, f y :=
    funext fun x => (intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)).symm
  have hc' : Continuous fun x : ℝ × ℝ => ∫ y in x.1..x.2, f y := by
    rw [e]; exact (hc.comp continuous_snd).sub (hc.comp continuous_fst)
  exact hc'.tendsto (a, b)

/-- The loss of a bin is continuous in its two ends. -/
theorem tendsto_bin (hf : Integrable f) (h : p.1 < q.1) :
    Tendsto (fun x : ℝ × ℝ => binLoss f n (x.1, p.2) (x.2, q.2)) (𝓝 (p.1, q.1))
      (𝓝 (binLoss f n p q)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [binLoss, height]
  have hw : Tendsto (fun x : ℝ × ℝ => x.2 - x.1) (𝓝 (p.1, q.1)) (𝓝 (q.1 - p.1)) :=
    (continuous_snd.sub continuous_fst).tendsto _
  have hh : Tendsto (fun x : ℝ × ℝ => height n (x.1, p.2) (x.2, q.2)) (𝓝 (p.1, q.1))
      (𝓝 (height n p q)) := by
    unfold height
    refine tendsto_const_nhds.div (hw.const_mul _) ?_
    have : 0 < q.1 - p.1 := sub_pos.2 h
    positivity
  unfold binLoss
  exact ((hh.pow 2).mul hw).sub ((hh.const_mul 2).mul (tendsto_mass hf _ _))

/-- Near every knot of a histogram there is one in `T` with the same count. -/
def Reaches (D : Set ℝ) (X : Fin n → ℝ) (T : Set Knot) : Prop :=
  ∀ z : Knot, z.1 ∈ D → below X z.1 ≤ z.2 → z.2 ≤ upto X z.1 → ∀ N ∈ 𝓝 z.1,
    ∃ t ∈ N, (t, z.2) ∈ T ∧ t ∈ D ∧ below X t ≤ z.2 ∧ z.2 ≤ upto X t

/-- **Small moves.** The knots can be moved into `T` with the same counts, at a small cost. -/
theorem IsHist.move (hf : Integrable f) (hT : Reaches D X T) (h : IsHist D X s) {ε : ℝ}
    (hε : 0 < ε) : ∃ s', IsHist D X s' ∧ (∀ p ∈ s', p ∈ T) ∧ contents s' = contents s ∧
      loss f n s' ≤ loss f n s + ε := by
  have key : ∀ (s : List Knot) (p : Knot), Steps (p :: s) → (∀ z ∈ p :: s, z.1 ∈ D) →
      (∀ z ∈ p :: s, below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1) → ∀ ε : ℝ, 0 < ε → ∀ N ∈ 𝓝 p.1,
      ∃ t ∈ N, ∃ s', Steps ((t, p.2) :: s') ∧ (∀ z ∈ (t, p.2) :: s', z.1 ∈ D ∧ z ∈ T ∧
        below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1) ∧ s'.map Prod.snd = s.map Prod.snd ∧
        loss f n ((t, p.2) :: s') ≤ loss f n (p :: s) + ε := by
    intro s
    induction s with
    | nil =>
      intro p _ h1 h2 ε hε N hN
      obtain ⟨t, ht, a, b, c⟩ := hT p (h1 p (by simp)) (h2 p (by simp)).1 (h2 p (by simp)).2 N hN
      exact ⟨t, ht, [], by simp, by simp [a, b, c], rfl, by simp [loss, hε.le]⟩
    | cons q s ih =>
      intro p hs h1 h2 ε hε N hN
      have hc := List.isChain_cons_cons.1 hs
      have h3 : ∀ᶠ x : ℝ × ℝ in 𝓝 (p.1, q.1), x.1 < x.2 ∧
          binLoss f n (x.1, p.2) (x.2, q.2) < binLoss f n p q + ε / 2 :=
        ((continuous_fst.tendsto (p.1, q.1)).eventually_lt (continuous_snd.tendsto _) hc.1.1).and
          ((tendsto_bin hf hc.1.1).eventually_lt_const (by linarith))
      rw [nhds_prod_eq] at h3
      obtain ⟨U, hU, V, hV, h3⟩ := eventually_prod_iff.1 h3
      obtain ⟨u, hu, s', a1, a2, a3, a4⟩ := ih q hc.2 (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
        (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) (ε / 2) (by positivity) {x | V x} hV
      obtain ⟨t, ht, a, b, c⟩ := hT p (h1 p (by simp)) (h2 p (by simp)).1 (h2 p (by simp)).2
        (N ∩ {x | U x}) (inter_mem hN hU)
      have h4 := h3 ht.2 hu
      refine ⟨t, ht.1, (u, q.2) :: s', List.isChain_cons_cons.2 ⟨⟨h4.1, hc.1.2⟩, a1⟩, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        exacts [⟨b, a, c⟩, a2 z hz]
      · simp [a3]
      · rw [loss, loss]; linarith [h4.2]
  obtain ⟨p, t, rfl, h0, h1⟩ := h.exists_cons
  obtain ⟨u, -, s', a1, a2, a3, a4⟩ := key t p h.chain h.place h.count ε hε univ univ_mem
  have hm : ((u, p.2) :: s').map Prod.snd = (p :: t).map Prod.snd := by simp [a3]
  refine ⟨_, ⟨a1, ⟨_, rfl, h0⟩, ⟨_, List.getLast?_eq_some_getLast (by simp), ?_⟩,
    fun z hz => (a2 z hz).1, fun z hz => (a2 z hz).2.2⟩, fun z hz => (a2 z hz).2.1,
    contents_congr hm, a4⟩
  have e := congrArg List.getLast? hm
  rw [List.getLast?_map, List.getLast?_map, List.getLast?_eq_some_getLast (by simp),
    List.getLast?_eq_some_getLast (by simp)] at e
  simpa only [Option.map_some, Option.some_inj, h1] using e

/-! ## Two sets of knots -/

/-- Without ties a knot counts the observations to its left, with or without the one at it. -/
theorem count_cases (hX : Function.Injective X) {z : Knot} (h1 : below X z.1 ≤ z.2)
    (h2 : z.2 ≤ upto X z.1) :
    z.2 = below X z.1 ∨ (z.2 = upto X z.1 ∧ ∃ i, X i = z.1) := by
  by_cases h : ∃ i, X i = z.1
  · have := FreeCuts.upto_le_succ hX z.1
    rcases h1.eq_or_lt with e | e
    · exact .inl e.symm
    · exact .inr ⟨by omega, h⟩
  · refine .inl (le_antisymm (h2.trans ?_) h1)
    push Not at h
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.lt_of_ne (h i)

/-- Knots that count the observations strictly to the left suffice, if no observation is the right
end of `D`. -/
theorem reaches_left (hD : D.OrdConnected) (hX : Function.Injective X)
    (hr : ∀ i, X i ∈ D → ∃ b ∈ D, X i < b) : Reaches D X {p | p.2 = below X p.1} := by
  intro z hz h1 h2 N hN
  rcases count_cases hX h1 h2 with e | ⟨e, i, hi⟩
  · exact ⟨z.1, mem_of_mem_nhds hN, e, hz, h1, h2⟩
  · obtain ⟨b, hb, hib⟩ := hr i (hi ▸ hz)
    obtain ⟨t, ⟨h3, h4⟩, h5⟩ := (((FreeCuts.upto_right X z.1).and
      (mem_nhdsWithin_of_mem_nhds hN)).and (Ioo_mem_nhdsGT (hi ▸ hib))).exists
    have h6 := FreeCuts.below_le_upto X t
    exact ⟨t, h4, (show z.2 = below X t by omega), hD.out hz hb ⟨h5.1.le, h5.2.le⟩, by omega,
      by omega⟩

/-- The rational places and the ends of `D`. -/
def places (D : Set ℝ) : Set ℝ := range ((↑) : ℚ → ℝ) ∪ {sInf D, sSup D}

theorem countable_places (D : Set ℝ) : (places D).Countable :=
  (countable_range _).union (by simp)

/-- Knots at rational places and at the ends of `D` suffice. -/
theorem reaches_places (hD : D.OrdConnected) (hX : Function.Injective X) :
    Reaches D X {p | p.1 ∈ places D} := by
  intro z hz h1 h2 N hN
  by_cases hz' : z.1 ∈ places D
  · exact ⟨z.1, mem_of_mem_nhds hN, hz', hz, h1, h2⟩
  obtain ⟨a, ha, haz⟩ : ∃ a ∈ D, a < z.1 := by
    by_contra! hc
    exact hz' (.inr (.inl (IsLeast.csInf_eq ⟨hz, hc⟩).symm))
  obtain ⟨b, hb, hzb⟩ : ∃ b ∈ D, z.1 < b := by
    by_contra! hc
    exact hz' (.inr (.inr (IsGreatest.csSup_eq ⟨hz, hc⟩).symm))
  rcases count_cases hX h1 h2 with e | ⟨e, -⟩
  · obtain ⟨l, hl1, hl2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (((FreeCuts.below_left X z.1).and
      (mem_nhdsWithin_of_mem_nhds hN)).and (Ioo_mem_nhdsLT haz))
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hl1
    obtain ⟨⟨h3, h4⟩, h5⟩ := hl2 ⟨ht1, ht2⟩
    have h6 := FreeCuts.below_le_upto X t
    exact ⟨t, h4, .inl ⟨t, rfl⟩, hD.out ha hz ⟨h5.1.le, h5.2.le⟩, by omega, by omega⟩
  · obtain ⟨l, hl1, hl2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (((FreeCuts.upto_right X z.1).and
      (mem_nhdsWithin_of_mem_nhds hN)).and (Ioo_mem_nhdsGT hzb))
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hl1
    obtain ⟨⟨h3, h4⟩, h5⟩ := hl2 ⟨ht1, ht2⟩
    have h6 := FreeCuts.below_le_upto X t
    exact ⟨t, h4, .inl ⟨t, rfl⟩, hD.out hz hb ⟨h5.1.le, h5.2.le⟩, by omega, by omega⟩

end TameBins
