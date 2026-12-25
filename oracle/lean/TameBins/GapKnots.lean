module

public import TameBins.GapExist
public import TameBins.Measurable
public import Rigid.CommonKnots
public import FreeCuts.NotchList

/-!
# Knots with a force are common to all best histograms, on the line

Let `z` be an inner knot of a best core, at a place where `f` is continuous. If the derivative of the
loss in the place of `z` is not zero, then almost surely `z` is a knot of every best core, with the
same count (`common_knots`). This holds for every density and every closed interval `D`. The proof is
the one of `Rigid/CommonKnots.lean`: else the least loss has a kink in one observation, and samples
with a kink form a null set (`ae_not_kink`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Gap
open FreeCuts (Knot below upto loss binLoss height mean cutLoss shift)
open Rigid (edge force)

variable {n : ℕ} {X Y : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s s' u v : List Knot} {p q z : Knot}

/-! ## The derivative of the loss of a bin -/

theorem hasDerivAt_right (hf : Density f) (hn : 0 < n) (hc : ContinuousAt f z.1)
    (h : p.1 < z.1) :
    HasDerivAt (fun t => binLoss f n p (t, z.2)) (-edge f n p z z.1) z.1 := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have a : z.1 - p.1 ≠ 0 := (sub_pos.2 h).ne'
  have d1 : HasDerivAt (fun t : ℝ => t - p.1) 1 z.1 := (hasDerivAt_id z.1).sub_const _
  have d3 : HasDerivAt (fun t => ∫ x in p.1..t, f x) (f z.1) z.1 :=
    intervalIntegral.integral_hasDerivAt_right hf.integrable.intervalIntegrable
      hf.meas.stronglyMeasurable.stronglyMeasurableAtFilter hc
  have d4 := (d1.fun_inv a).fun_mul (((d3.const_mul 2).const_sub
    (((z.2 : ℝ) - p.2) / n)).const_mul (((z.2 : ℝ) - p.2) / n))
  refine (d4.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds h] with t ht using bin_eq f n p (t, z.2) ht
  · unfold edge height mean
    generalize (∫ x in p.1..z.1, f x) = P
    generalize z.1 - p.1 = h at *
    field_simp
    ring

theorem hasDerivAt_left (hf : Density f) (hn : 0 < n) (hc : ContinuousAt f z.1)
    (h : z.1 < q.1) :
    HasDerivAt (fun t => binLoss f n (t, z.2) q) (edge f n z q z.1) z.1 := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have a : q.1 - z.1 ≠ 0 := (sub_pos.2 h).ne'
  have d1 : HasDerivAt (fun t : ℝ => q.1 - t) (-1) z.1 := (hasDerivAt_id z.1).const_sub _
  have d3 : HasDerivAt (fun t => ∫ x in t..q.1, f x) (-f z.1) z.1 :=
    intervalIntegral.integral_hasDerivAt_left hf.integrable.intervalIntegrable
      hf.meas.stronglyMeasurable.stronglyMeasurableAtFilter hc
  have d4 := (d1.fun_inv a).fun_mul (((d3.const_mul 2).const_sub
    (((q.2 : ℝ) - z.2) / n)).const_mul (((q.2 : ℝ) - z.2) / n))
  refine (d4.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [gt_mem_nhds h] with t ht using bin_eq f n (t, z.2) q ht
  · unfold edge height mean
    generalize (∫ x in z.1..q.1, f x) = P
    generalize q.1 - z.1 = h at *
    field_simp

theorem hasDerivAt_cutLoss (hf : Density f) (hn : 0 < n) (hc : ContinuousAt f z.1)
    (h1 : p.1 < z.1) (h2 : z.1 < q.1) :
    HasDerivAt (cutLoss f n p q z) (force f n p z q) z.1 :=
  ((hasDerivAt_right hf hn hc h1).fun_add (hasDerivAt_left hf hn hc h2)).congr_deriv
    (by unfold force; ring)

/-! ## The least loss, as a measurable function of the sample -/

open scoped Classical in
/-- The least loss of a histogram with rational knots. -/
def low (f : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) : EReal :=
  ⨅ s : Rational D, if IsHist D X s.knots then (loss f n s.knots : EReal) else ⊤

theorem measurable_low (f : ℝ → ℝ) (D : Set ℝ) :
    Measurable (low f D : (Fin n → ℝ) → EReal) :=
  .iInf fun _ => .ite (measurableSet_isHist _ _) measurable_const measurable_const

theorem IsBest.le_low (h : IsBest f D X s) : (loss f n s : EReal) ≤ low f D X :=
  le_iInf fun t => by
    split_ifs with ht
    · exact_mod_cast h.2 _ (core_of_hist ht).1
    · exact le_top

theorem IsCore.low_le (hf : Density f) (hD : D.OrdConnected) (hX : Function.Injective X)
    (h : IsCore D X s) : low f D X ≤ loss f n s := by
  refine EReal.le_of_forall_lt_iff_le.1 fun y hy => ?_
  have hy : loss f n s < y := by exact_mod_cast hy
  have hε : 0 < (y - loss f n s) / 2 := by linarith
  obtain ⟨t, h1, -, h2⟩ := h.realize hf hε
  obtain ⟨t', h3, h4, -, h5⟩ := h1.move hf.integrable (reaches_places hD hX) hε
  obtain ⟨r, rfl⟩ := exists_rational h4
  refine (iInf_le _ r).trans ?_
  rw [ite_eq_left h3]
  exact_mod_cast (by linarith)

/-- Small moves of observation `i` in direction `σ` lower `L` strictly, and small moves in the other
direction do not raise it. -/
def Kink (L : (Fin n → ℝ) → EReal) (X : Fin n → ℝ) (i : Fin n) (σ : ℝ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), L (shift X i (σ * r)) < L X ∧ L (shift X i (-(σ * r))) ≤ L X

/-- Samples with a kink form a null set. -/
theorem ae_not_kink (f : ℝ → ℝ) {L : (Fin n → ℝ) → EReal} (hL : Measurable L) (i : Fin n) (σ : ℝ) :
    ∀ᵐ X ∂samples f n, ¬ Kink L X i σ := by
  refine (FreeCuts.sampleLaw_ac f n).ae_le ?_
  let E (K : ℕ) : Set (Fin n → ℝ) := {X | ∀ t : ℚ, 0 < t → t < 1 / (K + 1) →
    L (shift X i (σ * t)) < L X ∧ L (shift X i (-(σ * t))) ≤ L X}
  have mshift (r : ℝ) : Measurable fun X : Fin n → ℝ => L (shift X i r) :=
    hL.comp (measurable_id.add_const _)
  have mE (K : ℕ) : MeasurableSet (E K) := by
    simp only [E, ofPred_forall]
    exact .iInter fun t => .iInter fun _ => .iInter fun _ =>
      (measurableSet_lt (mshift _) hL).inter (measurableSet_le (mshift _) hL)
  have hE (K : ℕ) : volume (E K) = 0 := by
    refine FreeCuts.null_of_shift (mE K) i σ K fun x hx t t0 t1 hx' => ?_
    have a := (hx t t0 t1).1
    have b := (hx' t t0 t1).2
    have e : shift (x + Pi.single i (σ * (t : ℝ))) i (-(σ * t)) = x := by
      rw [shift, Pi.single_neg]; abel
    rw [e] at b
    exact absurd b (not_le.2 a)
  have : ∀ᵐ X : Fin n → ℝ, ∀ K, X ∉ E K :=
    ae_all_iff.2 fun K => measure_eq_zero_iff_ae_notMem.1 (hE K)
  filter_upwards [this] with X hX hs
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ from hδ)
  refine hX K fun t t0 t1 => h ⟨by exact_mod_cast t0, lt_trans ?_ hK⟩
  have : (t : ℝ) < ((1 / (K + 1) : ℚ) : ℝ) := Rat.cast_lt.2 t1
  simpa using this

/-! ## Cores after a change of the sample -/

theorem IsCore.chain (h : IsCore D X s) : Steps s := by
  obtain ⟨p, t, rfl, h, -⟩ := h.exists_cons; exact h.chain

theorem IsCore.place (h : IsCore D X s) : ∀ z ∈ s, z.1 ∈ D := by
  obtain ⟨p, t, rfl, h, -⟩ := h.exists_cons; exact h.place

theorem IsCore.count (h : IsCore D X s) : ∀ z ∈ s, below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1 := by
  obtain ⟨p, t, rfl, h, -⟩ := h.exists_cons; exact h.count

/-- Only the counts depend on the sample. -/
theorem IsCore.change (h : IsCore D X s) (hY : ∀ z ∈ s, below Y z.1 ≤ z.2 ∧ z.2 ≤ upto Y z.1) :
    IsCore D Y s := by
  obtain ⟨p, t, rfl, h, h'⟩ := h.exists_cons
  exact ⟨⟨h.chain, h.last, h.place, hY⟩, h'⟩

/-- The part between two knots can be replaced. The sample may change too. -/
theorem IsCore.replace {m m' : List Knot} (h : IsCore D X (u ++ p :: (m ++ q :: v)))
    (hc : Steps (p :: (m' ++ [q]))) (hD : ∀ z ∈ m', z.1 ∈ D)
    (hY : ∀ z ∈ u ++ p :: (m' ++ q :: v), below Y z.1 ≤ z.2 ∧ z.2 ≤ upto Y z.1) :
    IsCore D Y (u ++ p :: (m' ++ q :: v)) := by
  have h1 : Steps (u ++ p :: (m' ++ q :: v)) := by
    have h2 := List.isChain_split.1 h.chain
    rw [← List.cons_append] at h2
    have h3 := List.isChain_split.1 h2.2
    refine List.isChain_split.2 ⟨h2.1, ?_⟩
    rw [← List.cons_append]
    exact List.isChain_split.2 ⟨hc, h3.2⟩
  have h2 : ∀ z ∈ u ++ p :: (m' ++ q :: v), z.1 ∈ D := by
    intro a ha
    by_cases ham : a ∈ m'
    · exact hD a ham
    · refine h.place a ?_
      simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto
  cases u with
  | nil =>
    obtain ⟨h3, h4⟩ := h
    exact ⟨⟨h1, by simpa using h3.last, h2, hY⟩, h4⟩
  | cons c u =>
    obtain ⟨h3, h4⟩ := h
    exact ⟨⟨h1, by simpa using h3.last, h2, hY⟩, h4⟩

/-- An inner knot can move inside its two bins. -/
theorem IsCore.move (hD : D.OrdConnected) (h : IsCore D X (u ++ p :: z :: q :: v)) {t : ℝ}
    (h1 : p.1 < t) (h2 : t < q.1) (hu : ∀ a ∈ u ++ p :: q :: v, below Y a.1 ≤ a.2 ∧ a.2 ≤ upto Y a.1)
    (ht : below Y t ≤ z.2 ∧ z.2 ≤ upto Y t) : IsCore D Y (u ++ p :: (t, z.2) :: q :: v) := by
  have hc := List.isChain_cons_cons.1 (List.isChain_split.1 h.chain).2
  refine IsCore.replace (m := [z]) (m' := [(t, z.2)]) h ?_ ?_ ?_
  · simpa using ⟨⟨h1, hc.1.2⟩, h2, (List.isChain_cons_cons.1 hc.2).1.2⟩
  · simpa using hD.out (h.place p (by simp)) (h.place q (by simp)) ⟨h1.le, h2.le⟩
  · intro a ha
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | rfl | rfl | ha
    · exact hu a (by simp [ha])
    · exact hu a (by simp)
    · exact ht
    · exact hu a (by simp only [List.mem_append, List.mem_cons]; tauto)

/-- Places of the other knots. -/
theorem places_ne (h : Steps (u ++ p :: z :: q :: v)) : ∀ a ∈ u ++ p :: q :: v, a.1 ≠ z.1 := by
  have hc := FreeCuts.Notch.chain_iff.1 h
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons] at hc
  intro a ha
  simp only [List.mem_append, List.mem_cons] at ha
  rcases ha with ha | rfl | rfl | ha
  · exact (hc.2.2 a ha z (by simp)).1.ne
  · exact (hc.2.1.1 z (by simp)).1.ne
  · exact (hc.2.1.2.1 a (by simp)).1.ne'
  · exact (hc.2.1.2.1 a (by simp [ha])).1.ne'

/-! ## Common knots -/

/-- A knot with a force that another best core does not have gives a kink of the least loss. -/
theorem kink_of_force (hf : Density f) (hD : D.OrdConnected) (hn : 0 < n)
    (hX : Function.Injective X) (h : IsBest f D X (u ++ p :: z :: q :: v)) (hs' : IsBest f D X s')
    (hz' : z ∉ s') (hc : ContinuousAt f z.1) (hφ : force f n p z q ≠ 0) :
    ∃ i, Kink (low f D) X i 1 ∨ Kink (low f D) X i (-1) := by
  have hch := h.1.chain
  rw [Steps, List.isChain_append] at hch
  simp only [List.isChain_cons_cons] at hch
  have h1 : p.1 < z.1 := hch.2.1.1.1
  have h2 : z.1 < q.1 := hch.2.1.2.1.1
  have hz := h.1.count z (by simp)
  have hu := FreeCuts.upto_le_succ hX z.1
  have hd := hasDerivAt_cutLoss hf hn hc h1 h2
  have near : ∀ᶠ t in 𝓝 z.1, p.1 < t ∧ t < q.1 := (lt_mem_nhds h1).and (gt_mem_nhds h2)
  have old : ∀ a ∈ u ++ p :: q :: v, below X a.1 ≤ a.2 ∧ a.2 ≤ upto X a.1 := fun a ha =>
    h.1.count a (by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto)
  have obs (hlt : below X z.1 < upto X z.1) : ∃ i, X i = z.1 := by
    by_contra! hne
    refine hlt.not_ge (Finset.card_le_card fun i => ?_)
    simpa using fun hi => lt_of_le_of_ne hi (hne i)
  -- the knot cannot get better alone
  have alone {t : ℝ} (ht : p.1 < t ∧ t < q.1) (hct : below X t ≤ z.2 ∧ z.2 ≤ upto X t)
      (hl : cutLoss f n p q z t < cutLoss f n p q z z.1) : False := by
    have := h.2 _ (h.1.move hD ht.1 ht.2 old hct)
    rw [Rigid.loss_move u v p z q t] at this
    linarith
  have keep (i : Fin n) (hi : X i = z.1) : ∀ᶠ r in 𝓝 0, Function.Injective (shift X i r) ∧
      ∀ a ∈ u ++ p :: q :: v, below (shift X i r) a.1 ≤ a.2 ∧ a.2 ≤ upto (shift X i r) a.1 := by
    refine (FreeCuts.injective_shift hX i).and ?_
    refine (eventually_all_finite (List.finite_toSet (u ++ p :: q :: v))).2 fun a ha => ?_
    filter_upwards [Rigid.count_away (X := X) (i := i) (t := a.1)
      (hi ▸ places_ne h.1.chain a ha)] with r hr
    rw [hr.1, hr.2]; exact old a ha
  have fall {Y : Fin n → ℝ} {t : ℝ} (hk : Function.Injective Y ∧
      ∀ a ∈ u ++ p :: q :: v, below Y a.1 ≤ a.2 ∧ a.2 ≤ upto Y a.1) (ht : p.1 < t ∧ t < q.1)
      (hct : below Y t ≤ z.2 ∧ z.2 ≤ upto Y t)
      (hl : cutLoss f n p q z t < cutLoss f n p q z z.1) : low f D Y < low f D X := by
    refine ((h.1.move hD ht.1 ht.2 hk.2 hct).low_le hf hD hk.1).trans_lt
      (lt_of_lt_of_le ?_ h.le_low)
    rw [Rigid.loss_move u v p z q t]
    exact_mod_cast (by linarith)
  -- the other histogram has no knot here, or one with the other count
  have other (a : Knot) (ha : a ∈ s') (e : a.1 = z.1) :
      a.2 ≠ z.2 ∧ below X z.1 ≤ a.2 ∧ a.2 ≤ upto X z.1 :=
    ⟨fun e' => hz' (Prod.ext e e' ▸ ha), e ▸ hs'.1.count a ha⟩
  have stay {Y : Fin n → ℝ} (hY : Function.Injective Y)
      (hc : ∀ a ∈ s', below Y a.1 ≤ a.2 ∧ a.2 ≤ upto Y a.1) : low f D Y ≤ low f D X :=
    ((hs'.1.change hc).low_le hf hD hY).trans hs'.le_low
  have pos : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  rcases hφ.lt_or_gt with hφ | hφ
  · -- better on the right
    have hs := Rigid.lt_right hd hφ
    have hk : z.2 ≠ upto X z.1 := fun e => by
      obtain ⟨t, a, b, c⟩ := (hs.and ((FreeCuts.upto_right X z.1).and
        (near.filter_mono nhdsWithin_le_nhds))).exists
      exact alone c (by have := FreeCuts.below_le_upto X t; omega) a
    obtain ⟨i, hi⟩ := obs (by omega)
    refine ⟨i, .inl ?_⟩
    have lim : Tendsto (fun r : ℝ => z.1 + r / 2) (𝓝[>] 0) (𝓝[>] z.1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => z.1 + r / 2 := by fun_prop
        exact (by simpa using this.tendsto 0 : Tendsto _ _ (𝓝 z.1)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have : 0 < r := hr
        simpa using this
    have st : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ {a | a ∈ s'},
        below (shift X i (-r)) a.1 ≤ a.2 ∧ a.2 ≤ upto (shift X i (-r)) a.1 := by
      refine (eventually_all_finite (List.finite_toSet s')).2 fun a ha => ?_
      by_cases e : a.1 = X i
      · filter_upwards [Rigid.count_stay_left hX i] with r hr
        have := other a ha (e.trans hi)
        rw [e, hr.1, hr.2, hi]; omega
      · filter_upwards [Rigid.tendsto_neg_right.eventually (Rigid.count_away e)] with r hr
        rw [hr.1, hr.2]; exact hs'.1.count a ha
    filter_upwards [lim.eventually hs, lim.eventually (near.filter_mono nhdsWithin_le_nhds),
      FreeCuts.count_shift_right hX i, pos.eventually (keep i hi),
      Rigid.tendsto_neg_right.eventually (FreeCuts.injective_shift hX i), st] with r a b c d e g
    rw [hi] at c
    rw [one_mul]
    exact ⟨fall d b (by omega) a, stay e g⟩
  · -- better on the left
    have hs := Rigid.lt_left hd hφ
    have hk : z.2 ≠ below X z.1 := fun e => by
      obtain ⟨t, a, b, c⟩ := (hs.and ((FreeCuts.below_left X z.1).and
        (near.filter_mono nhdsWithin_le_nhds))).exists
      exact alone c (by have := FreeCuts.below_le_upto X t; omega) a
    obtain ⟨i, hi⟩ := obs (by omega)
    refine ⟨i, .inr ?_⟩
    have lim : Tendsto (fun r : ℝ => z.1 - r / 2) (𝓝[>] 0) (𝓝[<] z.1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => z.1 - r / 2 := by fun_prop
        exact (by simpa using this.tendsto 0 : Tendsto _ _ (𝓝 z.1)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have : 0 < r := hr
        simpa using this
    have st : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ {a | a ∈ s'},
        below (shift X i r) a.1 ≤ a.2 ∧ a.2 ≤ upto (shift X i r) a.1 := by
      refine (eventually_all_finite (List.finite_toSet s')).2 fun a ha => ?_
      by_cases e : a.1 = X i
      · filter_upwards [Rigid.count_stay_right hX i] with r hr
        have := other a ha (e.trans hi)
        rw [e, hr.1, hr.2, hi]; omega
      · filter_upwards [pos.eventually (Rigid.count_away e)] with r hr
        rw [hr.1, hr.2]; exact hs'.1.count a ha
    filter_upwards [lim.eventually hs, lim.eventually (near.filter_mono nhdsWithin_le_nhds),
      FreeCuts.count_shift_left hX i, Rigid.tendsto_neg_right.eventually (keep i hi),
      pos.eventually (FreeCuts.injective_shift hX i), st] with r a b c d e g
    rw [hi] at c
    rw [neg_one_mul, neg_neg]
    exact ⟨fall d b (by omega) a, stay e g⟩

/-- All inner knots with a force at places where `f` is continuous are shared by all best cores. -/
def Common (f : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) : Prop :=
  ∀ s s', IsBest f D X s → IsBest f D X s' → ∀ u p z q v, s = u ++ p :: z :: q :: v →
    ContinuousAt f z.1 → force f n p z q ≠ 0 → z ∈ s'

/-- **Common knots.** For every density and every interval `D`, almost surely each inner knot with a
force is shared by all best cores. -/
theorem common_knots (hf : Density f) (hD : D.OrdConnected) (n : ℕ) :
    ∀ᵐ X ∂samples f n, Common f D X := by
  filter_upwards [ae_injective f n,
    ae_all_iff.2 fun i => ae_not_kink f (measurable_low f D) i 1,
    ae_all_iff.2 fun i => ae_not_kink f (measurable_low f D) i (-1)]
    with X hX s1 s2 s s' hs hs' u p z q v e hc hφ
  subst e
  by_contra hz'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hφ (by simp [force, edge, height])
  obtain ⟨i, hi | hi⟩ := kink_of_force hf hD hn hX hs hs' hz' hc hφ
  · exact s1 i hi
  · exact s2 i hi

end TameBins.Gap
