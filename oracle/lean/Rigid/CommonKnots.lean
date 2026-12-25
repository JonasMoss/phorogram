module

public import Rigid.Interface

/-!
# Part A: knots with a force are common

Let `z` be a knot of a best histogram `s`, with force `φ`. If `φ < 0`, the loss falls when the knot
moves to the right. So `z` cannot do this alone: it lies at an observation and leaves it out. Move
this observation to the right, and the knot half as far: the least loss falls strictly. Let `s'` be
a best histogram without the knot `z`. It has no knot at this place, or one that counts the
observation. So `s'` stays a partition if the observation moves to the left, and the least loss does
not rise. Samples with this property are null by `ae_not_slope`. The case `φ > 0` is the mirror
image.
-/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace Rigid
open FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {p q z : Knot} {s s' u v : List Knot}

/-! ## The force is a derivative -/

theorem hasDerivAt_right (hf : IsDensity f) (hn : 0 < n) (hc : ContinuousAt f z.1)
    (h : p.1 < z.1) :
    HasDerivAt (fun t => binLoss f n p (t, z.2)) (-edge f n p z z.1) z.1 := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have a : z.1 - p.1 ≠ 0 := (sub_pos.2 h).ne'
  have b : (n : ℝ) * (z.1 - p.1) ≠ 0 := mul_ne_zero n0 a
  have d1 : HasDerivAt (fun t : ℝ => t - p.1) 1 z.1 := (hasDerivAt_id z.1).sub_const _
  have d2 := (hasDerivAt_const z.1 ((z.2 : ℝ) - p.2)).fun_div (d1.const_mul (n : ℝ)) b
  have d3 : HasDerivAt (fun t => ∫ x in p.1..t, f x) (f z.1) z.1 :=
    intervalIntegral.integral_hasDerivAt_right hf.integrable.intervalIntegrable
      hf.meas.stronglyMeasurable.stronglyMeasurableAtFilter hc
  have := ((d2.fun_pow 2).fun_mul d1).fun_sub ((d2.const_mul 2).fun_mul d3)
  unfold binLoss height
  refine this.congr_deriv ?_
  unfold edge height mean
  generalize (∫ x in p.1..z.1, f x) = P
  clear this d1 d2 d3 b
  generalize z.1 - p.1 = h at *
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

theorem hasDerivAt_left (hf : IsDensity f) (hn : 0 < n) (hc : ContinuousAt f z.1)
    (h : z.1 < q.1) :
    HasDerivAt (fun t => binLoss f n (t, z.2) q) (edge f n z q z.1) z.1 := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have a : q.1 - z.1 ≠ 0 := (sub_pos.2 h).ne'
  have b : (n : ℝ) * (q.1 - z.1) ≠ 0 := mul_ne_zero n0 a
  have d1 : HasDerivAt (fun t : ℝ => q.1 - t) (-1) z.1 := (hasDerivAt_id z.1).const_sub _
  have d2 := (hasDerivAt_const z.1 ((q.2 : ℝ) - z.2)).fun_div (d1.const_mul (n : ℝ)) b
  have d3 : HasDerivAt (fun t => ∫ x in t..q.1, f x) (-f z.1) z.1 :=
    intervalIntegral.integral_hasDerivAt_left hf.integrable.intervalIntegrable
      hf.meas.stronglyMeasurable.stronglyMeasurableAtFilter hc
  have := ((d2.fun_pow 2).fun_mul d1).fun_sub ((d2.const_mul 2).fun_mul d3)
  unfold binLoss height
  refine this.congr_deriv ?_
  unfold edge height mean
  generalize (∫ x in z.1..q.1, f x) = P
  clear this d1 d2 d3 b
  generalize q.1 - z.1 = h at *
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

theorem hasDerivAt_cutLoss (hf : IsDensity f) (hn : 0 < n) (hc : ContinuousAt f z.1)
    (h1 : p.1 < z.1) (h2 : z.1 < q.1) :
    HasDerivAt (cutLoss f n p q z) (force f n p z q) z.1 :=
  ((hasDerivAt_right hf hn hc h1).fun_add (hasDerivAt_left hf hn hc h2)).congr_deriv
    (by unfold force; ring)

/-- With a negative derivative the function is smaller on the right. -/
theorem lt_right {g : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt g d x) (hd : d < 0) :
    ∀ᶠ t in 𝓝[>] x, g t < g x := by
  have := (hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono x (show Ioi x ⊆ {x}ᶜ from fun t ht => mem_compl_singleton_iff.2 (ne_of_gt ht)))
  filter_upwards [this.eventually_lt_const hd, self_mem_nhdsWithin] with t ht hx
  have hx : 0 < t - x := sub_pos.2 hx
  rw [slope_def_field, div_neg_iff] at ht
  rcases ht with ht | ht <;> linarith

/-- With a positive derivative the function is smaller on the left. -/
theorem lt_left {g : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt g d x) (hd : 0 < d) :
    ∀ᶠ t in 𝓝[<] x, g t < g x := by
  have := (hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono x (show Iio x ⊆ {x}ᶜ from fun t ht => mem_compl_singleton_iff.2 (ne_of_lt ht)))
  filter_upwards [this.eventually_const_lt hd, self_mem_nhdsWithin] with t ht hx
  have hx : t - x < 0 := sub_neg.2 hx
  rw [slope_def_field, div_pos_iff] at ht
  rcases ht with ht | ht <;> linarith

/-! ## Moving an observation at a knot of the other histogram -/

theorem count_stay_left (hX : Function.Injective X) (i : Fin n) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    below (shift X i (-r)) (X i) = upto X (X i) ∧
      upto (shift X i (-r)) (X i) = upto X (X i) := by
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  have e (j : Fin n) : (shift X i (-r) j < X i ↔ X j ≤ X i) ∧
      (shift X i (-r) j ≤ X i ↔ X j ≤ X i) := by
    by_cases hj : j = i
    · subst hj; rw [shift_same]
      exact ⟨iff_of_true (by linarith) le_rfl, iff_of_true (by linarith) le_rfl⟩
    · rw [shift_ne X hj]
      exact ⟨⟨le_of_lt, fun h => lt_of_le_of_ne h (hX.ne hj)⟩, Iff.rfl⟩
  simp only [below, upto, (e _).1, (e _).2, and_self]

theorem count_stay_right (hX : Function.Injective X) (i : Fin n) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    below (shift X i r) (X i) = below X (X i) ∧
      upto (shift X i r) (X i) = below X (X i) := by
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  have e (j : Fin n) : (shift X i r j < X i ↔ X j < X i) ∧
      (shift X i r j ≤ X i ↔ X j < X i) := by
    by_cases hj : j = i
    · subst hj; rw [shift_same]
      exact ⟨iff_of_false (by linarith) (lt_irrefl _), iff_of_false (by linarith) (lt_irrefl _)⟩
    · rw [shift_ne X hj]
      exact ⟨Iff.rfl, ⟨fun h => lt_of_le_of_ne h (hX.ne hj), le_of_lt⟩⟩
  simp only [below, upto, (e _).1, (e _).2, and_self]

/-- Knots away from observation `i` keep their counts if it moves a little. -/
theorem count_away {i : Fin n} {t : ℝ} (h : t ≠ X i) : ∀ᶠ r in 𝓝 0,
    below (shift X i r) t = below X t ∧ upto (shift X i r) t = upto X t := by
  have hc : Tendsto (fun r => X i + r) (𝓝 0) (𝓝 (X i)) := by
    have : Continuous fun r : ℝ => X i + r := by fun_prop
    simpa using this.tendsto 0
  have hr : ∀ᶠ r in 𝓝 0, (X i + r < t ↔ X i < t) ∧ (X i + r ≤ t ↔ X i ≤ t) := by
    rcases h.lt_or_gt with l | l
    · filter_upwards [hc.eventually_const_lt l] with r hr
      exact ⟨iff_of_false hr.le.not_gt l.le.not_gt, iff_of_false hr.not_ge l.not_ge⟩
    · filter_upwards [hc.eventually_lt_const l] with r hr
      exact ⟨iff_of_true hr l, iff_of_true hr.le l.le⟩
  filter_upwards [hr] with r hr
  have e (j : Fin n) : (shift X i r j < t ↔ X j < t) ∧ (shift X i r j ≤ t ↔ X j ≤ t) := by
    by_cases hj : j = i
    · subst hj; rw [shift_same]; exact hr
    · rw [shift_ne X hj]; exact ⟨Iff.rfl, Iff.rfl⟩
  simp only [below, upto, (e _).1, (e _).2, and_self]

theorem tendsto_neg_right : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝 0) := by
  have : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using this.neg

/-- Observation `i` can move to the left if a knot at its place counts it. -/
theorem stay_left (hX : Function.Injective X) (h : IsPartition X s) {i : Fin n}
    (hi : ∀ a ∈ s, a.1 = X i → a.2 = upto X (X i)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsPartition (shift X i (-r)) s := by
  have key : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ {a | a ∈ s},
      below (shift X i (-r)) a.1 ≤ a.2 ∧ a.2 ≤ upto (shift X i (-r)) a.1 := by
    refine (eventually_all_finite (List.finite_toSet s)).2 fun a ha => ?_
    by_cases e : a.1 = X i
    · filter_upwards [count_stay_left hX i] with r hr
      rw [e, hr.1, hr.2, hi a ha e]; exact ⟨le_rfl, le_rfl⟩
    · filter_upwards [tendsto_neg_right.eventually (count_away e)] with r hr
      rw [hr.1, hr.2]; exact h.count a ha
  filter_upwards [key] with r hr using ⟨h.chain, h.first, h.last, hr⟩

/-- Observation `i` can move to the right if a knot at its place leaves it out. -/
theorem stay_right (hX : Function.Injective X) (h : IsPartition X s) {i : Fin n}
    (hi : ∀ a ∈ s, a.1 = X i → a.2 = below X (X i)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsPartition (shift X i r) s := by
  have key : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ {a | a ∈ s},
      below (shift X i r) a.1 ≤ a.2 ∧ a.2 ≤ upto (shift X i r) a.1 := by
    refine (eventually_all_finite (List.finite_toSet s)).2 fun a ha => ?_
    by_cases e : a.1 = X i
    · filter_upwards [count_stay_right hX i] with r hr
      rw [e, hr.1, hr.2, hi a ha e]; exact ⟨le_rfl, le_rfl⟩
    · filter_upwards [(count_away e).filter_mono nhdsWithin_le_nhds] with r hr
      rw [hr.1, hr.2]; exact h.count a ha
  filter_upwards [key] with r hr using ⟨h.chain, h.first, h.last, hr⟩

/-! ## The slope of the least loss -/

/-- The loss of `s` if its knot `z` moves to `t`. -/
theorem loss_move (u v : List Knot) (p z q : Knot) (t : ℝ) :
    loss f n (u ++ p :: (t, z.2) :: q :: v) =
      loss f n (u ++ p :: z :: q :: v) + (cutLoss f n p q z t - cutLoss f n p q z z.1) := by
  rw [loss_insert u v p z q, loss_insert u v p (t, z.2) q]; unfold cutLoss; ring

/-- A knot with a force that another best histogram does not have gives a kink of the least loss. -/
theorem slope_of_force (hf : IsDensity f) (hn : 0 < n) (hX : Function.Injective X)
    (h : IsOptimal f X (u ++ p :: z :: q :: v)) (hs' : IsOptimal f X s') (hz' : z ∉ s')
    (hc : ContinuousAt f z.1) (hφ : force f n p z q ≠ 0) :
    ∃ i, Slope f X i 1 ∨ Slope f X i (-1) := by
  have hch := h.1.chain
  rw [List.isChain_append] at hch
  simp only [List.isChain_cons_cons] at hch
  have h1 : p.1 < z.1 := hch.2.1.1.1
  have h2 : z.1 < q.1 := hch.2.1.2.1.1
  have hz := h.1.count z (by simp)
  have hu := upto_le_succ hX z.1
  have hd := hasDerivAt_cutLoss hf hn hc h1 h2
  have near : ∀ᶠ t in 𝓝 z.1, p.1 < t ∧ t < q.1 := (lt_mem_nhds h1).and (gt_mem_nhds h2)
  have obs (hlt : below X z.1 < upto X z.1) : ∃ i, X i = z.1 := by
    by_contra! hne
    refine hlt.not_ge (Finset.card_le_card fun i => ?_)
    simpa using fun hi => lt_of_le_of_ne hi (hne i)
  -- the knot cannot get better alone
  have alone {t : ℝ} (ht : p.1 < t ∧ t < q.1) (hct : below X t ≤ z.2 ∧ z.2 ≤ upto X t)
      (hl : cutLoss f n p q z t < cutLoss f n p q z z.1) : False := by
    have := h.2 _ (h.1.remove.insert (z := (t, z.2)) ht.1 ht.2 hct)
    rw [loss_move u v p z q t] at this
    linarith
  have keep (i : Fin n) (hi : X i = z.1) : ∀ᶠ r in 𝓝 0, Function.Injective (shift X i r) ∧
      IsPartition (shift X i r) (u ++ p :: q :: v) :=
    (injective_shift hX i).and (h.1.remove.shift (by
      rw [hi]; exact h.1.remove.knot_ne h1 h2))
  have fall {i : Fin n} {r t : ℝ} (hk : Function.Injective (shift X i r) ∧
      IsPartition (shift X i r) (u ++ p :: q :: v)) (ht : p.1 < t ∧ t < q.1)
      (hct : below (shift X i r) t ≤ z.2 ∧ z.2 ≤ upto (shift X i r) t)
      (hl : cutLoss f n p q z t < cutLoss f n p q z z.1) :
      least f (shift X i r) < least f X := by
    refine ((hk.2.insert (z := (t, z.2)) ht.1 ht.2 hct).least_le hf.integrable hk.1).trans_lt
      (lt_of_lt_of_le ?_ h.le_least)
    rw [loss_move u v p z q t]
    exact_mod_cast (by linarith)
  -- the other histogram has no knot here, or one with the other count
  have other (a : Knot) (ha : a ∈ s') (e : a.1 = z.1) :
      a.2 ≠ z.2 ∧ below X z.1 ≤ a.2 ∧ a.2 ≤ upto X z.1 :=
    ⟨fun e' => hz' (Prod.ext e e' ▸ ha), e ▸ hs'.1.count a ha⟩
  have pos : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  rcases hφ.lt_or_gt with hφ | hφ
  · -- better on the right
    have hs := lt_right hd hφ
    have hk : z.2 ≠ upto X z.1 := fun e => by
      obtain ⟨t, a, b, c⟩ := (hs.and ((upto_right X z.1).and
        (near.filter_mono nhdsWithin_le_nhds))).exists
      exact alone c (by have := below_le_upto X t; omega) a
    obtain ⟨i, hi⟩ := obs (by omega)
    refine ⟨i, .inl ?_⟩
    have lim : Tendsto (fun r : ℝ => z.1 + r / 2) (𝓝[>] 0) (𝓝[>] z.1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => z.1 + r / 2 := by fun_prop
        exact (by simpa using this.tendsto 0 : Tendsto _ _ (𝓝 z.1)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have : 0 < r := hr
        simpa using this
    have st := stay_left hX hs'.1 (i := i) fun a ha e => by
      rw [hi] at e ⊢; have := other a ha e; omega
    filter_upwards [lim.eventually hs, lim.eventually (near.filter_mono nhdsWithin_le_nhds),
      count_shift_right hX i, pos.eventually (keep i hi),
      tendsto_neg_right.eventually (injective_shift hX i), st] with r a b c d e g
    rw [hi] at c
    rw [one_mul]
    exact ⟨fall d b (by omega) a, (g.least_le hf.integrable e).trans hs'.le_least⟩
  · -- better on the left
    have hs := lt_left hd hφ
    have hk : z.2 ≠ below X z.1 := fun e => by
      obtain ⟨t, a, b, c⟩ := (hs.and ((below_left X z.1).and
        (near.filter_mono nhdsWithin_le_nhds))).exists
      exact alone c (by have := below_le_upto X t; omega) a
    obtain ⟨i, hi⟩ := obs (by omega)
    refine ⟨i, .inr ?_⟩
    have lim : Tendsto (fun r : ℝ => z.1 - r / 2) (𝓝[>] 0) (𝓝[<] z.1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => z.1 - r / 2 := by fun_prop
        exact (by simpa using this.tendsto 0 : Tendsto _ _ (𝓝 z.1)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have : 0 < r := hr
        simpa using this
    have st := stay_right hX hs'.1 (i := i) fun a ha e => by
      rw [hi] at e ⊢; have := other a ha e; omega
    filter_upwards [lim.eventually hs, lim.eventually (near.filter_mono nhdsWithin_le_nhds),
      count_shift_left hX i, tendsto_neg_right.eventually (keep i hi),
      pos.eventually (injective_shift hX i), st] with r a b c d e g
    rw [hi] at c
    rw [neg_one_mul, neg_neg]
    exact ⟨fall d b (by omega) a, (g.least_le hf.integrable e).trans hs'.le_least⟩

/-- An inner knot lies strictly between 0 and 1. -/
theorem inner_mem (h : IsPartition X (u ++ p :: z :: q :: v)) : z.1 ∈ Ioo (0 : ℝ) 1 := by
  have hc : ((u ++ p :: z :: q :: v).map Prod.fst).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.1 ((List.isChain_map _).2 (h.chain.imp fun _ _ h => h.1))
  rw [List.pairwise_map, List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hc
  constructor
  · have h0 : ((0, 0) : Knot) ∈ u ++ [p] := by
      have := h.first
      cases u <;> simp_all
    rcases List.mem_append.1 h0 with h0 | h0
    · exact hc.2.2 _ h0 z (by simp)
    · rw [List.mem_singleton] at h0
      have := hc.2.1.1 z (by simp)
      rwa [← h0] at this
  · have h1 : ((1, n) : Knot) ∈ q :: v := by
      have := h.last
      rw [List.getLast?_append, List.getLast?_cons_cons, List.getLast?_cons_cons] at this
      exact List.mem_of_getLast? (by simpa [List.getLast?_cons] using this)
    exact hc.2.1.2.1 _ h1

/-- **Part A.** Almost surely each knot with a force is shared by all best histograms. -/
theorem common_knots : CommonKnots := by
  intro f hf hc n
  filter_upwards [ae_injective f n, ae_all_iff.2 fun i => ae_not_slope f i 1,
    ae_all_iff.2 fun i => ae_not_slope f i (-1)] with X hX s1 s2 s s' hs hs' u p z q v e hφ
  subst e
  by_contra hz'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hφ (by simp [force, edge, height])
  have hz := inner_mem hs.1
  obtain ⟨i, hi | hi⟩ := slope_of_force hf hn hX hs hs' hz'
    (hc.continuousAt (Icc_mem_nhds hz.1 hz.2)) hφ
  · exact s1 i hi
  · exact s2 i hi

end Rigid
