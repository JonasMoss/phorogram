module

public import FreeCuts.BalanceNull

/-!
# The balance principle

If a cut of an optimal histogram is free, then almost surely the density has the same mean on both
sides of the cut. This holds for every density on [0,1].

If the free place `z` is not an observation, the cut can move to both sides, and one side is better
unless `f` is balanced. If `z` is an observation, move this observation instead. Without balance the
least loss falls strictly on one side and does not rise on the other side. No two samples that
differ by a small shift of this observation can both have this property, so it has probability zero.
-/

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {p q z : Knot} {s u v : List Knot} {H : ℝ}

/-- Mean of `f` between two knots. -/
def mean (f : ℝ → ℝ) (p q : Knot) : ℝ := (∫ x in p.1..q.1, f x) / (q.1 - p.1)

/-- The two bins between `p` and `q` with the inner knot at `t`. -/
def cutLoss (f : ℝ → ℝ) (n : ℕ) (p q z : Knot) (t : ℝ) : ℝ :=
  binLoss f n p (t, z.2) + binLoss f n (t, z.2) q

/-! ## Moving the cut -/

theorem continuousAt_gap (hf : Integrable f) (hn : 0 < n) (h1 : p.1 < z.1) (h2 : z.1 < q.1) :
    ContinuousAt (fun t => 2 * (mean f p (t, z.2) - mean f (t, z.2) q) -
      (height n p (t, z.2) - height n (t, z.2) q)) z.1 := by
  have c1 : Continuous fun t => ∫ x in p.1..t, f x :=
    intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) _
  have c2 : Continuous fun t => ∫ x in t..q.1, f x := by
    simp only [intervalIntegral.integral_symm q.1]
    exact (intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) _).neg
  have a1 : z.1 - p.1 ≠ 0 := (sub_pos.2 h1).ne'
  have b1 : q.1 - z.1 ≠ 0 := (sub_pos.2 h2).ne'
  have a : (n : ℝ) * (z.1 - p.1) ≠ 0 := mul_ne_zero (by positivity) a1
  have b : (n : ℝ) * (q.1 - z.1) ≠ 0 := mul_ne_zero (by positivity) b1
  unfold mean height
  dsimp only
  have c3 := c1.continuousAt (x := z.1)
  have c4 := c2.continuousAt (x := z.1)
  fun_prop (disch := assumption)

theorem cutLoss_lt (hf : Integrable f) (hn : 0 < n) {t : ℝ} (h1 : p.1 < t) (h2 : t < q.1)
    (h : 0 < (height n p (t, z.2) - height n (t, z.2) q) *
      (2 * (mean f p (t, z.2) - mean f (t, z.2) q) -
        (height n p (t, z.2) - height n (t, z.2) q))) :
    cutLoss f n p q z t < binLoss f n p q := by
  have e := split_identity (z := (t, z.2)) hn h1 h2 (f := f) hf.intervalIntegrable
  have a := sub_pos.2 h1
  have b := sub_pos.2 h2
  have c := sub_pos.2 (h1.trans h2)
  have := mul_pos (div_pos (mul_pos a b) c) h
  unfold mean at this
  unfold cutLoss
  linarith

/-- At a free place without balance, the cut gets strictly better on one side. -/
theorem better_side (hf : Integrable f) (h1 : p.1 < z.1) (h2 : z.1 < q.1) (hn : 0 < n)
    (c1 : p.2 < z.2) (c2 : z.2 < q.2) (hh : height n p z = height n z q)
    (hb : mean f p z ≠ mean f z q) :
    (∀ᶠ t in 𝓝[<] z.1, cutLoss f n p q z t < binLoss f n p q) ∨
      ∀ᶠ t in 𝓝[>] z.1, cutLoss f n p q z t < binLoss f n p q := by
  have hc := continuousAt_gap hf hn h1 h2 (n := n) (f := f)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have a1 : (0 : ℝ) < z.2 - p.2 := sub_pos.2 (by exact_mod_cast c1)
  have a2 : (0 : ℝ) < q.2 - z.2 := sub_pos.2 (by exact_mod_cast c2)
  have near : ∀ᶠ t in 𝓝 z.1, p.1 < t ∧ t < q.1 := (lt_mem_nhds h1).and (gt_mem_nhds h2)
  have e0 : 2 * (mean f p (z.1, z.2) - mean f (z.1, z.2) q) -
      (height n p (z.1, z.2) - height n (z.1, z.2) q) = 2 * (mean f p z - mean f z q) := by
    rw [show ((z.1, z.2) : Knot) = z from rfl, hh]; ring
  unfold height at hh
  rcases hb.lt_or_gt with hb | hb
  · right
    have hlt := hc.eventually_lt_const (u := 0) (lt_of_eq_of_lt e0 (by linarith))
    filter_upwards [hlt.filter_mono nhdsWithin_le_nhds, near.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hpq hzt
    refine cutLoss_lt hf hn hpq.1 hpq.2 (mul_pos_of_neg_of_neg (sub_neg.2 ?_) ht)
    have hzt : z.1 < t := hzt
    have b1 := sub_pos.2 h1
    have b2 := sub_pos.2 hpq.2
    calc height n p (t, z.2) < ((z.2 : ℝ) - p.2) / (n * (z.1 - p.1)) := by
          unfold height; dsimp only; gcongr
      _ = _ := hh
      _ < height n (t, z.2) q := by unfold height; dsimp only; gcongr
  · left
    have hlt := hc.eventually_const_lt (u := 0) (lt_of_lt_of_eq (by linarith) e0.symm)
    filter_upwards [hlt.filter_mono nhdsWithin_le_nhds, near.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hpq hzt
    refine cutLoss_lt hf hn hpq.1 hpq.2 (mul_pos (sub_pos.2 ?_) ht)
    have hzt : t < z.1 := hzt
    have b1 := sub_pos.2 hpq.1
    have b2 := sub_pos.2 h2
    calc height n (t, z.2) q < ((q.2 : ℝ) - z.2) / (n * (q.1 - z.1)) := by
          unfold height; dsimp only; gcongr
      _ = _ := hh.symm
      _ < height n p (t, z.2) := by unfold height; dsimp only; gcongr

/-! ## Moving one observation -/

/-- The sample `X` with observation `i` moved by `r`. -/
abbrev shift (X : Fin n → ℝ) (i : Fin n) (r : ℝ) : Fin n → ℝ := X + Pi.single i r

theorem shift_same (X : Fin n → ℝ) (i : Fin n) (r : ℝ) : shift X i r i = X i + r := by simp [shift]

theorem shift_ne (X : Fin n → ℝ) {i j : Fin n} (h : j ≠ i) (r : ℝ) : shift X i r j = X j := by
  simp [shift, h]

theorem continuous_shift (X : Fin n → ℝ) (i j : Fin n) : Continuous fun r => shift X i r j := by
  by_cases h : j = i
  · subst h; simp only [shift_same]; fun_prop
  · simp only [shift_ne X h]; fun_prop

theorem shift_zero (X : Fin n → ℝ) (i : Fin n) : shift X i 0 = X := by simp [shift]

theorem injective_shift (hX : Function.Injective X) (i : Fin n) :
    ∀ᶠ r in 𝓝 0, Function.Injective (shift X i r) := by
  have h : ∀ᶠ r in 𝓝 0, ∀ j k, j ≠ k → shift X i r j ≠ shift X i r k :=
    eventually_all.2 fun j => eventually_all.2 fun k => by
      by_cases hjk : j = k
      · simp [hjk]
      · have hc : Continuous fun r => shift X i r j - shift X i r k :=
          (continuous_shift X i j).sub (continuous_shift X i k)
        have h0 : shift X i 0 j - shift X i 0 k ≠ 0 := by
          rw [shift_zero]; exact sub_ne_zero.2 (hX.ne hjk)
        filter_upwards [hc.continuousAt.eventually_ne h0] with r hr _ using sub_ne_zero.1 hr
  filter_upwards [h] with r hr j k e
  by_contra hjk
  exact hr j k hjk e

/-- An observation inside a bin can move a little. -/
theorem IsPartition.shift (h : IsPartition X s) {i : Fin n} (hi : ∀ a ∈ s, a.1 ≠ X i) :
    ∀ᶠ r in 𝓝 0, IsPartition (shift X i r) s := by
  have key : ∀ᶠ r in 𝓝 0, ∀ a ∈ {a | a ∈ s}, below (FreeCuts.shift X i r) a.1 = below X a.1 ∧
      upto (FreeCuts.shift X i r) a.1 = upto X a.1 := by
    refine (eventually_all_finite (List.finite_toSet s)).2 fun a ha => ?_
    have hc : Tendsto (fun r => X i + r) (𝓝 0) (𝓝 (X i)) := by
      have : Continuous fun r : ℝ => X i + r := by fun_prop
      simpa using this.tendsto 0
    have hr : ∀ᶠ r in 𝓝 0, (X i + r < a.1 ↔ X i < a.1) ∧ (X i + r ≤ a.1 ↔ X i ≤ a.1) := by
      rcases (hi a ha).lt_or_gt with l | l
      · filter_upwards [hc.eventually_const_lt l] with r hr
        exact ⟨iff_of_false hr.le.not_gt l.le.not_gt, iff_of_false hr.not_ge l.not_ge⟩
      · filter_upwards [hc.eventually_lt_const l] with r hr
        exact ⟨iff_of_true hr l, iff_of_true hr.le l.le⟩
    filter_upwards [hr] with r hr
    have e (j : Fin n) : (FreeCuts.shift X i r j < a.1 ↔ X j < a.1) ∧
        (FreeCuts.shift X i r j ≤ a.1 ↔ X j ≤ a.1) := by
      by_cases hj : j = i
      · subst hj; rw [shift_same]; exact hr
      · rw [shift_ne X hj]; exact ⟨Iff.rfl, Iff.rfl⟩
    simp only [below, upto, (e _).1, (e _).2, and_self]
  filter_upwards [key] with r hr
  exact ⟨h.chain, h.first, h.last, fun a ha => by
    rw [(hr a ha).1, (hr a ha).2]; exact h.count a ha⟩

/-- Observation `i` moves from `t` to `t - r`: the cut at `t - r/2` can count it. -/
theorem count_shift_left (hX : Function.Injective X) (i : Fin n) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    below (shift X i (-r)) (X i - r / 2) = upto X (X i) ∧
      upto (shift X i (-r)) (X i - r / 2) = upto X (X i) := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, j ≠ i → X j < X i → X j < X i - r / 2 :=
    eventually_all.2 fun j => by
      by_cases hj : X j < X i
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hj)] with r hr _ _
        linarith [hr.1, hr.2]
      · exact .of_forall fun _ _ h => (hj h).elim
  filter_upwards [h, self_mem_nhdsWithin] with r hr hr0
  have hr0 : 0 < r := hr0
  have e (j : Fin n) : (shift X i (-r) j < X i - r / 2 ↔ X j ≤ X i) ∧
      (shift X i (-r) j ≤ X i - r / 2 ↔ X j ≤ X i) := by
    by_cases hj : j = i
    · subst hj; rw [shift_same]
      exact ⟨iff_of_true (by linarith) le_rfl, iff_of_true (by linarith) le_rfl⟩
    · rw [shift_ne X hj]
      rcases (hX.ne hj).lt_or_gt with l | l
      · exact ⟨iff_of_true (hr j hj l) l.le, iff_of_true (hr j hj l).le l.le⟩
      · exact ⟨iff_of_false (by linarith) l.not_ge, iff_of_false (by linarith) l.not_ge⟩
  simp only [below, upto, (e _).1, (e _).2, and_self]

/-- Observation `i` moves from `t` to `t + r`: the cut at `t + r/2` can leave it out. -/
theorem count_shift_right (hX : Function.Injective X) (i : Fin n) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
    below (shift X i r) (X i + r / 2) = below X (X i) ∧
      upto (shift X i r) (X i + r / 2) = below X (X i) := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, j ≠ i → X i < X j → X i + r / 2 < X j :=
    eventually_all.2 fun j => by
      by_cases hj : X i < X j
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hj)] with r hr _ _
        linarith [hr.1, hr.2]
      · exact .of_forall fun _ _ h => (hj h).elim
  filter_upwards [h, self_mem_nhdsWithin] with r hr hr0
  have hr0 : 0 < r := hr0
  have e (j : Fin n) : (shift X i r j < X i + r / 2 ↔ X j < X i) ∧
      (shift X i r j ≤ X i + r / 2 ↔ X j < X i) := by
    by_cases hj : j = i
    · subst hj; rw [shift_same]
      exact ⟨iff_of_false (by linarith) (lt_irrefl _), iff_of_false (by linarith) (lt_irrefl _)⟩
    · rw [shift_ne X hj]
      rcases (hX.ne hj).lt_or_gt with l | l
      · exact ⟨iff_of_true (by linarith) l, iff_of_true (by linarith) l⟩
      · have := hr j hj l
        exact ⟨iff_of_false this.le.not_gt l.le.not_gt, iff_of_false this.not_ge l.le.not_gt⟩
  simp only [below, upto, (e _).1, (e _).2, and_self]

/-- Small moves of observation `i` in direction `σ` lower the least loss strictly, and small moves
in the other direction do not raise it. -/
def Slope (f : ℝ → ℝ) (X : Fin n → ℝ) (i : Fin n) (σ : ℝ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), least f (shift X i (σ * r)) < least f X ∧
    least f (shift X i (-(σ * r))) ≤ least f X

theorem ae_not_slope (f : ℝ → ℝ) (i : Fin n) (σ : ℝ) :
    ∀ᵐ X ∂sampleLaw f n, ¬ Slope f X i σ := by
  refine (sampleLaw_ac f n).ae_le ?_
  let E (K : ℕ) : Set (Fin n → ℝ) := {X | ∀ t : ℚ, 0 < t → t < 1 / (K + 1) →
    least f (shift X i (σ * t)) < least f X ∧ least f (shift X i (-(σ * t))) ≤ least f X}
  have mshift (r : ℝ) : Measurable fun X : Fin n → ℝ => least f (shift X i r) :=
    (measurable_least f).comp (measurable_id.add_const _)
  have mE (K : ℕ) : MeasurableSet (E K) := by
    simp only [E, ofPred_forall]
    exact .iInter fun t => .iInter fun _ => .iInter fun _ =>
      (measurableSet_lt (mshift _) (measurable_least f)).inter
        (measurableSet_le (mshift _) (measurable_least f))
  have hE (K : ℕ) : volume (E K) = 0 := by
    refine null_of_shift (mE K) i σ K fun x hx t t0 t1 hx' => ?_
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

/-! ## A free place without balance -/

theorem IsPartition.knot_ne (h : IsPartition X (u ++ p :: q :: v)) {t : ℝ} (h1 : p.1 < t)
    (h2 : t < q.1) : ∀ a ∈ u ++ p :: q :: v, a.1 ≠ t := by
  have hc : ((u ++ p :: q :: v).map Prod.fst).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.1 ((List.isChain_map _).2 (h.chain.imp fun _ _ h => h.1))
  rw [List.pairwise_map, List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hc
  intro a ha
  simp only [List.mem_append, List.mem_cons] at ha
  rcases ha with ha | rfl | rfl | ha
  · exact ((hc.2.2 a ha p (by simp)).trans h1).ne
  · exact h1.ne
  · exact h2.ne'
  · exact (h2.trans (hc.2.1.2.1 a ha)).ne'

/-- The cut at `t` with the count of `z` would be better than the optimum. -/
theorem IsOptimal.no_better (h : IsOptimal f X (u ++ p :: q :: v)) {t : ℝ} (h1 : p.1 < t)
    (h2 : t < q.1) (hc : below X t ≤ z.2 ∧ z.2 ≤ upto X t) :
    ¬ cutLoss f n p q z t < binLoss f n p q := by
  intro hl
  have := h.2 _ (h.1.insert (z := (t, z.2)) h1 h2 hc)
  rw [loss_insert] at this
  unfold cutLoss at hl
  linarith

theorem slope_of_not_balanced (hf : Integrable f) (hX : Function.Injective X)
    (h : IsOptimal f X (u ++ p :: q :: v)) (h1 : p.1 < z.1) (h2 : z.1 < q.1) (c1 : p.2 < z.2)
    (c2 : z.2 < q.2) (hz : below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1)
    (hh : height n p z = height n z q) (hb : mean f p z ≠ mean f z q) :
    ∃ i, Slope f X i 1 ∨ Slope f X i (-1) := by
  have hn : 0 < n := by have := upto_le X z.1; omega
  have near : ∀ᶠ t in 𝓝 z.1, p.1 < t ∧ t < q.1 := (lt_mem_nhds h1).and (gt_mem_nhds h2)
  have hu := upto_le_succ hX z.1
  -- the observation at `z`, and what holds after a small move of it
  have obs (hlt : below X z.1 < upto X z.1) : ∃ i, X i = z.1 := by
    by_contra! hne
    refine hlt.not_ge (Finset.card_le_card fun i => ?_)
    simpa using fun hi => lt_of_le_of_ne hi (hne i)
  have keep (i : Fin n) (hi : X i = z.1) : ∀ᶠ r in 𝓝 0, Function.Injective (shift X i r) ∧
      IsPartition (shift X i r) (u ++ p :: q :: v) :=
    (injective_shift hX i).and (h.1.shift (by rw [hi]; exact h.1.knot_ne h1 h2))
  have stay {i : Fin n} {r : ℝ} (hk : Function.Injective (shift X i r) ∧
      IsPartition (shift X i r) (u ++ p :: q :: v)) : least f (shift X i r) ≤ least f X :=
    (hk.2.least_le hf hk.1).trans h.le_least
  have fall {i : Fin n} {r t : ℝ} (hk : Function.Injective (shift X i r) ∧
      IsPartition (shift X i r) (u ++ p :: q :: v)) (ht : p.1 < t ∧ t < q.1)
      (hc : below (shift X i r) t ≤ z.2 ∧ z.2 ≤ upto (shift X i r) t)
      (hl : cutLoss f n p q z t < binLoss f n p q) : least f (shift X i r) < least f X := by
    refine ((hk.2.insert (z := (t, z.2)) ht.1 ht.2 hc).least_le hf hk.1).trans_lt
      (lt_of_lt_of_le ?_ h.le_least)
    rw [loss_insert]
    unfold cutLoss at hl
    exact_mod_cast (by linarith)
  have pos : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have neg : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝 0) := by simpa using pos.neg
  rcases better_side hf h1 h2 hn c1 c2 hh hb with hs | hs
  · -- better on the left
    have hk : z.2 ≠ below X z.1 := fun e => by
      obtain ⟨t, a, b, c⟩ := (hs.and ((below_left X z.1).and
        (near.filter_mono nhdsWithin_le_nhds))).exists
      exact h.no_better c.1 c.2 (by have := below_le_upto X t; omega) a
    obtain ⟨i, hi⟩ := obs (by omega)
    refine ⟨i, .inr ?_⟩
    have lim : Tendsto (fun r : ℝ => z.1 - r / 2) (𝓝[>] 0) (𝓝[<] z.1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => z.1 - r / 2 := by fun_prop
        exact (by simpa using this.tendsto 0 : Tendsto _ _ (𝓝 z.1)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have : 0 < r := hr
        simpa using this
    filter_upwards [lim.eventually hs, lim.eventually (near.filter_mono nhdsWithin_le_nhds),
      count_shift_left hX i, pos.eventually (keep i hi), neg.eventually (keep i hi)]
      with r a b c d e
    rw [hi] at c
    rw [neg_one_mul, neg_neg]
    exact ⟨fall e b (by omega) a, stay d⟩
  · -- better on the right
    have hk : z.2 ≠ upto X z.1 := fun e => by
      obtain ⟨t, a, b, c⟩ := (hs.and ((upto_right X z.1).and
        (near.filter_mono nhdsWithin_le_nhds))).exists
      exact h.no_better c.1 c.2 (by have := below_le_upto X t; omega) a
    obtain ⟨i, hi⟩ := obs (by omega)
    refine ⟨i, .inl ?_⟩
    have lim : Tendsto (fun r : ℝ => z.1 + r / 2) (𝓝[>] 0) (𝓝[>] z.1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => z.1 + r / 2 := by fun_prop
        exact (by simpa using this.tendsto 0 : Tendsto _ _ (𝓝 z.1)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have : 0 < r := hr
        simpa using this
    filter_upwards [lim.eventually hs, lim.eventually (near.filter_mono nhdsWithin_le_nhds),
      count_shift_right hX i, pos.eventually (keep i hi), neg.eventually (keep i hi)]
      with r a b c d e
    rw [hi] at c
    rw [one_mul]
    exact ⟨fall d b (by omega) a, stay e⟩

/-! ## Merging a run -/

theorem IsOptimal.merge (h : IsOptimal f X (u ++ p :: z :: q :: v)) (hf : Integrable f)
    (c1 : p.2 < z.2) (h1 : height n p z = H) (h2 : height n z q = H) :
    IsOptimal f X (u ++ p :: q :: v) ∧ height n p q = H := by
  have hn : 0 < n := by have := (h.1.count z (by simp)).2.trans (upto_le X z.1); omega
  have hc := h.1.chain
  rw [List.isChain_append] at hc
  simp only [List.isChain_cons_cons] at hc
  have a := hc.2.1.1.1
  have b := hc.2.1.2.1.1
  refine ⟨h.of_le h.1.remove ?_, ?_⟩
  · rw [loss_insert, free_cut hn a b hf.intervalIntegrable (h1.trans h2.symm)]; simp
  · have a' := sub_pos.2 a
    have b' := sub_pos.2 b
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    unfold height at h1 h2 ⊢
    rw [div_eq_iff (by positivity)] at h1 h2
    rw [div_eq_iff (by nlinarith)]
    linarith

/-- Adjacent occupied bins that all have height `H`. -/
def IsRun (n : ℕ) (H : ℝ) (w : List Knot) : Prop :=
  w.IsChain fun p q => p.2 < q.2 ∧ height n p q = H

theorem IsOptimal.merge_run (hf : Integrable f) (w : List Knot) (u : List Knot) (p : Knot)
    (h : IsOptimal f X (u ++ p :: (w ++ q :: v))) (hw : IsRun n H (p :: (w ++ [q]))) :
    IsOptimal f X (u ++ p :: q :: v) ∧ p.2 < q.2 ∧ height n p q = H := by
  induction w generalizing u p with
  | nil => exact ⟨h, by simpa [IsRun] using hw⟩
  | cons r w ih =>
    simp only [IsRun, List.cons_append, List.isChain_cons_cons] at hw
    obtain ⟨a, b, c⟩ := ih (u ++ [p]) r (by simpa using h) hw.2
    obtain ⟨a', c'⟩ := IsOptimal.merge (by simpa using a) hf hw.1.1 hw.1.2 c
    exact ⟨a', hw.1.1.trans b, c'⟩

/-! ## The theorems -/

/-- **Balance.** Almost surely: if a bin from `p` to `q` of an optimal histogram can be cut at `z`
into two occupied bins of equal height, then `f` has the same mean on both sides of `z`. -/
theorem balance_cut (hf : IsDensity f) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, ∀ u p q v z, IsOptimal f X (u ++ p :: q :: v) →
      p.1 < z.1 → z.1 < q.1 → p.2 < z.2 → z.2 < q.2 → below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1 →
      height n p z = height n z q → mean f p z = mean f z q := by
  filter_upwards [ae_injective f n, ae_all_iff.2 fun i => ae_not_slope f i 1,
    ae_all_iff.2 fun i => ae_not_slope f i (-1)] with X hX s1 s2 u p q v z h h1 h2 c1 c2 hz hh
  by_contra hb
  obtain ⟨i, hi | hi⟩ := slope_of_not_balanced hf.integrable hX h h1 h2 c1 c2 hz hh hb
  · exact s1 i hi
  · exact s2 i hi

/-- **Balance.** Almost surely: if two adjacent occupied bins of an optimal histogram have equal
height, then `f` has the same mean on both bins. -/
theorem balance (hf : IsDensity f) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, ∀ u p z q v, IsOptimal f X (u ++ p :: z :: q :: v) →
      p.2 < z.2 → z.2 < q.2 → height n p z = height n z q → mean f p z = mean f z q := by
  filter_upwards [balance_cut hf n] with X hX u p z q v h c1 c2 hh
  have hc := h.1.chain
  rw [List.isChain_append] at hc
  simp only [List.isChain_cons_cons] at hc
  exact hX u p q v z (h.merge hf.integrable c1 hh rfl).1 hc.2.1.1.1 hc.2.1.2.1.1 c1 c2
    (h.1.count z (by simp)) hh

/-- **Balance on a run.** Almost surely: if all bins from `p` to `q` of an optimal histogram are
occupied and have equal height, and `z` is a knot between them, then `f` has the same mean from `p`
to `z` and from `z` to `q`. -/
theorem balance_run (hf : IsDensity f) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, ∀ u p w z w' q v H,
      IsOptimal f X (u ++ p :: (w ++ z :: (w' ++ q :: v))) →
      IsRun n H (p :: (w ++ z :: (w' ++ [q]))) → mean f p z = mean f z q := by
  filter_upwards [balance hf n] with X hX u p w z w' q v H h hr
  have hr' : IsRun n H ((p :: (w ++ [z])) ++ (w' ++ [q])) ∧
      IsRun n H ((p :: w) ++ z :: (w' ++ [q])) :=
    ⟨by simpa using hr, by simpa using hr⟩
  obtain ⟨a, c2, e2⟩ := IsOptimal.merge_run hf.integrable w' (u ++ p :: w) z (by simpa using h)
    (List.isChain_append.1 hr'.2).2.1
  obtain ⟨b, c1, e1⟩ := IsOptimal.merge_run (v := q :: v) hf.integrable w u p (by simpa using a)
    (List.isChain_append.1 hr'.1).1
  exact hX u p z q v b c1 c2 (e1.trans e2.symm)

end FreeCuts
