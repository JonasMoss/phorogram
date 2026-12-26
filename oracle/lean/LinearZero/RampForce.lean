module

public import Rigid.CommonKnots

/-!
# Equal forces at a common knot

Let two best histograms have the same knot `z`, with the same number of observations to the left.
Then almost surely the force at `z` is the same in both (`equal_force`). This holds for every
density that is continuous on [0,1].

If there is no observation at `z`, both forces are zero, because the knot can move alone. If
observation `i` is at `z`, move this observation and the knot together by `r`. With a force `φ` in
one histogram and a force `φ' > φ` in the other, take a rational number `ρ` between them. The least
loss then grows by less than `ρ r` for small `r > 0`, and falls by more than `ρ |r|` for small
`r < 0`. No two samples that differ by a small shift of observation `i` can both have this property,
so it has probability zero (`ae_not_tilt`).

The two histograms can exchange their parts to the left of `z` (`swap`). So also the values of
`edge` at `z` are the same, on the left and on the right (`equal_edge`).
-/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace LinearZero
open FreeCuts Rigid

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {p q p' q' z : Knot} {s u v u' v' : List Knot}

/-! ## The null set -/

/-- For small shifts of observation `i`, the least loss lies below the line with slope `ρ`, on both
sides. -/
def Tilt (f : ℝ → ℝ) (X : Fin n → ℝ) (i : Fin n) (ρ : ℝ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), least f (shift X i r) < least f X + (ρ * r : ℝ) ∧
    least f (shift X i (-r)) < least f X + (-(ρ * r) : ℝ)

/-- Two numbers cannot lie below each other. -/
theorem not_below {a b : EReal} {c : ℝ} (h1 : b < a + (c : ℝ)) (h2 : a < b + (-c : ℝ)) : False := by
  induction a using EReal.rec with
  | bot => simp at h1
  | top => simp at h2
  | coe a =>
    induction b using EReal.rec with
    | bot => simp at h2
    | top => simp at h1
    | coe b =>
      have h1 : b < a + c := by exact_mod_cast h1
      have h2 : a < b + -c := by exact_mod_cast h2
      linarith

theorem ae_not_tilt (f : ℝ → ℝ) (i : Fin n) (ρ : ℝ) :
    ∀ᵐ X ∂sampleLaw f n, ¬ Tilt f X i ρ := by
  refine (sampleLaw_ac f n).ae_le ?_
  let E (K : ℕ) : Set (Fin n → ℝ) := {X | ∀ t : ℚ, 0 < t → t < 1 / (K + 1) →
    least f (shift X i t) < least f X + (ρ * t : ℝ) ∧
      least f (shift X i (-t)) < least f X + (-(ρ * t) : ℝ)}
  have mshift (r : ℝ) : Measurable fun X : Fin n → ℝ => least f (shift X i r) :=
    (measurable_least f).comp (measurable_id.add_const _)
  have mline (c : ℝ) : Measurable fun X : Fin n → ℝ => least f X + (c : EReal) :=
    (measurable_least f).add_const _
  have mE (K : ℕ) : MeasurableSet (E K) := by
    simp only [E, ofPred_forall]
    exact .iInter fun t => .iInter fun _ => .iInter fun _ =>
      (measurableSet_lt (mshift _) (mline _)).inter (measurableSet_lt (mshift _) (mline _))
  have hE (K : ℕ) : volume (E K) = 0 := by
    refine null_of_shift (mE K) i 1 K fun x hx t t0 t1 hx' => ?_
    rw [one_mul] at hx'
    have a := (hx t t0 t1).1
    have b := (hx' t t0 t1).2
    have e : shift (x + Pi.single i (t : ℝ)) i (-t) = x := by
      rw [shift, Pi.single_neg]; abel
    rw [e] at b
    exact not_below a b
  have : ∀ᵐ X : Fin n → ℝ, ∀ K, X ∉ E K :=
    ae_all_iff.2 fun K => measure_eq_zero_iff_ae_notMem.1 (hE K)
  filter_upwards [this] with X hX hs
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ from hδ)
  refine hX K fun t t0 t1 => h ⟨by exact_mod_cast t0, lt_trans ?_ hK⟩
  have : (t : ℝ) < ((1 / (K + 1) : ℚ) : ℝ) := Rat.cast_lt.2 t1
  simpa using this

/-! ## The knot moves alone, or with its observation -/

/-- Without an observation at `t` the counts stay the same near `t`. -/
theorem count_near {t : ℝ} (h : ∀ i, X i ≠ t) :
    ∀ᶠ r in 𝓝 t, below X r = below X t ∧ upto X r = upto X t := by
  have key : ∀ᶠ r in 𝓝 t, ∀ i, (X i < r ↔ X i < t) ∧ (X i ≤ r ↔ X i ≤ t) :=
    eventually_all.2 fun i => by
      rcases (h i).lt_or_gt with l | l
      · filter_upwards [lt_mem_nhds l] with r hr
        exact ⟨iff_of_true hr l, iff_of_true hr.le l.le⟩
      · filter_upwards [gt_mem_nhds l] with r hr
        exact ⟨iff_of_false hr.le.not_gt l.le.not_gt, iff_of_false hr.not_ge l.not_ge⟩
  filter_upwards [key] with r hr
  simp only [below, upto, (hr _).1, (hr _).2, and_self]

/-- If observation `i` moves a little, the counts move with it. -/
theorem count_follow (hX : Function.Injective X) (i : Fin n) : ∀ᶠ r in 𝓝 (0 : ℝ),
    below (shift X i r) (X i + r) = below X (X i) ∧
      upto (shift X i r) (X i + r) = upto X (X i) := by
  have hc : Tendsto (fun r => X i + r) (𝓝 0) (𝓝 (X i)) := by
    have : Continuous fun r : ℝ => X i + r := by fun_prop
    simpa using this.tendsto 0
  have key : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ j, (shift X i r j < X i + r ↔ X j < X i) ∧
      (shift X i r j ≤ X i + r ↔ X j ≤ X i) := eventually_all.2 fun j => by
    by_cases hj : j = i
    · subst hj; simp only [shift_same]; simp
    · simp only [shift_ne X hj]
      rcases (hX.ne hj).lt_or_gt with l | l
      · filter_upwards [hc.eventually_const_lt l] with r hr
        exact ⟨iff_of_true hr l, iff_of_true hr.le l.le⟩
      · filter_upwards [hc.eventually_lt_const l] with r hr
        exact ⟨iff_of_false hr.le.not_gt l.le.not_gt, iff_of_false hr.not_ge l.not_ge⟩
  filter_upwards [key] with r hr
  simp only [below, upto, (hr _).1, (hr _).2, and_self]

theorem order (h : IsPartition X (u ++ p :: z :: q :: v)) : p.1 < z.1 ∧ z.1 < q.1 := by
  have hc := h.chain
  rw [List.isChain_append] at hc
  simp only [List.isChain_cons_cons] at hc
  exact ⟨hc.2.1.1.1, hc.2.1.2.1.1⟩

/-- A knot away from the observations has no force. -/
theorem force_zero (hf : IsDensity f) (hn : 0 < n) (h : IsOptimal f X (u ++ p :: z :: q :: v))
    (hc : ContinuousAt f z.1) (hz : ∀ i, X i ≠ z.1) : force f n p z q = 0 := by
  obtain ⟨h1, h2⟩ := order h.1
  have hd := hasDerivAt_cutLoss hf hn hc h1 h2
  have near : ∀ᶠ t in 𝓝 z.1, (p.1 < t ∧ t < q.1) ∧
      below X t = below X z.1 ∧ upto X t = upto X z.1 :=
    ((lt_mem_nhds h1).and (gt_mem_nhds h2)).and (count_near hz)
  have hk := h.1.count z (by simp)
  have alone {t : ℝ} (ht : (p.1 < t ∧ t < q.1) ∧
      below X t = below X z.1 ∧ upto X t = upto X z.1)
      (hl : cutLoss f n p q z t < cutLoss f n p q z z.1) : False := by
    have := h.2 _ (h.1.remove.insert (z := (t, z.2)) ht.1.1 ht.1.2
      (by rw [ht.2.1, ht.2.2]; exact hk))
    rw [loss_move u v p z q t] at this
    linarith
  by_contra hφ
  rcases Ne.lt_or_gt hφ with hφ | hφ
  · obtain ⟨t, a, b⟩ := ((lt_right hd hφ).and (near.filter_mono nhdsWithin_le_nhds)).exists
    exact alone b a
  · obtain ⟨t, a, b⟩ := ((lt_left hd hφ).and (near.filter_mono nhdsWithin_le_nhds)).exists
    exact alone b a

/-- The least loss after a small move of the observation at `z`, if `z` moves with it. -/
theorem least_move (hf : IsDensity f) (hX : Function.Injective X)
    (h : IsOptimal f X (u ++ p :: z :: q :: v)) {i : Fin n} (hi : X i = z.1) :
    ∀ᶠ r in 𝓝 (0 : ℝ), least f (shift X i r) ≤
      least f X + ((cutLoss f n p q z (z.1 + r) - cutLoss f n p q z z.1 : ℝ) : EReal) := by
  obtain ⟨h1, h2⟩ := order h.1
  have hk := h.1.count z (by simp)
  have hc : Tendsto (fun r => z.1 + r) (𝓝 0) (𝓝 z.1) := by
    have : Continuous fun r : ℝ => z.1 + r := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [injective_shift hX i,
    h.1.remove.shift (i := i) (by rw [hi]; exact h.1.remove.knot_ne h1 h2),
    hc.eventually (lt_mem_nhds h1), hc.eventually (gt_mem_nhds h2), count_follow hX i]
    with r a b c d e
  rw [hi] at e
  have := (b.insert (z := (z.1 + r, z.2)) c d (by rw [e.1, e.2]; exact hk)).least_le
    hf.integrable a
  rw [loss_move u v p z q] at this
  refine this.trans ?_
  rw [EReal.coe_add]
  exact add_le_add_left h.le_least _

/-! ## The theorems of this file -/

/-- Two best histograms with a common knot can exchange their parts. -/
theorem swap (h : IsOptimal f X (u ++ z :: v)) (h' : IsOptimal f X (u' ++ z :: v')) :
    IsOptimal f X (u ++ z :: v') := by
  have cross {u v u' v' : List Knot} (h : IsPartition X (u ++ z :: v))
      (h' : IsPartition X (u' ++ z :: v')) : IsPartition X (u ++ z :: v') := by
    refine ⟨?_, ?_, ?_, fun a ha => ?_⟩
    · exact List.isChain_split.2 ⟨(List.isChain_split.1 h.chain).1,
        (List.isChain_split.1 h'.chain).2⟩
    · have := h.first
      cases u <;> simpa using this
    · have := h'.last
      simpa [List.getLast?_append, List.getLast?_cons] using this
    · rcases List.mem_append.1 ha with ha | ha
      · exact h.count a (by simp [ha])
      · exact h'.count a (List.mem_append_right _ ha)
  have a := h.2 _ (cross h.1 h'.1)
  have b := h'.2 _ (cross h'.1 h.1)
  refine h.of_le (cross h.1 h'.1) ?_
  rw [loss_append u' z v', loss_append u' z v] at b
  rw [loss_append u z v', loss_append u z v]
  linarith

theorem equal_force (hf : IsDensity f) (hc : ContinuousOn f (Icc 0 1)) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, ∀ u p z q v u' p' q' v', IsOptimal f X (u ++ p :: z :: q :: v) →
      IsOptimal f X (u' ++ p' :: z :: q' :: v') → force f n p z q = force f n p' z q' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact .of_forall fun X u p z q v u' p' q' v' _ _ => by simp [force, edge, height]
  filter_upwards [ae_injective f n, ae_all_iff.2 fun i => ae_all_iff.2 fun ρ : ℚ =>
    ae_not_tilt f i ρ] with X hX ht
  have key : ∀ u p z q v u' p' q' v', IsOptimal f X (u ++ p :: z :: q :: v) →
      IsOptimal f X (u' ++ p' :: z :: q' :: v') → ¬ force f n p z q < force f n p' z q' := by
    intro u p z q v u' p' q' v' h h' hl
    have hz := inner_mem h.1
    have hcz := hc.continuousAt (Icc_mem_nhds hz.1 hz.2)
    by_cases hi : ∃ i, X i = z.1
    · obtain ⟨i, hi⟩ := hi
      obtain ⟨ρ, l1, l2⟩ := exists_rat_btwn hl
      refine ht i ρ ?_
      have line : HasDerivAt (fun t : ℝ => (ρ : ℝ) * (t - z.1)) ρ z.1 := by
        simpa using ((hasDerivAt_id z.1).sub_const z.1).const_mul (ρ : ℝ)
      have d1 := (hasDerivAt_cutLoss hf hn hcz (order h.1).1 (order h.1).2).fun_sub line
      have d2 := (hasDerivAt_cutLoss hf hn hcz (order h'.1).1 (order h'.1).2).fun_sub line
      have e1 := lt_right d1 (by linarith)
      have e2 := lt_left d2 (by linarith)
      have lim1 : Tendsto (fun r : ℝ => z.1 + r) (𝓝[>] 0) (𝓝[>] z.1) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Continuous fun r : ℝ => z.1 + r := by fun_prop
          exact (by simpa using this.tendsto 0 : Tendsto _ _ (𝓝 z.1)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          have : 0 < r := hr
          simpa using this
      have lim2 : Tendsto (fun r : ℝ => z.1 + -r) (𝓝[>] 0) (𝓝[<] z.1) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Continuous fun r : ℝ => z.1 + -r := by fun_prop
          exact (by simpa using this.tendsto 0 : Tendsto _ _ (𝓝 z.1)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          have : 0 < r := hr
          simpa using this
      have fin : least f X ≠ ⊥ := fun e => by
        have := h.le_least; rw [e] at this; simp at this
      have fin' : least f X ≠ ⊤ := fun e => by
        have := h.1.least_le hf.integrable hX; rw [e] at this; simp at this
      have up {a b : ℝ} (hab : a < b) : least f X + (a : EReal) < least f X + (b : EReal) :=
        by
          lift least f X to ℝ using ⟨fin', fin⟩ with m
          exact_mod_cast (by linarith : m + a < m + b)
      filter_upwards [lim1.eventually e1, lim2.eventually e2,
        (least_move hf hX h hi).filter_mono nhdsWithin_le_nhds,
        tendsto_neg_right.eventually (least_move hf hX h' hi)] with r a b c d
      refine ⟨c.trans_lt (up ?_), d.trans_lt (up ?_)⟩
      · simp only [add_sub_cancel_left, sub_self, mul_zero, sub_zero] at a; linarith
      · simp only [add_sub_cancel_left, sub_self, mul_zero, sub_zero] at b; linarith
    · push Not at hi
      rw [force_zero hf hn h hcz hi, force_zero hf hn h' hcz hi] at hl
      exact lt_irrefl _ hl
  intro u p z q v u' p' q' v' h h'
  exact le_antisymm (not_lt.1 (key _ _ _ _ _ _ _ _ _ h' h)) (not_lt.1 (key _ _ _ _ _ _ _ _ _ h h'))

/-- **Equal edges.** Almost surely: at a common inner knot of two best histograms, the values of
`edge` on the left are the same, and so are the values on the right. -/
theorem equal_edge (hf : IsDensity f) (hc : ContinuousOn f (Icc 0 1)) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, ∀ u p z q v u' p' q' v', IsOptimal f X (u ++ p :: z :: q :: v) →
      IsOptimal f X (u' ++ p' :: z :: q' :: v') →
        edge f n p z z.1 = edge f n p' z z.1 ∧ edge f n z q z.1 = edge f n z q' z.1 := by
  filter_upwards [equal_force hf hc n] with X hX u p z q v u' p' q' v' h h'
  have h3 : IsOptimal f X (u ++ p :: z :: q' :: v') := by
    have := swap (u := u ++ [p]) (v := q :: v) (u' := u' ++ [p']) (v' := q' :: v')
      (by simpa using h) (by simpa using h')
    simpa using this
  have a := hX _ _ _ _ _ _ _ _ _ h h3
  have b := hX _ _ _ _ _ _ _ _ _ h3 h'
  unfold force at a b
  constructor <;> linarith

end LinearZero
