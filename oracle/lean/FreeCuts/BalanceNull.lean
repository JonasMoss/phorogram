module

public import FreeCuts.Basic

/-!
# Balance: the least loss, and a null set

`least f X` is the least loss over partitions with rational knots. It is a measurable function of
the sample, and for a sample without ties it is at most the loss of any partition. A measurable set
of samples is null if every small shift of one coordinate leads out of it.
-/

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {p q z : Knot} {s u v : List Knot}

/-- The law of the sample has a density. -/
theorem sampleLaw_ac (f : ℝ → ℝ) (n : ℕ) : sampleLaw f n ≪ volume := by
  rw [volume_pi, sampleLaw]
  induction n with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ K ih =>
    have h1 := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (K+1) => volume.withDensity fun x => ENNReal.ofReal (f x)) 0).symm
    have h2 := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (K+1) => (volume : Measure ℝ)) 0).symm
    rw [← h1.map_eq, ← h2.map_eq]
    exact ((withDensity_absolutelyContinuous _ _).prod ih).map h1.measurable

/-- A set is null if small shifts of one coordinate lead out of it. -/
theorem null_of_shift {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) (i : Fin n) (σ : ℝ) (K : ℕ)
    (h : ∀ x ∈ E, ∀ t : ℚ, 0 < t → t < 1 / (K + 1) → x + Pi.single i (σ * t) ∉ E) :
    volume E = 0 := by
  let r (m : ℕ) : ℚ := 1 / (K + 1) * (1 / (m + 2))
  have r0 (m : ℕ) : 0 < r m := by positivity
  have r1 (m : ℕ) : r m < 1 / (K + 1) := by
    have a : (0 : ℚ) < 1 / (K + 1) := by positivity
    have b : (1 : ℚ) / (m + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [m.cast_nonneg (α := ℚ)]
    calc r m < 1 / (K + 1) * 1 := mul_lt_mul_of_pos_left b a
      _ = _ := mul_one _
  have rinj {m k : ℕ} (e : r m = r k) : m = k := by
    have a : (1 : ℚ) / (K + 1) ≠ 0 := by positivity
    have := mul_left_cancel₀ a e
    rw [one_div, one_div, inv_inj] at this
    exact_mod_cast add_right_cancel this
  refine Measure.addHaar_eq_zero_of_disjoint_translates volume
    (fun m => (Pi.single i (σ * (r m : ℝ)) : Fin n → ℝ)) ?_ ?_ hE
  · refine (isBounded_iff_forall_norm_le).2 ⟨|σ|, ?_⟩
    rintro _ ⟨m, rfl⟩
    have a : (r m : ℝ) ≤ 1 := by
      have : r m ≤ 1 := (r1 m).le.trans (by
        rw [div_le_one (by positivity)]; linarith [K.cast_nonneg (α := ℚ)])
      exact_mod_cast this
    have b : (0 : ℝ) < r m := by exact_mod_cast r0 m
    rw [Pi.norm_single, Real.norm_eq_abs, abs_mul, abs_of_pos b]
    exact mul_le_of_le_one_right (abs_nonneg _) a
  · have key {m k : ℕ} (hmk : r m < r k) {x y : Fin n → ℝ} (hx : x ∈ E) (hy : y ∈ E)
        (e : Pi.single i (σ * (r m : ℝ)) + x = Pi.single i (σ * (r k : ℝ)) + y) : False := by
      refine h y hy (r k - r m) (sub_pos.2 hmk) ((sub_lt_self _ (r0 m)).trans (r1 k)) ?_
      convert hx using 1
      have : Pi.single i (σ * ((r k - r m : ℚ) : ℝ)) =
          (Pi.single i (σ * (r k : ℝ)) - Pi.single i (σ * (r m : ℝ)) : Fin n → ℝ) := by
        rw [← Pi.single_sub]; push_cast; ring_nf
      rw [this, eq_sub_of_add_eq' e]; abel
    intro m k hmk
    rw [Function.onFun, Set.disjoint_left]
    intro w hw hw'
    simp only [singleton_add, mem_image] at hw hw'
    obtain ⟨x, hx, rfl⟩ := hw
    obtain ⟨y, hy, e⟩ := hw'
    rcases lt_trichotomy (r m) (r k) with l | l | l
    · exact key l hx hy e.symm
    · exact hmk (rinj l)
    · exact key l hy hx e

/-- Almost surely there are no ties. -/
theorem ae_injective (f : ℝ → ℝ) (n : ℕ) : ∀ᵐ X ∂sampleLaw f n, Function.Injective X := by
  refine (sampleLaw_ac f n).ae_le ?_
  suffices h : ∀ i j : Fin n, i ≠ j → ∀ᵐ X : Fin n → ℝ, X i ≠ X j by
    have : ∀ᵐ X : Fin n → ℝ, ∀ i j, i ≠ j → X i ≠ X j :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
        by_cases hij : i = j
        · simp [hij]
        · filter_upwards [h i j hij] with X hX _ using hX
    filter_upwards [this] with X hX i j e
    by_contra hij
    exact hX i j hij e
  intro i j hij
  rw [ae_iff]
  simp only [ne_eq, not_not]
  refine null_of_shift (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j))
    i 1 0 ?_
  intro x hx t ht _ hx'
  simp only [mem_ofPred_eq, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne' hij] at hx hx'
  have : (0 : ℝ) < t := by exact_mod_cast ht
  linarith

/-! ## Partitions with rational knots -/

/-- A knot at a rational place. -/
def ratKnot (a : ℚ × ℕ) : Knot := (a.1, a.2)

/-- The least loss of a partition with rational knots. -/
def least (f : ℝ → ℝ) (X : Fin n → ℝ) : EReal :=
  ⨅ s : List (ℚ × ℕ),
    if IsPartition X (s.map ratKnot) then (loss f n (s.map ratKnot) : EReal) else ⊤

theorem measurable_below (t : ℝ) : Measurable fun X : Fin n → ℝ => below X t := by
  simp only [below, Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun i _ => Measurable.ite
    (measurableSet_lt (measurable_pi_apply i) measurable_const) measurable_const measurable_const

theorem measurable_upto (t : ℝ) : Measurable fun X : Fin n → ℝ => upto X t := by
  simp only [upto, Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun i _ => Measurable.ite
    (measurableSet_le (measurable_pi_apply i) measurable_const) measurable_const measurable_const

theorem measurableSet_isPartition (s : List Knot) :
    MeasurableSet {X : Fin n → ℝ | IsPartition X s} := by
  have e : {X : Fin n → ℝ | IsPartition X s} =
      {_X | (s.IsChain fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) ∧ s.head? = some (0, 0) ∧
        s.getLast? = some (1, n)} ∩
      ⋂ p ∈ {p | p ∈ s}, {X | below X p.1 ≤ p.2 ∧ p.2 ≤ upto X p.1} := by
    ext X
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨⟨h.chain, h.first, h.last⟩, h.count⟩, fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩⟩
  rw [e]
  refine (MeasurableSet.const _).inter (.biInter (List.finite_toSet s).countable fun p _ => ?_)
  exact (measurableSet_le (measurable_below _) measurable_const).inter
    (measurableSet_le measurable_const (measurable_upto _))

theorem measurable_least (f : ℝ → ℝ) : Measurable fun X : Fin n → ℝ => least f X :=
  .iInf fun _ => .ite (measurableSet_isPartition _) measurable_const measurable_const

/-- An optimal partition costs no more than `least`. -/
theorem IsOptimal.le_least (h : IsOptimal f X s) : (loss f n s : EReal) ≤ least f X :=
  le_iInf fun t => by
    split_ifs with ht
    · exact_mod_cast h.2 _ ht
    · exact le_top

theorem below_left (X : Fin n → ℝ) (t : ℝ) :
    ∀ᶠ r in 𝓝[<] t, below X t ≤ below X r ∧ upto X r ≤ below X t := by
  have h : ∀ᶠ r in 𝓝[<] t, ∀ i, X i < t → X i < r := eventually_all.2 fun i => by
    by_cases hi : X i < t
    · filter_upwards [Ioo_mem_nhdsLT hi] with r hr _ using hr.1
    · exact .of_forall fun _ h => (hi h).elim
  filter_upwards [h, self_mem_nhdsWithin] with r hr hrt
  exact ⟨Finset.card_le_card fun i => by simpa using hr i, upto_le_below X hrt⟩

theorem upto_right (X : Fin n → ℝ) (t : ℝ) :
    ∀ᶠ r in 𝓝[>] t, upto X t ≤ below X r ∧ upto X r ≤ upto X t := by
  have h : ∀ᶠ r in 𝓝[>] t, ∀ i, t < X i → r < X i := eventually_all.2 fun i => by
    by_cases hi : t < X i
    · filter_upwards [Ioo_mem_nhdsGT hi] with r hr _ using hr.2
    · exact .of_forall fun _ h => (hi h).elim
  filter_upwards [h, self_mem_nhdsWithin] with r hr hrt
  exact ⟨upto_le_below X hrt, Finset.card_le_card fun i => by
    simpa using fun hi => not_lt.1 fun h' => (hr i h').not_ge hi⟩

/-- Without ties at most one observation lies at a given place. -/
theorem upto_le_succ (hX : Function.Injective X) (t : ℝ) : upto X t ≤ below X t + 1 := by
  have h : (Finset.univ.filter fun i => X i ≤ t) ⊆
      (Finset.univ.filter fun i => X i < t) ∪ Finset.univ.filter fun i => X i = t := by
    intro i; simpa using fun h => h.lt_or_eq
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans ?_)
  have : (Finset.univ.filter fun i => X i = t).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj =>
    hX (by simp at hi hj; rw [hi, hj])
  unfold below; omega

/-- The two bins beside a knot change their loss continuously when the knot moves. -/
theorem tendsto_binLoss (hf : Integrable f) (h1 : p.1 < z.1) (h2 : z.1 < q.1) :
    Tendsto (fun t => binLoss f n p (t, z.2) + binLoss f n (t, z.2) q) (𝓝 z.1)
      (𝓝 (binLoss f n p z + binLoss f n z q)) := by
  have c1 : Continuous fun t => ∫ x in p.1..t, f x :=
    intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) _
  have c2 : Continuous fun t => ∫ x in t..q.1, f x := by
    simp only [intervalIntegral.integral_symm q.1]
    exact (intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) _).neg
  have key : ContinuousAt
      (fun t => binLoss f n p (t, z.2) + binLoss f n (t, z.2) q) z.1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [binLoss, height, continuousAt_const]
    have a : (n : ℝ) * (z.1 - p.1) ≠ 0 := mul_ne_zero (by positivity) (sub_pos.2 h1).ne'
    have b : (n : ℝ) * (q.1 - z.1) ≠ 0 := mul_ne_zero (by positivity) (sub_pos.2 h2).ne'
    unfold binLoss height
    dsimp only
    have c3 := c1.continuousAt (x := z.1)
    have c4 := c2.continuousAt (x := z.1)
    fun_prop (disch := assumption)
  exact key.tendsto

/-- Without ties every partition can be replaced by one with rational knots, at no real cost. -/
theorem exists_rat (hf : Integrable f) (hX : Function.Injective X) (v : List Knot) :
    ∀ (u : List (ℚ × ℕ)) (ε : ℝ), 0 < ε → IsPartition X (u.map ratKnot ++ v) →
      ∃ s : List (ℚ × ℕ), IsPartition X (s.map ratKnot) ∧
        loss f n (s.map ratKnot) ≤ loss f n (u.map ratKnot ++ v) + ε := by
  induction hv : v.length generalizing v with
  | zero =>
    intro u ε hε h
    obtain rfl := List.length_eq_zero_iff.1 hv
    exact ⟨u, by simpa using h, by simpa using hε.le⟩
  | succ k ih =>
    intro u ε hε h
    obtain ⟨z, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hv
    have next (z' : ℚ × ℕ) (δ : ℝ) (hδ : 0 < δ)
        (h' : IsPartition X (u.map ratKnot ++ ratKnot z' :: v)) :
        ∃ s : List (ℚ × ℕ), IsPartition X (s.map ratKnot) ∧
          loss f n (s.map ratKnot) ≤ loss f n (u.map ratKnot ++ ratKnot z' :: v) + δ := by
      have := ih v (by simpa using hv) (u ++ [z']) δ hδ (by simpa using h')
      simpa using this
    rcases List.eq_nil_or_concat u with rfl | ⟨u, a, rfl⟩
    · have : z = ratKnot (0, 0) := by simpa [ratKnot] using h.first
      subst this
      exact next _ ε hε h
    cases v with
    | nil =>
      have : z = ratKnot (1, n) := by simpa [ratKnot] using h.last
      subst this
      exact next _ ε hε h
    | cons q v =>
      simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append] at h next ⊢
      have hc := h.chain
      rw [List.isChain_append] at hc
      simp only [List.isChain_cons_cons] at hc
      have h1 := hc.2.1.1.1
      have h2 := hc.2.1.2.1.1
      have hz := h.count z (by simp)
      have hu := upto_le_succ hX z.1
      have hl : ∀ᶠ t in 𝓝 z.1, (ratKnot a).1 < t ∧ t < q.1 ∧
          binLoss f n (ratKnot a) (t, z.2) + binLoss f n (t, z.2) q <
            binLoss f n (ratKnot a) z + binLoss f n z q + ε / 2 :=
        (lt_mem_nhds h1).and ((gt_mem_nhds h2).and
          ((tendsto_binLoss hf h1 h2).eventually_lt_const (by linarith)))
      obtain ⟨t, ⟨t1, t2, t3⟩, t4⟩ : ∃ t : ℚ, ((ratKnot a).1 < t ∧ t < q.1 ∧
          binLoss f n (ratKnot a) (t, z.2) + binLoss f n (t, z.2) q <
            binLoss f n (ratKnot a) z + binLoss f n z q + ε / 2) ∧
          below X t ≤ z.2 ∧ z.2 ≤ upto X t := by
        rcases (show z.2 = below X z.1 ∨ z.2 = upto X z.1 by omega) with e | e
        · obtain ⟨l, hl1, hl2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
            ((hl.filter_mono nhdsWithin_le_nhds).and (below_left X z.1))
          obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hl1
          have := hl2 ⟨ht1, ht2⟩
          have := below_le_upto X t
          exact ⟨t, (hl2 ⟨ht1, ht2⟩).1, by have := (hl2 ⟨ht1, ht2⟩).2; omega⟩
        · obtain ⟨l, hl1, hl2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
            ((hl.filter_mono nhdsWithin_le_nhds).and (upto_right X z.1))
          obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hl1
          have := below_le_upto X t
          exact ⟨t, (hl2 ⟨ht1, ht2⟩).1, by have := (hl2 ⟨ht1, ht2⟩).2; omega⟩
      have h' := h.remove.insert (z := (t, z.2)) t1 t2 t4
      obtain ⟨s, hs, hsl⟩ := next (t, z.2) (ε / 2) (by linarith) h'
      refine ⟨s, hs, hsl.trans ?_⟩
      have e1 := loss_insert (f := f) (n := n) (u.map ratKnot) v (ratKnot a) z q
      have e2 := loss_insert (f := f) (n := n) (u.map ratKnot) v (ratKnot a) (ratKnot (t, z.2)) q
      rw [e1, e2]
      have : ratKnot (t, z.2) = ((t : ℝ), z.2) := rfl
      rw [this]; linarith

/-- Without ties `least` is at most the loss of any partition. -/
theorem IsPartition.least_le (hf : Integrable f) (hX : Function.Injective X)
    (h : IsPartition X s) : least f X ≤ loss f n s := by
  refine EReal.le_of_forall_lt_iff_le.1 fun y hy => ?_
  have hy : loss f n s < y := by exact_mod_cast hy
  obtain ⟨t, ht, hl⟩ := exists_rat hf hX s [] (y - loss f n s) (sub_pos.2 hy) (by simpa using h)
  refine (iInf_le _ t).trans ?_
  rw [ite_eq_left ht]
  simp only [List.map_nil, List.nil_append] at hl
  exact_mod_cast hl.trans (by linarith)

end FreeCuts
