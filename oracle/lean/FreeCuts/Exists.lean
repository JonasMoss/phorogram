module

public import FreeCuts.Basic

/-!
# Optimal histograms exist

For every density on [0,1] and every sample some partition has the least loss. Observations at a
knot may be counted on either side, and this makes the set of partitions closed. A bin with an
observation cannot be very short, since its loss tends to infinity.
-/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ}

theorem binLoss_empty {p q : Knot} (h : p.2 = q.2) : binLoss f n p q = 0 := by
  simp [binLoss, height, h]

theorem closed_below (X : Fin n → ℝ) (i : ℕ) : IsClosed {t : ℝ | below X t ≤ i} := by
  classical
  have : {t : ℝ | below X t ≤ i} =
      ⋂ S : {S : Finset (Fin n) // i < S.card}, ⋃ j ∈ S.1, {t : ℝ | t ≤ X j} := by
    ext t
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, Subtype.forall, exists_prop]
    refine ⟨fun h S hS => ?_, fun h => ?_⟩
    · by_contra hc
      push Not at hc
      refine absurd (h.trans_lt hS) (not_lt.2 (Finset.card_le_card fun j hj => ?_))
      simpa using hc j hj
    · by_contra hc
      obtain ⟨j, hj, hjt⟩ := h _ (not_le.1 hc)
      simp at hj; linarith
  rw [this]
  exact isClosed_iInter fun S => S.1.finite_toSet.isClosed_biUnion fun j _ => isClosed_Iic

theorem closed_upto (X : Fin n → ℝ) (i : ℕ) : IsClosed {t : ℝ | i ≤ upto X t} := by
  classical
  have : {t : ℝ | i ≤ upto X t} =
      ⋃ S : {S : Finset (Fin n) // i ≤ S.card}, ⋂ j ∈ S.1, {t : ℝ | X j ≤ t} := by
    ext t
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, Subtype.exists, exists_prop]
    refine ⟨fun h => ⟨_, h, fun j hj => by simpa using hj⟩, fun ⟨S, hS, h⟩ => ?_⟩
    exact hS.trans (Finset.card_le_card fun j hj => by simpa using h j hj)
  rw [this]
  exact isClosed_iUnion_of_finite fun S => isClosed_biInter fun j _ => isClosed_Ici

/-- The primitive of a density is continuous. -/
theorem continuous_cdf (hf : IsDensity f) : Continuous fun t => ∫ x in (0 : ℝ)..t, f x :=
  intervalIntegral.continuous_primitive (fun _ _ => hf.integrable.intervalIntegrable) 0

theorem integral_eq_cdf (hf : IsDensity f) (a b : ℝ) :
    ∫ x in a..b, f x = (∫ x in (0 : ℝ)..b, f x) - ∫ x in (0 : ℝ)..a, f x :=
  (intervalIntegral.integral_interval_sub_left hf.integrable.intervalIntegrable
    hf.integrable.intervalIntegrable).symm

theorem mass_le_one (hf : IsDensity f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in a..b, f x ≤ 1 := by
  rw [← hf.total]
  exact intervalIntegral.integral_mono_interval ha hab hb
    (Eventually.of_forall hf.nonneg) hf.integrable.intervalIntegrable

/-- The loss of one bin is bounded below, and is large if the bin is occupied and short. -/
theorem binLoss_lower (hf : IsDensity f) (hn : 0 < n) : ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ p q : Knot, 0 ≤ p.1 → p.1 < q.1 → q.1 ≤ 1 → p.2 < q.2 → q.2 ≤ n →
      -C ≤ binLoss f n p q ∧
        (q.1 - p.1 < δ → 1 / (2 * (n : ℝ) ^ 2 * (q.1 - p.1)) ≤ binLoss f n p q) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.uniformContinuousOn_of_continuous
    (continuous_cdf hf).continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 hu (1 / (4 * n)) (by positivity)
  refine ⟨δ, 2 / δ, hδ, by positivity, fun p q hp hpq hq hc hcn => ?_⟩
  have h : 0 < q.1 - p.1 := sub_pos.2 hpq
  have hP0 : 0 ≤ ∫ x in p.1..q.1, f x :=
    intervalIntegral.integral_nonneg hpq.le fun x _ => hf.nonneg x
  have hP1 := mass_le_one hf hp hpq.le hq
  have hd1 : (1 : ℝ) ≤ (q.2 : ℝ) - p.2 := by
    have : (p.2 : ℝ) + 1 ≤ q.2 := by exact_mod_cast hc
    linarith
  have hd2 : (q.2 : ℝ) - p.2 ≤ n := by
    have : (q.2 : ℝ) ≤ n := by exact_mod_cast hcn
    have := Nat.cast_nonneg (α := ℝ) p.2
    linarith
  have key : binLoss f n p q =
      ((q.2 : ℝ) - p.2) * (((q.2 : ℝ) - p.2) / n - 2 * ∫ x in p.1..q.1, f x) /
        (n * (q.1 - p.1)) := by
    unfold binLoss height; field_simp
  have short : q.1 - p.1 < δ → 1 / (2 * (n : ℝ) ^ 2 * (q.1 - p.1)) ≤ binLoss f n p q := by
    intro hs
    have h1 := hu q.1 ⟨hp.trans hpq.le, hq⟩ p.1 ⟨hp, hpq.le.trans hq⟩
      (by rw [Real.dist_eq, abs_of_pos h]; exact hs)
    rw [Real.dist_eq, ← integral_eq_cdf hf, abs_of_nonneg hP0] at h1
    rw [key]
    generalize (∫ x in p.1..q.1, f x) = P at *
    generalize (q.2 : ℝ) - p.2 = d at *
    generalize q.1 - p.1 = h' at *
    rw [show 1 / (2 * (n : ℝ) ^ 2 * h') = (1 / (2 * n)) / (n * h') by field_simp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h2 : 1 / (2 * (n : ℝ)) ≤ d / n - 2 * P := by
      have e : d / n - 1 / (2 * n) = (2 * d - 1) / (2 * n) := by field_simp
      have e2 : 1 / (2 * (n : ℝ)) ≤ (2 * d - 1) / (2 * n) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have e3 : 2 * (1 / (4 * (n : ℝ))) = 1 / (2 * n) := by field_simp; norm_num
      linarith
    have h3 : 0 < 1 / (2 * (n : ℝ)) := by positivity
    nlinarith
  refine ⟨?_, short⟩
  by_cases hs : q.1 - p.1 < δ
  · refine le_trans ?_ (short hs)
    have : 0 < 2 / δ := by positivity
    have : 0 < 1 / (2 * (n : ℝ) ^ 2 * (q.1 - p.1)) := by positivity
    linarith
  · push Not at hs
    unfold binLoss
    have hH : 0 ≤ height n p q := by unfold height; positivity
    have hH2 : height n p q ≤ 1 / δ := by
      unfold height
      rw [div_le_div_iff₀ (by positivity) hδ]
      nlinarith
    have : 0 ≤ height n p q ^ 2 * (q.1 - p.1) := by positivity
    have h5 : height n p q * (∫ x in p.1..q.1, f x) ≤ 1 / δ := by
      calc _ ≤ height n p q * 1 := by gcongr
        _ ≤ _ := by simpa using hH2
    have : 2 / δ = 2 * (1 / δ) := by ring
    linarith

/-- `s` continues the knot `p` to the end `(1, n)`. -/
structure IsTail (X : Fin n → ℝ) (p : Knot) (s : List Knot) : Prop where
  chain : (p :: s).IsChain fun p q => p.1 < q.1 ∧ p.2 ≤ q.2
  last : (p :: s).getLast? = some (1, n)
  count : ∀ a ∈ p :: s, below X a.1 ≤ a.2 ∧ a.2 ≤ upto X a.1

theorem IsTail.le {p : Knot} {s : List Knot} (h : IsTail X p s) : p.1 ≤ 1 ∧ p.2 ≤ n := by
  induction s generalizing p with
  | nil => have := h.last; simp at this; simp [this]
  | cons q s ih =>
    have hc := List.isChain_cons_cons.1 h.chain
    have := ih (p := q) ⟨hc.2, by simpa using h.last, fun a ha => h.count a (by simp_all)⟩
    exact ⟨hc.1.1.le.trans this.1, hc.1.2.trans this.2⟩

theorem IsTail.tail {p q : Knot} {s : List Knot} (h : IsTail X p (q :: s)) : IsTail X q s :=
  ⟨(List.isChain_cons_cons.1 h.chain).2, by simpa using h.last, fun a ha => h.count a (by simp_all)⟩

theorem IsTail.cons {p q : Knot} {s : List Knot} (h : IsTail X q s) (h1 : p.1 < q.1)
    (h2 : p.2 ≤ q.2)
    (h3 : below X p.1 ≤ p.2 ∧ p.2 ≤ upto X p.1) : IsTail X p (q :: s) :=
  ⟨List.isChain_cons_cons.2 ⟨⟨h1, h2⟩, h.chain⟩, by simpa using h.last, fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h3
    · exact h.count a ha⟩

/-- Pairs `(t, v)` such that the rest of the unit interval, from the knot `(t, i)` on, can be
divided with a loss of at most `v`. -/
def reach (f : ℝ → ℝ) (X : Fin n → ℝ) (i : ℕ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ ∃ s, IsTail X (x.1, i) s ∧ loss f n ((x.1, i) :: s) ≤ x.2}

/-- Reachability restricted by a predicate on the number of occupied bins.
After removing one occupied bin, shift the predicate by one. -/
def reachWith (f : ℝ → ℝ) (X : Fin n → ℝ) (i : ℕ) (P : ℕ → Prop) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ ∃ s, IsTail X (x.1, i) s ∧ loss f n ((x.1, i) :: s) ≤ x.2 ∧
    P (bins ((x.1, i) :: s))}

/-- Split off the first occupied bin. -/
theorem mem_reachWith (P : ℕ → Prop) {i : ℕ} (hi : i < n) {t v : ℝ} : (t, v) ∈ reachWith f X i P ↔
    0 ≤ t ∧ (below X t ≤ i ∧ i ≤ upto X t) ∧ ∃ j ∈ Finset.Ioc i n, ∃ a b : ℝ, t ≤ a ∧ a < b ∧
      b ≤ 1 ∧ (below X a ≤ i ∧ i ≤ upto X a) ∧
      (b, v - binLoss f n (a, i) (b, j)) ∈ reachWith f X j (fun k => P (1 + k)) := by
  constructor
  · rintro ⟨h0, s, hs, hl, hp⟩
    simp only at h0 hs hl
    refine ⟨h0, hs.count (t, i) (by simp), ?_⟩
    induction s generalizing t with
    | nil => have := hs.last; simp at this; omega
    | cons q s ih =>
      obtain ⟨b, j⟩ := q
      have hc := (List.isChain_cons_cons.1 hs.chain).1
      simp only at hc
      have hq := hs.tail.le
      simp only at hq
      rcases hc.2.eq_or_lt with rfl | hlt
      · obtain ⟨j, hj, a, b', h1, h2⟩ := ih (h0.trans hc.1.le) hs.tail (by
          rw [loss, binLoss_empty (by rfl)] at hl; simpa using hl) (by simpa [bins] using hp)
        exact ⟨j, hj, a, b', hc.1.le.trans h1, h2⟩
      · refine ⟨j, by simp [hlt, hq.2], t, b, le_rfl, hc.1, hq.1, hs.count (t, i) (by simp),
          h0.trans hc.1.le, s, hs.tail, ?_, by simpa [bins, hlt] using hp⟩
        rw [loss] at hl; simp only; linarith
  · rintro ⟨h0, h1, j, hj, a, b, h2, h3, h4, h5, h6, s, hs, hl, hp⟩
    simp only at hs hl
    have hj' := Finset.mem_Ioc.1 hj
    have ha : IsTail X (a, i) ((b, j) :: s) := hs.cons h3 hj'.1.le h5
    have hl' : loss f n ((a, i) :: (b, j) :: s) ≤ v := by rw [loss]; linarith
    have hp' : P (bins ((a, i) :: (b, j) :: s)) := by simpa [bins, hj'.1] using hp
    refine ⟨h0, ?_⟩
    rcases h2.eq_or_lt with rfl | hlt
    · exact ⟨_, ha, hl', hp'⟩
    · refine ⟨_, ha.cons hlt le_rfl h1, ?_, ?_⟩
      rw [loss, binLoss_empty (by rfl)]; simpa using hl'
      simpa only [bins, lt_self_iff_false, ite_false, zero_add] using hp'

/-- Split off the first occupied bin. -/
theorem mem_reach {i : ℕ} (hi : i < n) {t v : ℝ} : (t, v) ∈ reach f X i ↔
    0 ≤ t ∧ (below X t ≤ i ∧ i ≤ upto X t) ∧ ∃ j ∈ Finset.Ioc i n, ∃ a b : ℝ, t ≤ a ∧ a < b ∧
      b ≤ 1 ∧ (below X a ≤ i ∧ i ≤ upto X a) ∧
      (b, v - binLoss f n (a, i) (b, j)) ∈ reach f X j := by
  simpa only [reachWith, reach, Set.mem_ofPred_eq, and_true] using
    (mem_reachWith (f := f) (X := X) (t := t) (v := v) (fun _ => True) hi)

theorem loss_lower (hf : IsDensity f) (hn : 0 < n) : ∃ C : ℝ, ∀ (s : List Knot) (p : Knot),
    0 ≤ p.1 → IsTail X p s → -C ≤ loss f n (p :: s) := by
  obtain ⟨δ, C, _, hC, h⟩ := binLoss_lower hf hn
  have key : ∀ (s : List Knot) (p : Knot), 0 ≤ p.1 → IsTail X p s →
      -(C * ((n : ℝ) - p.2)) ≤ loss f n (p :: s) := by
    intro s
    induction s with
    | nil =>
      intro p _ hs
      have := hs.last; simp at this; simp [this, loss]
    | cons q s ih =>
      intro p hp hs
      have hc := (List.isChain_cons_cons.1 hs.chain).1
      have h1 := ih q (hp.trans hc.1.le) hs.tail
      rw [loss]
      rcases hc.2.eq_or_lt with he | hlt
      · rw [binLoss_empty he, he]; simpa using h1
      · have h2 := (h p q hp hc.1 hs.tail.le.1 hlt hs.tail.le.2).1
        have h3 : (p.2 : ℝ) + 1 ≤ q.2 := by exact_mod_cast hlt
        nlinarith
  refine ⟨C * n, fun s p hp hs => le_trans ?_ (key s p hp hs)⟩
  have : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
  nlinarith

theorem loss_done : ∀ (s : List Knot) (p : Knot), IsTail X p s → p.2 = n →
    loss f n (p :: s) = 0 := by
  intro s
  induction s with
  | nil => intro p _ _; rfl
  | cons q s ih =>
    intro p hs hp
    have hc := (List.isChain_cons_cons.1 hs.chain).1
    have hq : q.2 = n := le_antisymm hs.tail.le.2 (hp ▸ hc.2)
    rw [loss, binLoss_empty (hp.trans hq.symm), ih q hs.tail hq, add_zero]

theorem reach_done (h1 : below X 1 ≤ n ∧ n ≤ upto X 1) : reach f X n =
    {x | 0 ≤ x.1} ∩ {x | x.1 ≤ 1} ∩ {x | x.1 ∈ {t | n ≤ upto X t}} ∩ {x | 0 ≤ x.2} := by
  ext ⟨t, v⟩
  constructor
  · rintro ⟨h0, s, hs, hl⟩
    rw [loss_done s _ hs rfl] at hl
    exact ⟨⟨⟨h0, hs.le.1⟩, (hs.count (t, n) (by simp)).2⟩, hl⟩
  · rintro ⟨⟨⟨h0, ht⟩, hc⟩, hv⟩
    have h2 : below X t ≤ n ∧ n ≤ upto X t := ⟨(below_le_upto X t).trans (upto_le X t), hc⟩
    have he : IsTail X (1, n) [] := ⟨by simp, by simp, by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rw [ha]; exact h1⟩
    refine ⟨h0, ?_⟩
    rcases (show t ≤ 1 from ht).eq_or_lt with rfl | hlt
    · exact ⟨[], he, hv⟩
    · have h3 : IsTail X (t, n) [(1, n)] := he.cons hlt le_rfl h2
      exact ⟨_, h3, (loss_done _ _ h3 rfl).trans_le hv⟩

theorem closed_reachWith (hf : IsDensity f) (hn : 0 < n) (hX : below X 1 ≤ n ∧ n ≤ upto X 1)
    (i : ℕ) (hi : i ≤ n) (P : ℕ → Prop) : IsClosed (reachWith f X i P) := by
  obtain ⟨C, hC⟩ := loss_lower (X := X) hf hn
  obtain ⟨δ, _, hδ, _, hb⟩ := binLoss_lower hf hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction hk : n - i using Nat.strong_induction_on generalizing i P with
  | _ k ih =>
  rcases hi.eq_or_lt with rfl | hlt
  · have done : ∀ t s, IsTail X (t, i) s → bins ((t, i) :: s) = 0 := by
      intro t s hs
      have hl := bins_add_le s (t, i) hs.chain
      have he := hs.last
      rw [List.getLast?_eq_some_getLast (by simp), Option.some.injEq] at he
      rw [he] at hl
      simp at hl
      exact hl
    by_cases hp : P 0
    · have eq : reachWith f X i P = reach f X i := by
        ext x
        exact ⟨fun ⟨h,s,hs,hl,_⟩ => ⟨h,s,hs,hl⟩,
          fun ⟨h,s,hs,hl⟩ => ⟨h,s,hs,hl,by rw [done _ _ hs]; exact hp⟩⟩
      rw [eq, reach_done hX]
      exact (((isClosed_Ici.preimage continuous_fst).inter
      (isClosed_Iic.preimage continuous_fst)).inter
      ((closed_upto X i).preimage continuous_fst)).inter (isClosed_Ici.preimage continuous_snd)
    · have eq : reachWith f X i P = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨_,s,hs,_,hc⟩
        rw [done _ _ hs] at hc
        exact hp hc
      rw [eq]
      exact isClosed_empty
  refine IsSeqClosed.isClosed fun x y hx hy => ?_
  have hx' := fun k => (mem_reachWith P (f := f) (X := X) hlt (t := (x k).1) (v := (x k).2)).1 (hx k)
  choose h0 hcount j hj a b hta hab hb1 hac hr using hx'
  let K : Set ((ℝ × ℝ) × ℕ) := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ (Finset.Ioc i n : Set ℕ)
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).prod (Finset.finite_toSet _).isCompact
  have ha0 : ∀ k, 0 ≤ a k := fun k => (h0 k).trans (hta k)
  obtain ⟨⟨⟨a₀, b₀⟩, j₀⟩, hz, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun k => ((a k, b k), j k))
    fun k => ⟨⟨⟨ha0 k, (hab k).le.trans (hb1 k)⟩, ⟨(ha0 k).trans (hab k).le, hb1 k⟩⟩, hj k⟩
  have hj₀ : j₀ ∈ Finset.Ioc i n := hz.2
  have hj' := Finset.mem_Ioc.1 hj₀
  have la : Tendsto (fun k => a (φ k)) atTop (𝓝 a₀) :=
    ((continuous_fst.comp continuous_fst).tendsto _).comp hlim
  have lb : Tendsto (fun k => b (φ k)) atTop (𝓝 b₀) :=
    ((continuous_snd.comp continuous_fst).tendsto _).comp hlim
  have lj : ∀ᶠ k in atTop, j (φ k) = j₀ := by
    have : Tendsto (fun k => j (φ k)) atTop (𝓝 j₀) := (continuous_snd.tendsto _).comp hlim
    simpa using this
  have hyφ := hy.comp hφ.tendsto_atTop
  have lt : Tendsto (fun k => (x (φ k)).1) atTop (𝓝 y.1) := (continuous_fst.tendsto y).comp hyφ
  have lv : Tendsto (fun k => (x (φ k)).2) atTop (𝓝 y.2) := (continuous_snd.tendsto y).comp hyφ
  -- the first occupied bin does not shrink
  let W := max 1 (y.2 + 1 + C)
  have hW : 0 < W := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hgap : ∀ᶠ k in atTop, min δ (1 / (2 * (n : ℝ) ^ 2 * W)) ≤ b (φ k) - a (φ k) := by
    filter_upwards [lv.eventually (gt_mem_nhds (lt_add_one y.2))] with k hv
    by_contra hc
    rw [not_le, lt_min_iff] at hc
    have hjk := Finset.mem_Ioc.1 (hj (φ k))
    have h1 := (hb (a (φ k), i) (b (φ k), j (φ k)) (ha0 _) (hab _) (hb1 _) hjk.1 hjk.2).2 hc.1
    obtain ⟨hb0, s, hs, hl, _⟩ := hr (φ k)
    have h2 := (hC s _ hb0 hs).trans hl
    simp only at h1 h2
    have hp : 0 < b (φ k) - a (φ k) := sub_pos.2 (hab _)
    have h3 : 1 / (2 * (n : ℝ) ^ 2 * (b (φ k) - a (φ k))) ≤ W :=
      h1.trans ((by linarith : _ ≤ y.2 + 1 + C).trans (le_max_right _ _))
    have h4 := hc.2
    rw [div_le_iff₀ (by positivity)] at h3
    rw [lt_div_iff₀ (by positivity)] at h4
    nlinarith
  have hgap₀ : a₀ < b₀ := by
    have h1 := ge_of_tendsto (lb.sub la) hgap
    have h2 : 0 < min δ (1 / (2 * (n : ℝ) ^ 2 * W)) := lt_min hδ (by positivity)
    linarith
  have hcl : Tendsto (fun k => binLoss f n (a (φ k), i) (b (φ k), j₀)) atTop
      (𝓝 (binLoss f n (a₀, i) (b₀, j₀))) := by
    have hh : Tendsto (fun k => height n (a (φ k), i) (b (φ k), j₀)) atTop
        (𝓝 (height n (a₀, i) (b₀, j₀))) := by
      unfold height
      refine tendsto_const_nhds.div ((lb.sub la).const_mul _) ?_
      have : 0 < b₀ - a₀ := sub_pos.2 hgap₀
      exact (mul_pos hn' this).ne'
    have hP : Tendsto (fun k => ∫ x in a (φ k)..b (φ k), f x) atTop
        (𝓝 (∫ x in a₀..b₀, f x)) := by
      have e := fun u v => integral_eq_cdf hf u v
      rw [e a₀ b₀]
      refine Tendsto.congr (fun k => (e (a (φ k)) (b (φ k))).symm) ?_
      exact (((continuous_cdf hf).tendsto b₀).comp lb).sub
        (((continuous_cdf hf).tendsto a₀).comp la)
    unfold binLoss
    exact ((hh.pow 2).mul (lb.sub la)).sub ((hh.const_mul 2).mul hP)
  have cl (t : ℕ → ℝ) (t₀ : ℝ) (ht : Tendsto t atTop (𝓝 t₀))
      (h : ∀ k, below X (t k) ≤ i ∧ i ≤ upto X (t k)) : below X t₀ ≤ i ∧ i ≤ upto X t₀ :=
    ⟨(closed_below X i).mem_of_tendsto ht (Eventually.of_forall fun k => (h k).1),
      (closed_upto X i).mem_of_tendsto ht (Eventually.of_forall fun k => (h k).2)⟩
  refine (mem_reachWith P hlt).2 ⟨ge_of_tendsto lt (Eventually.of_forall fun k => h0 _),
    cl _ _ lt fun k => hcount _, j₀, hj₀, a₀, b₀, le_of_tendsto_of_tendsto' lt la fun k => hta _,
    hgap₀, le_of_tendsto lb (Eventually.of_forall fun k => hb1 _), cl _ _ la fun k => hac _, ?_⟩
  refine (ih (n - j₀) (by omega) j₀ hj'.2 (fun k => P (1 + k)) rfl).mem_of_tendsto (lb.prodMk_nhds (lv.sub hcl)) ?_
  filter_upwards [lj] with k hk
  have := hr (φ k)
  rwa [hk] at this

theorem closed_reach (hf : IsDensity f) (hn : 0 < n) (hX : below X 1 ≤ n ∧ n ≤ upto X 1)
    (i : ℕ) (hi : i ≤ n) : IsClosed (reach f X i) := by
  simpa only [reachWith, reach, and_true] using closed_reachWith hf hn hX i hi (fun _ => True)

/-- **Optimal histograms exist.** -/
theorem exists_optimal (hf : IsDensity f) (hn : 0 < n) (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1) :
    ∃ s, IsOptimal f X s := by
  obtain ⟨C, hC⟩ := loss_lower (X := X) hf hn
  have b0 : below X 0 ≤ 0 ∧ 0 ≤ upto X 0 := by
    refine ⟨le_of_eq ?_, Nat.zero_le _⟩
    simp only [below, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ => not_lt.2 (hX i).1
  have b1 : below X 1 ≤ n ∧ n ≤ upto X 1 := by
    refine ⟨(below_le_upto X 1).trans (upto_le X 1), le_of_eq ?_⟩
    rw [upto, Finset.filter_true_of_mem fun i _ => (hX i).2]; simp
  let V : Set ℝ := {v | ((0 : ℝ), v) ∈ reach f X 0}
  have hV : IsClosed V := (closed_reach hf hn b1 0 (Nat.zero_le _)).preimage (by fun_prop)
  have hne : V.Nonempty := ⟨loss f n [(0, 0), (1, n)], le_rfl, [(1, n)],
    ⟨by simp, by simp, by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      exacts [b0, b1]⟩, le_rfl⟩
  have hbd : BddBelow V := ⟨-C, by rintro v ⟨_, s, hs, hl⟩; exact (hC s _ le_rfl hs).trans hl⟩
  obtain ⟨_, s, hs, hl⟩ := hV.csInf_mem hne hbd
  refine ⟨(0, 0) :: s, ⟨hs.chain, rfl, hs.last, hs.count⟩, fun s' h' => hl.trans ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, s' = (0, 0) :: t := by
    cases s' with
    | nil => simpa using h'.first
    | cons p t => exact ⟨t, by have := h'.first; simp at this; rw [this]⟩
  exact csInf_le hbd ⟨le_rfl, t, ⟨h'.chain, h'.last, h'.count⟩, le_rfl⟩

end FreeCuts
