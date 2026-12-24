module

public import LineCount.Basic

/-! # Contacts of partitions that are near optimal between two knots

On [0,1] the number of up-crossings exceeds the number of occupied bins by the number of contacts.
`SharpCount.deficit` bounds it for near fits. Here near optimality is only used between two knots
a and b close to the ends of [0,1]. This is what a near fit on the line has inside a window. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open GeneralPilot SharpRisk SharpCount
variable {n : ℕ} {X : Fin n → ℝ} {B P : Bins} {f g : ℝ → ℝ} {τ a b : ℝ}

/-- Between the knots a and b no other bins fit g better by more than τ. -/
def NearBetween (g : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (a b τ : ℝ) : Prop :=
  OracleCount.IsKnot B a ∧ OracleCount.IsKnot B b ∧ ∀ D, Patch (fun _ => True) a b D →
    lossOf (ext g) X (insideBins B a b) ≤ lossOf (ext g) X D + τ

/-- The loss is the sum of the losses before, between and after two knots. -/
theorem loss_three (hP : FreePartition P) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hka : OracleCount.IsKnot P a) (hkb : OracleCount.IsKnot P b) (f : ℝ → ℝ) (X : Fin n → ℝ) :
    lossOf f X P = lossOf f X (insideBins P 0 a) + lossOf f X (insideBins P a b) +
      lossOf f X (insideBins P b 1) := by
  classical
  have h0 : OracleCount.IsKnot P 0 := fun e he ht => (ht.not_ge (hP.proper _ he).1).elim
  have h1 : OracleCount.IsKnot P 1 := fun e he _ => (hP.proper _ he).2.2
  have hL := hP.inside_patch le_rfl (hab.le.trans hb) h0 hka
  have hM := hP.inside_patch ha hb hka hkb
  have hR := hP.inside_patch (ha.trans hab.le) le_rfl hkb h1
  rw [← hL.lossOf_append hM, ← (hL.append hM ha hab.le).lossOf_append hR]
  congr 1
  ext e
  simp only [insideBins, Finset.mem_union, Finset.mem_filter]
  constructor
  · intro he
    rcases lt_or_ge e.1 a with ht | ht
    · exact .inl (.inl ⟨he, (hP.proper _ he).1, hka e he ht⟩)
    rcases lt_or_ge e.1 b with ht' | ht'
    · exact .inl (.inr ⟨he, ht, hkb e he ht'⟩)
    · exact .inr ⟨he, ht', (hP.proper _ he).2.2⟩
  · rintro ((h | h) | h) <;> exact h.1

/-- `SharpCount.gains_le` between two knots. -/
theorem gains_between {ι : Type*} {K : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hK : ∀ D, Patch (fun _ => True) a b D → K ≤ lossOf f X D)
    {l r : ι → ℝ} {C : ι → Bins} (F : Finset ι) (h : FreePartition P)
    (hka : OracleCount.IsKnot P a) (hkb : OracleCount.IsKnot P b)
    (hF : ∀ i ∈ F, a ≤ l i ∧ l i < r i ∧ r i ≤ b ∧ OracleCount.IsKnot P (l i) ∧
      OracleCount.IsKnot P (r i) ∧ Patch (fun _ => True) (l i) (r i) (C i))
    (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → r i ≤ l j ∨ r j ≤ l i) :
    ∑ i ∈ F, (lossOf f X (insideBins P (l i) (r i)) - lossOf f X (C i)) ≤
      lossOf f X (insideBins P a b) - K := by
  classical
  induction F using Finset.induction_on generalizing P with
  | empty => simpa using hK _ (h.inside_patch ha hb hka hkb)
  | insert i F hi ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF i (Finset.mem_insert_self _ _)
    obtain ⟨Q, hQ, hl, hq⟩ := exists_replace f X h (ha.trans h1) h2 (h3.trans hb) h4 h5 h6
    have h0 : OracleCount.IsKnot P 0 := fun e he ht => (ht.not_ge (h.proper _ he).1).elim
    have h1' : OracleCount.IsKnot P 1 := fun e he _ => (h.proper _ he).2.2
    have qa : OracleCount.IsKnot Q a ∧ insideBins Q 0 a = insideBins P 0 a := by
      rcases ha.eq_or_lt with rfl | ha'
      · refine ⟨fun e he ht => (ht.not_ge (hQ.proper _ he).1).elim, ?_⟩
        have key {R : Bins} (hR : FreePartition R) : insideBins R 0 0 = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun e he h' => ?_
          have := hR.proper e he; linarith [h'.1, h'.2]
        rw [key hQ, key h]
      · obtain ⟨-, k2, k3⟩ := hq 0 a ha' (.inl h1) h0 hka
        exact ⟨k2, k3⟩
    have qb : OracleCount.IsKnot Q b ∧ insideBins Q b 1 = insideBins P b 1 := by
      rcases hb.eq_or_lt with rfl | hb'
      · refine ⟨fun e he _ => (hQ.proper _ he).2.2, ?_⟩
        have key {R : Bins} (hR : FreePartition R) : insideBins R 1 1 = ∅ := by
          refine Finset.filter_eq_empty_iff.mpr fun e he h' => ?_
          have := hR.proper e he; linarith [h'.1, h'.2]
        rw [key hQ, key h]
      · obtain ⟨k1, -, k3⟩ := hq b 1 hb' (.inr h3) hkb h1'
        exact ⟨k1, k3⟩
    have key (j) (hj : j ∈ F) := hq (l j) (r j) (hF j (Finset.mem_insert_of_mem hj)).2.1
      (hd j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _)
        fun e => hi (e ▸ hj)) (hF j (Finset.mem_insert_of_mem hj)).2.2.2.1
      (hF j (Finset.mem_insert_of_mem hj)).2.2.2.2.1
    have h7 := ih hQ qa.1 qb.1 (fun j hj => by
        obtain ⟨a1, a2, a3, -, -, a6⟩ := hF j (Finset.mem_insert_of_mem hj)
        exact ⟨a1, a2, a3, (key j hj).1, (key j hj).2.1, a6⟩)
      (fun j hj k hk => hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    rw [loss_three hQ ha hab hb qa.1 qb.1, loss_three h ha hab hb hka hkb, qa.2, qb.2] at hl
    rw [Finset.sum_insert hi]
    rw [Finset.sum_congr rfl fun j hj => by rw [(key j hj).2.2]] at h7
    linarith

/-- Equal histograms have the same loss between common knots. -/
theorem inside_congr (hB : FreePartition B) (hP : FreePartition P) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (h : ∀ x ∈ Ico (0:ℝ) 1, histogram X P x = histogram X B x)
    (kB : OracleCount.IsKnot B a ∧ OracleCount.IsKnot B b)
    (kP : OracleCount.IsKnot P a ∧ OracleCount.IsKnot P b) (hf : Continuous f) :
    lossOf f X (insideBins P a b) = lossOf f X (insideBins B a b) := by
  rw [hP.inside_lossOf hf X ha hab hb kP.1 kP.2, hB.inside_lossOf hf X ha hab hb kB.1 kB.2]
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
  rw [h x ⟨ha.trans hx.1, hx.2.trans_le hb⟩]

/-- **Few good contacts between two knots.** This is `SharpCount.card_gain` with near optimality
between a and b only. -/
theorem card_between {c M β : ℝ} (hc : 0 < c) (hM : 0 < M) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → ℝ) (g : ℝ → ℝ) (P : Bins) (τ a b : ℝ)
      (N : Finset ℝ) (u v h s : ℝ → ℝ), AbsolutelyContinuousOnInterval g 0 1 →
      FreePartition P → 0 ≤ a → a < b → b ≤ 1 → NearBetween g X P a b τ →
      (∀ x ∈ N, a ≤ u x ∧ v x ≤ b ∧ Piece X P (u x) x (v x) (h x) ∧ c ≤ |s x| ∧ h x ≤ M ∧
        (∫ z in (u x)..(v x), |deriv g z - s x|) ≤ |s x|/4*(v x - u x) ∧
        (0 < s x → ∀ i, X i ∉ Ico x (x + β/(n*h x))) ∧
        (s x < 0 → ∀ i, X i ∉ Ico (x - β/(n*h x)) x)) →
      c₁*N.card ≤ 2*(n:ℝ)^3*τ := by
  obtain ⟨c₁, hc₁, h1⟩ := contact_gain hc hM hβ hβ1
  refine ⟨c₁, hc₁, ?_⟩
  filter_upwards [h1, eventually_gt_atTop 0] with n h1 hn X g P τ a b N u v h s hg hP ha hab hb
    hnear hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨g1, g2, g3⟩ := ext_ac hg
  obtain ⟨M', hM', hcard, hord⟩ := exists_disjoint hP fun x hx => (hN x hx).2.2.1
  have hy (x) (hx : x ∈ M') : ∃ y ∈ Ioo (u x) (v x), c₁/(n:ℝ)^3 ≤
      binLossOf (ext g) X (u x) (v x) - binLossOf (ext g) X (u x) y -
        binLossOf (ext g) X y (v x) := by
    obtain ⟨-, -, p, ha, hhM, hs, o1, o2⟩ := hN x (hM' hx)
    obtain ⟨l0, l1, l2, l3⟩ := p.lt hP
    refine h1 X (ext g) _ (s x) (u x) x (v x) (h x) g1 g2 (fun s t => g3 s t) ha ?_ l1 l2 p.pos hhM
      p.mass_left p.mass_right o1 o2
    refine le_trans (le_of_eq ?_) hs
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun z hz => ?_)
    rw [uIoc_of_le (l1.trans l2).le] at hz
    rw [indicator_of_mem (show z ∈ Ioc (0:ℝ) 1 from ⟨l0.trans_lt hz.1, hz.2.trans l3⟩)]
  choose! y hy hgain using hy
  have hsum := gains_between (f := ext g) (X := X) (K := lossOf (ext g) X (insideBins P a b) - τ)
    ha hab hb (fun D hD => by linarith [hnear.2.2 D hD]) (l := u) (r := v)
    (C := fun x => {(u x, y x)} ∪ {(y x, v x)}) M' hP hnear.1 hnear.2.1 (fun x hx => by
      obtain ⟨l0, l3, p, -⟩ := hN x (hM' hx)
      obtain ⟨-, l1, l2, -⟩ := p.lt hP
      obtain ⟨k1, k2, -⟩ := p.inside hP g1
      exact ⟨l0, l1.trans l2, l3, k1, k2,
        (split_patch (f := ext g) (X := X) (hy x hx).1 (hy x hx).2).1⟩)
    fun x hx z hz hne => by
      rcases lt_or_gt_of_ne hne with h | h
      · exact .inl (hord x hx z hz h)
      · exact .inr (hord z hz x hx h)
  have h2 : (M'.card:ℝ)*(c₁/(n:ℝ)^3) ≤ τ := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum M' _ _ fun x hx => ?_).trans (hsum.trans_eq (by ring))
    obtain ⟨-, -, p, -⟩ := hN x (hM' hx)
    rw [(p.inside hP g1).2.2, (split_patch (hy x hx).1 (hy x hx).2).2]
    linarith [hgain x hx]
  have h3 : (N.card:ℝ) ≤ 2*M'.card := by exact_mod_cast hcard
  rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h2
  nlinarith

/-- **The contacts of a partition**, for one sample. This is `SharpCount.contacts_card` for
partitions that are near optimal only away from the ends: `hgain` is used for pieces in [d,1-d], and
the pieces near the ends are counted by up-crossings. -/
theorem contacts_card {c c₁ M β T d U : ℝ} (hB : FreePartition B) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hi : Function.Injective X) (hf : Continuous (ext f)) (hfM : ∀ x, ext f x ≤ M/2) (hM : 0 < M)
    (hβ1 : β < 1) (hT : 0 < T) (hc₁ : 0 < c₁)
    (hTd : 1/T ≤ d) {K G D : Finset (ℝ × ℝ)} {S : Finset ℝ}
    {a : ℝ × ℝ → ℝ} (hG : ∀ p ∈ G, c ≤ |a p| ∧ ∃ q ∈ K, q.1 ≤ p.1 ∧ p.2 ≤ q.2)
    (hgain : ∀ (P : Bins) (N : Finset ℝ) (u v h a : ℝ → ℝ), FreePartition P →
      (∀ x ∈ Ico (0:ℝ) 1, histogram X P x = histogram X B x) →
      (∀ e ∈ P, ∃ e' ∈ B, e'.1 ≤ e.1 ∧ e.2 ≤ e'.2) →
      (∀ x ∈ N, d ≤ u x ∧ v x ≤ 1-d ∧ Piece X P (u x) x (v x) (h x) ∧ c ≤ |a x| ∧ h x ≤ M ∧
        (∫ z in (u x)..(v x), |deriv g z - a x|) ≤ |a x|/4*(v x - u x) ∧
        (0 < a x → ∀ i, X i ∉ Ico x (x + β/(n*h x))) ∧
        (a x < 0 → ∀ i, X i ∉ Ico (x - β/(n*h x)) x)) → c₁*N.card ≤ U)
    (hbad : ∀ p ∈ G, ∀ u v, p.1 ≤ u → v ≤ p.2 → u < v → 2/(n*M) ≤ v-u → v-u ≤ 1/T →
      |a p|/4*(v-u) < (∫ z in u..v, |deriv g z - a p|) →
      Icc u v ⊆ (⋃ p ∈ D, Icc p.1 p.2) ∨ ∀ x ∈ Icc u v, ∃ s ∈ S, T*prim f x ∈ Icc s (s+1)) :
    ((contacts X B).ncard : ℝ) ≤ ups X B (⋃ p ∈ G, Icc p.1 p.2)ᶜ + 6*G.card +
      4*(n*histLoss f X B)/M + 2*T + ∑ q ∈ K, (badUps f X B β T D S q : ℝ) +
      ups X B (Icc 0 (2*d) ∪ Icc (1-2*d) 1) + U/c₁ := by
  classical
  have hX0 (i) : 0 ≤ X i := (hX i).1.le
  obtain ⟨P, hP, hh, h0, -, -, hfine⟩ := exists_noContact hB hX0
  have hfin := contacts_finite hB hX0
  set N := hfin.toFinset
  have hcard : (contacts X B).ncard = N.card := ncard_eq_toFinset_card _ hfin
  have hpiece (x) (hx : x ∈ N) := contact_piece hP hB h0 hh (hfin.mem_toFinset.mp hx)
  choose! u v h hN using hpiece
  have hF (Q : ℝ → Prop) [DecidablePred Q] : N.filter Q ⊆ N := Finset.filter_subset _ _
  have sub {N' : Finset ℝ} (h' : N' ⊆ N) : ∀ x ∈ N', Piece X P (u x) x (v x) (h x) :=
    fun x hx => hN x (h' hx)
  let N₁ := N.filter fun x => ∀ p ∈ G, ¬ (p.1 ≤ u x ∧ v x ≤ p.2)
  let N₂ := N.filter fun x => M < h x
  let N₃ := N.filter fun x => 1/T ≤ v x - u x
  let In (q : ℝ × ℝ) (x : ℝ) : Prop := Icc (u x) (v x) ⊆ Icc q.1 q.2
  let N₄ (q : ℝ × ℝ) := N.filter fun x => In q x ∧ ∃ i, X i ∈ Ico x (x + β/(n*h x))
  let N₅ (q : ℝ × ℝ) := N.filter fun x => In q x ∧ ∃ i, X i ∈ Ico (x - β/(n*h x)) x
  let N₆ (q : ℝ × ℝ) := N.filter fun x => In q x ∧ Icc (u x) (v x) ⊆ ⋃ p ∈ D, Icc p.1 p.2
  let N₇ (q : ℝ × ℝ) := N.filter fun x => In q x ∧
    ∀ y ∈ Icc (u x) (v x), ∃ s ∈ S, T*prim f y ∈ Icc s (s+1)
  let N₉ := N.filter fun x => v x - u x ≤ d ∧ (u x < d ∨ 1-d < v x)
  let N₈ := N.filter fun x => ∃ p ∈ G, (d ≤ u x ∧ v x ≤ 1-d) ∧ h x ≤ M ∧
    (∫ z in (u x)..(v x), |deriv g z - a p|) ≤ |a p|/4*(v x - u x) ∧
    (0 < a p → ∀ i, X i ∉ Ico x (x + β/(n*h x))) ∧ (a p < 0 → ∀ i, X i ∉ Ico (x - β/(n*h x)) x)
  have hsub : N ⊆
      N₁ ∪ (N₂ ∪ (N₃ ∪ ((K.biUnion fun q => N₄ q ∪ (N₅ q ∪ (N₆ q ∪ N₇ q))) ∪ (N₉ ∪ N₈)))) := by
    intro x hx
    have p := hN x hx
    obtain ⟨-, l1, l2, -⟩ := p.lt hP
    simp only [N₁, N₂, N₃, N₄, N₅, N₆, N₇, N₈, N₉, Finset.mem_union, Finset.mem_filter,
      Finset.mem_biUnion, hx, true_and]
    by_cases c1 : ∀ p ∈ G, ¬ (p.1 ≤ u x ∧ v x ≤ p.2)
    · exact .inl c1
    by_cases c2 : M < h x
    · exact .inr (.inl c2)
    by_cases c3 : 1/T ≤ v x - u x
    · exact .inr (.inr (.inl c3))
    push Not at c1 c2 c3
    obtain ⟨p', hp', p1, p2⟩ := c1
    obtain ⟨-, q, hq, q1, q2⟩ := hG p' hp'
    have hIn : In q x := Icc_subset_Icc (q1.trans p1) (p2.trans q2)
    refine .inr (.inr (.inr ?_))
    by_cases c4 : ∃ i, X i ∈ Ico x (x + β/(n*h x))
    · exact .inl ⟨q, hq, .inl ⟨hIn, c4⟩⟩
    by_cases c5 : ∃ i, X i ∈ Ico (x - β/(n*h x)) x
    · exact .inl ⟨q, hq, .inr (.inl ⟨hIn, c5⟩)⟩
    push Not at c4 c5
    by_cases c0 : u x < d ∨ 1-d < v x
    · exact .inr (.inl ⟨c3.le.trans hTd, c0⟩)
    push Not at c0
    rcases le_or_gt (∫ z in (u x)..(v x), |deriv g z - a p'|) (|a p'|/4*(v x - u x)) with c6 | c6
    · exact .inr (.inr ⟨p', hp', c0, c2, c6, fun _ => c4, fun _ => c5⟩)
    have hn : (0:ℝ) < n := by exact_mod_cast mass_pos_nat (p.occ_left hP)
    have hw : 2/(n*M) ≤ v x - u x := by
      obtain ⟨w1, w2⟩ := p.width hP
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c2
        (sub_pos.mpr (l1.trans l2)).le) hn.le
      linarith
    rcases hbad p' hp' _ _ p1 p2 (l1.trans l2) hw c3.le c6 with c7 | c7
    · exact .inl ⟨q, hq, .inr (.inr (.inl ⟨hIn, c7⟩))⟩
    · exact .inl ⟨q, hq, .inr (.inr (.inr ⟨hIn, c7⟩))⟩
  have ue (I : Set ℝ) := ups_eq_of_histogram hX hh I
  have b1 : N₁.card ≤ ups X B (⋃ p ∈ G, Icc p.1 p.2)ᶜ + 6*G.card := by
    rw [← ue]
    exact card_leaving hP hX0 hi (sub (hF _)) G fun x hx => (Finset.mem_filter.mp hx).2
  have b2 : (N₂.card:ℝ) ≤ 4*(n*histLoss f X B)/M := by
    rw [le_div_iff₀ hM, mul_comm, ← histLoss_congr hh, ← histLoss_ext, hP.histLoss_cont X hf]
    exact card_high hP (sub (hF _)) hf hM hfM fun x hx => (Finset.mem_filter.mp hx).2
  have b3 : (N₃.card:ℝ) ≤ 2*T := by
    have := card_long (w := 1/T) hP (sub (hF _)) fun x hx => (Finset.mem_filter.mp hx).2
    rwa [div_mul_eq_mul_div, one_mul, div_le_iff₀ hT] at this
  have b4 (q : ℝ × ℝ) : (N₄ q ∪ (N₅ q ∪ (N₆ q ∪ N₇ q))).card ≤ badUps f X B β T D S q := by
    have d4 : (N₄ q).card ≤ weakUps β X B (Icc q.1 q.2) := by
      rw [← weakUps_eq_of_histogram hX hh]
      exact card_weak_right hP hX0 (sub (hF _)) hβ1 (fun x hx => (Finset.mem_filter.mp hx).2.1)
        fun x hx => (Finset.mem_filter.mp hx).2.2
    have d5 : (N₅ q).card ≤ weakUps β X B (Icc q.1 q.2) := by
      rw [← weakUps_eq_of_histogram hX hh]
      exact card_weak_left hP hX0 hi (sub (hF _)) hβ1 (fun x hx => (Finset.mem_filter.mp hx).2.1)
        fun x hx => (Finset.mem_filter.mp hx).2.2
    have mem {x : ℝ} (hx : x ∈ N) {y : ℝ} (hy : y ∈ Ico x (v x)) : y ∈ Icc (u x) (v x) :=
      ⟨((hN x hx).lt hP).2.1.le.trans hy.1, hy.2.le⟩
    have d6 : (N₆ q).card ≤ ups X B ((⋃ p ∈ D, Icc p.1 p.2) ∩ Icc q.1 q.2) := by
      rw [← ue]
      refine card_inside hP hX0 hi (sub (hF _)) fun x hx y hy => ?_
      obtain ⟨hx, h1, h2⟩ := Finset.mem_filter.mp hx
      exact ⟨h2 (mem hx hy), h1 (mem hx hy)⟩
    have d7 : (N₇ q).card ≤ ups X B {x ∈ Icc q.1 q.2 | ∃ s ∈ S, T*prim f x ∈ Icc s (s+1)} := by
      rw [← ue]
      refine card_inside hP hX0 hi (sub (hF _)) fun x hx y hy => ?_
      obtain ⟨hx, h1, h2⟩ := Finset.mem_filter.mp hx
      exact ⟨h1 (mem hx hy), h2 y (mem hx hy)⟩
    have e1 := Finset.card_union_le (N₄ q) (N₅ q ∪ (N₆ q ∪ N₇ q))
    have e2 := Finset.card_union_le (N₅ q) (N₆ q ∪ N₇ q)
    have e3 := Finset.card_union_le (N₆ q) (N₇ q)
    unfold badUps
    omega
  have b9 : N₉.card ≤ ups X B (Icc 0 (2*d) ∪ Icc (1-2*d) 1) := by
    rw [← ue]
    refine card_inside hP hX0 hi (sub (hF _)) fun x hx y hy => ?_
    obtain ⟨hx, h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨l0, l1, l2, l3⟩ := (hN x hx).lt hP
    rcases h2 with h2 | h2
    · exact .inl ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · exact .inr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have b8 : (N₈.card:ℝ) ≤ U/c₁ := by
    rw [le_div_iff₀ hc₁, mul_comm]
    have hp : ∀ x ∈ N₈, ∃ p ∈ G, (d ≤ u x ∧ v x ≤ 1-d) ∧ h x ≤ M ∧
        (∫ z in (u x)..(v x), |deriv g z - a p|) ≤ |a p|/4*(v x - u x) ∧
        (0 < a p → ∀ i, X i ∉ Ico x (x + β/(n*h x))) ∧
        (a p < 0 → ∀ i, X i ∉ Ico (x - β/(n*h x)) x) := fun x hx => (Finset.mem_filter.mp hx).2
    choose! p hpG p0 p1 p2 p3 p4 using hp
    exact hgain P N₈ u v h (fun x => a (p x)) hP hh hfine fun x hx =>
      ⟨(p0 x hx).1, (p0 x hx).2, sub (hF _) x hx, (hG _ (hpG x hx)).1, p1 x hx, p2 x hx,
        p3 x hx, p4 x hx⟩
  have a5 : (K.biUnion fun q => N₄ q ∪ (N₅ q ∪ (N₆ q ∪ N₇ q))).card ≤
      ∑ q ∈ K, badUps f X B β T D S q :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ => b4 q)
  have a6 : N.card ≤ (ups X B (⋃ p ∈ G, Icc p.1 p.2)ᶜ + 6*G.card) + N₂.card + N₃.card +
      (∑ q ∈ K, badUps f X B β T D S q) + (N₉ ∪ N₈).card :=
    (Finset.card_le_card hsub).trans (card_five b1 a5)
  have a8 := (Finset.card_union_le N₉ N₈).trans (Nat.add_le_add_right b9 _)
  rw [hcard]
  have a7 : (N.card:ℝ) ≤ (ups X B (⋃ p ∈ G, Icc p.1 p.2)ᶜ + 6*G.card) + N₂.card + N₃.card +
      (∑ q ∈ K, (badUps f X B β T D S q : ℝ)) +
      (ups X B (Icc 0 (2*d) ∪ Icc (1-2*d) 1) + N₈.card) := by
    exact_mod_cast a6.trans (Nat.add_le_add_left a8 _)
  linarith

end OracleCount.LineCount
