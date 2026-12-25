module

public import FreeCuts.NotchDip

/-!
# Every good end of a flat can be made a knot

Lemma 2 of `oracle/notes/notched-density.md` for partitions: at an end of a flat where the
empirical law is close to the true one, a knot can be added, and possibly one at the other end of
the dip, without increasing the loss.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts.Notch

variable {n : ℕ} {X : Fin n → ℝ} {f F : ℝ → ℝ} {p q : Knot} {s u v : List Knot}
variable {δ τ w α β : ℝ}

theorem mem_bounds (h : IsPartition X s) {k : Knot} (hk : k ∈ s) : 0 ≤ k.1 ∧ k.1 ≤ 1 := by
  have h0 : ((0 : ℝ), 0) ∈ s := List.mem_of_mem_head? (by rw [h.first]; rfl)
  have h1 : ((1 : ℝ), n) ∈ s := List.mem_of_getLast? h.last
  have hp := pairwise h
  constructor
  · cases s with
    | nil => simp at hk
    | cons a s =>
      have ha : a = (0, 0) := by simpa using h.first
      rcases List.mem_cons.1 hk with rfl | hk
      · simp [ha]
      · have := ((List.pairwise_cons.1 hp).1 k hk).1; rw [ha] at this; exact this.le
  · by_contra hc
    push Not at hc
    obtain ⟨u, m, v, rfl⟩ := exists_split h h1 hk hc
    have hl := h.last
    simp only [List.getLast?_append, List.getLast?_cons] at hl
    have hq : (1, n) ∈ k :: v := by
      refine List.mem_of_getLast? (l := k :: v) ?_
      simpa [List.getLast?_cons] using hl
    rcases List.mem_cons.1 hq with e | e
    · rw [← e] at hc; exact lt_irrefl _ hc
    · exact absurd ((places h).2.2.2 _ e) (not_lt.2 hc.le)

/-- What is needed beside the left end `α` of a flat `[α, β]` with a dip `[w, α]`. -/
structure LeftDip (F : ℝ → ℝ) (X : Fin n → ℝ) (δ w α β : ℝ) : Prop where
  pos : 0 < δ
  dip : δ ≤ α - w
  long : δ ≤ β - α
  eq : F α = α
  eq' : F w = α
  ramp : ∀ x y, w - (α - w) / 8 ≤ x → x ≤ y → y ≤ w → y - x ≤ F y - F x
  flat : ∀ r ∈ Icc α β, (r - α) / 2 ≤ F r - α
  empty : ∀ i, X i ∉ Icc w α

/-- What is needed beside the right end `β` of a flat `[α, β]` with a dip `[β, w]`. -/
structure RightDip (F : ℝ → ℝ) (X : Fin n → ℝ) (δ w α β : ℝ) : Prop where
  pos : 0 < δ
  dip : δ ≤ w - β
  long : δ ≤ β - α
  eq : F β = β
  eq' : F w = β
  ramp : ∀ x y, w ≤ x → x ≤ y → y ≤ w + (w - β) / 8 → y - x ≤ F y - F x
  flat : ∀ r ∈ Icc α β, (β - r) / 2 ≤ β - F r
  empty : ∀ i, X i ∉ Icc β w

theorem LeftDip.fixed (h : LeftDip F X δ w α β) (hF : Reg f F) : Fixed F X α := by
  have := h.pos; have := h.dip; have := h.long
  refine ⟨h.eq, fun i hi => h.empty i ⟨by linarith, hi.le⟩, fun i hi => ?_, fun i hi => ?_⟩
  · have hw : X i < w := by
      by_contra hc; exact h.empty i ⟨not_lt.1 hc, hi.le⟩
    rcases le_total (w - (α - w) / 8) (X i) with hl | hl
    · linarith [h.ramp _ w hl hw.le le_rfl, h.eq']
    · linarith [h.ramp (w - (α - w) / 8) w le_rfl (by linarith) le_rfl, h.eq', hF.mono _ _ hl]
  · rcases le_total (X i) β with hl | hl
    · linarith [h.flat _ ⟨hi.le, hl⟩]
    · linarith [h.flat β ⟨by linarith, le_rfl⟩, hF.mono _ _ hl]

theorem RightDip.fixed (h : RightDip F X δ w α β) (hF : Reg f F) : Fixed F X β := by
  have := h.pos; have := h.dip; have := h.long
  refine ⟨h.eq, fun i hi => h.empty i ⟨hi.ge, by linarith⟩, fun i hi => ?_, fun i hi => ?_⟩
  · rcases le_total α (X i) with hl | hl
    · linarith [h.flat _ ⟨hl, hi.le⟩]
    · linarith [h.flat α ⟨le_rfl, by linarith⟩, hF.mono _ _ hl]
  · have hw : w < X i := by
      by_contra hc; exact h.empty i ⟨hi.le, not_lt.1 hc⟩
    rcases le_total (X i) (w + (w - β) / 8) with hl | hl
    · linarith [h.ramp w _ le_rfl hw.le hl, h.eq']
    · linarith [h.ramp w (w + (w - β) / 8) le_rfl (by linarith) le_rfl, h.eq', hF.mono _ _ hl]

/-- No observation lies between two places on the edge of an empty interval. -/
theorem below_eq {a b : ℝ} (hab : a ≤ b) (h : ∀ i, X i ∉ Icc a b) : below X b = below X a := by
  unfold below
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hi => by by_contra hc; exact h i ⟨not_lt.1 hc, hi.le⟩, fun hi => hi.trans_le hab⟩

theorem upto_eq {a b : ℝ} (hab : a ≤ b) (h : ∀ i, X i ∉ Icc a b) : upto X b = below X a := by
  unfold below upto
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hi => by by_contra hc; exact h i ⟨not_lt.1 hc, hi⟩, fun hi => hi.le.trans hab⟩

/-- **Lemma 2 at a left end.** -/
theorem LeftDip.cut (h : LeftDip F X δ w α β) (hF : Reg f F) (hn : 0 < n)
    (hτ : τ ≤ δ ^ 3 / 12288) (hG : Good τ (fun i => F (X i)) α)
    (hs : IsPartition X (u ++ p :: q :: v)) (hp : p.1 < α) (hq : α < q.1) :
    ∃ s', IsPartition X s' ∧ loss f n s' ≤ loss f n (u ++ p :: q :: v) ∧
      (∀ k ∈ u ++ p :: q :: v, k ∈ s') ∧ (α, below X α) ∈ s' := by
  have hδ := h.pos; have hd := h.dip; have hL := h.long
  have hwα : w < α := by linarith
  have hfx := h.fixed hF
  have hp0 := (mem_bounds hs (k := p) (by simp)).1
  have hq1 := (mem_bounds hs (k := q) (by simp)).2
  have cp := hs.count p (by simp)
  have cq := hs.count q (by simp)
  have h1w : ∀ i, X i ∉ Icc α α := fun i hi => h.empty i ⟨hwα.le.trans hi.1, hi.2⟩
  have hcα : below X α ≤ below X α ∧ below X α ≤ upto X α := ⟨le_rfl, below_le_upto X α⟩
  have hins : IsPartition X (u ++ p :: (α, below X α) :: q :: v) :=
    hs.insert (z := (α, below X α)) hp hq hcα
  have flat2 : (q.1 - α) / 2 ≤ F q.1 - α ∨ δ / 16 < F q.1 - α := by
    rcases le_total q.1 β with hl | hl
    · exact .inl (h.flat _ ⟨hq.le, hl⟩)
    · right; linarith [h.flat β ⟨by linarith, le_rfl⟩, hF.mono _ _ hl]
  have hP2 : 0 < F q.1 - α := by rcases flat2 with h | h <;> linarith
  obtain ⟨A0, A1, A2⟩ := right_count hF hfx hn hG hq hq1 hP2 cq
  rcases le_or_gt w p.1 with hw | hw
  · refine ⟨_, hins, ?_, fun k hk => ?_, by simp⟩
    · rw [loss_insert]
      have e2 : p.2 = below X α := by
        have := below_eq hwα.le h.empty
        have := upto_eq hwα.le h.empty
        have := below_mono X hw
        have : upto X p.1 ≤ below X α := upto_le_below X hp
        omega
      have eF : F p.1 = α :=
        le_antisymm (by linarith [hF.mono _ _ hp.le, h.eq]) (by linarith [hF.mono _ _ hw, h.eq'])
      rw [binLoss_form hF hn (p := p) (q := (α, below X α)) hp,
        binLoss_form hF hn (p := (α, below X α)) (q := q) hq,
        binLoss_form hF hn (p := p) (q := q) (hp.trans hq)]
      simp only [e2, eF, h.eq]
      have := core_one (r := q.1 - α) (h := q.1 - p.1) (by linarith) (by linarith) A0
        (by linarith : ((q.2 : ℝ) - below X α) / n ≤ 2 * (F q.1 - α))
      simp only [sub_self, zero_div, zero_pow two_ne_zero, mul_zero]
      linarith
    · simp only [List.mem_append, List.mem_cons] at hk ⊢; tauto
  · have hcw : below X w ≤ below X α ∧ below X α ≤ upto X w := by
      rw [below_eq hwα.le h.empty]; exact ⟨le_rfl, below_le_upto X w⟩
    have hins2 : IsPartition X (u ++ p :: (w, below X α) :: (α, below X α) :: q :: v) :=
      hins.insert (z := (w, below X α)) hw hwα hcw
    refine ⟨_, hins2, ?_, fun k hk => ?_, by simp⟩
    · rw [loss_insert, loss_insert]
      have r1 : w - p.1 ≤ α - F p.1 ∨ δ / 16 < α - F p.1 := by
        rcases le_total (w - (α - w) / 8) p.1 with hl | hl
        · left; linarith [h.ramp _ w hl hw.le le_rfl, h.eq']
        · right
          linarith [h.ramp (w - (α - w) / 8) w le_rfl (by linarith) le_rfl, h.eq', hF.mono _ _ hl]
      have hP1 : 0 < α - F p.1 := by rcases r1 with h | h <;> linarith
      obtain ⟨B0, B1, B2⟩ := left_count hF hfx hn hG hp hp0 hP1 cp
      have l1 := hF.lip _ _ hw.le
      have l2 := hF.lip _ _ hq.le
      rw [h.eq'] at l1; rw [h.eq] at l2
      have τ0 : 0 ≤ τ := by
        by_contra hc; nlinarith [sq_nonneg (((q.2 : ℝ) - below X α) / n - (F q.1 - α))]
      have := core_two (l := w - p.1) (v := α - w) (r := q.1 - α) (T := 3 * τ) (δ := δ)
        (by linarith) (by linarith) hδ hd (by linarith) B0 A0 hP1.le hP2.le (by linarith) B1 A1
        (by nlinarith) (by nlinarith) r1 flat2
      rw [binLoss_form hF hn (p := p) (q := (α, below X α)) hp,
        binLoss_form hF hn (p := (α, below X α)) (q := q) hq,
        binLoss_form hF hn (p := p) (q := (w, below X α)) hw,
        binLoss_form hF hn (p := (w, below X α)) (q := (α, below X α)) hwα,
        binLoss_form hF hn (p := p) (q := q) (hp.trans hq)]
      have e1 : w - p.1 + (α - w) + (q.1 - α) = q.1 - p.1 := by ring
      have e2 : ((below X α : ℝ) - p.2) / n + ((q.2 : ℝ) - below X α) / n =
        ((q.2 : ℝ) - p.2) / n := by ring
      have e3 : α - F p.1 + (F q.1 - α) = F q.1 - F p.1 := by ring
      rw [e1, e2, e3] at this
      simp only [h.eq, h.eq', sub_self, zero_div, zero_pow two_ne_zero, mul_zero]
      linarith
    · simp only [List.mem_append, List.mem_cons] at hk ⊢; tauto

/-- **Lemma 2 at a right end.** -/
theorem RightDip.cut (h : RightDip F X δ w α β) (hF : Reg f F) (hn : 0 < n)
    (hτ : τ ≤ δ ^ 3 / 12288) (hG : Good τ (fun i => F (X i)) β)
    (hs : IsPartition X (u ++ p :: q :: v)) (hp : p.1 < β) (hq : β < q.1) :
    ∃ s', IsPartition X s' ∧ loss f n s' ≤ loss f n (u ++ p :: q :: v) ∧
      (∀ k ∈ u ++ p :: q :: v, k ∈ s') ∧ (β, below X β) ∈ s' := by
  have hδ := h.pos; have hd := h.dip; have hL := h.long
  have hwβ : β < w := by linarith
  have hfx := h.fixed hF
  have hp0 := (mem_bounds hs (k := p) (by simp)).1
  have hq1 := (mem_bounds hs (k := q) (by simp)).2
  have cp := hs.count p (by simp)
  have cq := hs.count q (by simp)
  have hcβ : below X β ≤ below X β ∧ below X β ≤ upto X β := ⟨le_rfl, below_le_upto X β⟩
  have hins : IsPartition X (u ++ p :: (β, below X β) :: q :: v) :=
    hs.insert (z := (β, below X β)) hp hq hcβ
  have flat2 : (β - p.1) / 2 ≤ β - F p.1 ∨ δ / 16 < β - F p.1 := by
    rcases le_total α p.1 with hl | hl
    · exact .inl (h.flat _ ⟨hl, hp.le⟩)
    · right; linarith [h.flat α ⟨le_rfl, by linarith⟩, hF.mono _ _ hl]
  have hP2 : 0 < β - F p.1 := by rcases flat2 with h | h <;> linarith
  obtain ⟨A0, A1, A2⟩ := left_count hF hfx hn hG hp hp0 hP2 cp
  rcases le_or_gt q.1 w with hw | hw
  · refine ⟨_, hins, ?_, fun k hk => ?_, by simp⟩
    · rw [loss_insert]
      have e2 : q.2 = below X β := by
        have := upto_eq hwβ.le h.empty
        have : below X β ≤ below X q.1 := below_mono X hq.le
        have : upto X q.1 ≤ upto X w :=
          Finset.card_le_card fun _ h => by simp at h ⊢; exact h.trans hw
        omega
      have eF : F q.1 = β :=
        le_antisymm (by linarith [hF.mono _ _ hw, h.eq']) (by linarith [hF.mono _ _ hq.le, h.eq])
      rw [binLoss_form hF hn (p := p) (q := (β, below X β)) hp,
        binLoss_form hF hn (p := (β, below X β)) (q := q) hq,
        binLoss_form hF hn (p := p) (q := q) (hp.trans hq)]
      simp only [e2, eF, h.eq]
      have := core_one (r := β - p.1) (h := q.1 - p.1) (by linarith) (by linarith) A0
        (by linarith : ((below X β : ℝ) - p.2) / n ≤ 2 * (β - F p.1))
      simp only [sub_self, zero_div, zero_pow two_ne_zero, mul_zero]
      linarith
    · simp only [List.mem_append, List.mem_cons] at hk ⊢; tauto
  · have hcw : below X w ≤ below X β ∧ below X β ≤ upto X w := by
      have := below_eq hwβ.le h.empty
      have := below_le_upto X w
      omega
    have hins2 : IsPartition X ((u ++ [p]) ++ (β, below X β) :: (w, below X β) :: q :: v) :=
      IsPartition.insert (z := (w, below X β)) (by simpa using hins) hwβ hw hcw
    refine ⟨_, hins2, ?_, fun k hk => ?_, by simp⟩
    · rw [loss_insert, List.append_assoc, List.singleton_append, loss_insert]
      have r1 : q.1 - w ≤ F q.1 - β ∨ δ / 16 < F q.1 - β := by
        rcases le_total q.1 (w + (w - β) / 8) with hl | hl
        · left; linarith [h.ramp w _ le_rfl hw.le hl, h.eq']
        · right
          linarith [h.ramp w (w + (w - β) / 8) le_rfl (by linarith) le_rfl, h.eq', hF.mono _ _ hl]
      have hP1 : 0 < F q.1 - β := by rcases r1 with h | h <;> linarith
      obtain ⟨B0, B1, B2⟩ := right_count hF hfx hn hG hq hq1 hP1 cq
      have l1 := hF.lip _ _ hw.le
      have l2 := hF.lip _ _ hp.le
      rw [h.eq'] at l1; rw [h.eq] at l2
      have τ0 : 0 ≤ τ := by
        by_contra hc; nlinarith [sq_nonneg (((q.2 : ℝ) - below X β) / n - (F q.1 - β))]
      have := core_two (l := q.1 - w) (v := w - β) (r := β - p.1) (T := 3 * τ) (δ := δ)
        (by linarith) (by linarith) hδ hd (by linarith) B0 A0 hP1.le hP2.le (by linarith) B1 A1
        (by nlinarith) (by nlinarith) r1 flat2
      rw [binLoss_form hF hn (p := p) (q := (β, below X β)) hp,
        binLoss_form hF hn (p := (β, below X β)) (q := q) hq,
        binLoss_form hF hn (p := (w, below X β)) (q := q) hw,
        binLoss_form hF hn (p := (β, below X β)) (q := (w, below X β)) hwβ,
        binLoss_form hF hn (p := p) (q := q) (hp.trans hq)]
      have e1 : q.1 - w + (w - β) + (β - p.1) = q.1 - p.1 := by ring
      have e2 : ((q.2 : ℝ) - below X β) / n + ((below X β : ℝ) - p.2) / n =
        ((q.2 : ℝ) - p.2) / n := by ring
      have e3 : F q.1 - β + (β - F p.1) = F q.1 - F p.1 := by ring
      rw [e1, e2, e3] at this
      simp only [h.eq, h.eq', sub_self, zero_div, zero_pow two_ne_zero, mul_zero]
      linarith
    · simp only [List.mem_append, List.mem_cons] at hk ⊢; tauto

/-- A place where a cut costs nothing can be made a knot of an optimal partition. -/
theorem add_knot {e : ℝ} (h : IsOptimal f X s) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hne : ∀ i, X i ≠ e)
    (hcut : 0 < e → e < 1 → ∀ (u : List Knot) (p q : Knot) (v : List Knot),
      IsPartition X (u ++ p :: q :: v) → p.1 < e →
      e < q.1 → ∃ s', IsPartition X s' ∧ loss f n s' ≤ loss f n (u ++ p :: q :: v) ∧
        (∀ k ∈ u ++ p :: q :: v, k ∈ s') ∧ (e, below X e) ∈ s') :
    ∃ s', IsOptimal f X s' ∧ (∀ k ∈ s, k ∈ s') ∧ (e, below X e) ∈ s' := by
  by_cases hk : ∃ k ∈ s, k.1 = e
  · obtain ⟨k, hk, rfl⟩ := hk
    refine ⟨s, h, fun _ h => h, ?_⟩
    have h1 := h.1.count k hk
    have h2 : upto X k.1 = below X k.1 :=
      upto_eq le_rfl fun i hi => hne i (le_antisymm hi.2 hi.1)
    have : below X k.1 = k.2 := by omega
    rw [this]; exact hk
  · push Not at hk
    have h0 : 0 < e := lt_of_le_of_ne he0
      (hk _ (List.mem_of_mem_head? (by rw [h.1.first]; rfl) : ((0 : ℝ), 0) ∈ s))
    have h1 : e < 1 := lt_of_le_of_ne he1
      (hk _ (List.mem_of_getLast? h.1.last : ((1 : ℝ), n) ∈ s)).symm
    obtain ⟨u, p, q, v, rfl, hp, hq⟩ := exists_bin h.1 h0 h1 hk
    obtain ⟨s', h2, h3, h4, h5⟩ := hcut h0 h1 u p q v h.1 hp hq
    exact ⟨s', h.of_le h2 h3, h4, h5⟩

end FreeCuts.Notch
