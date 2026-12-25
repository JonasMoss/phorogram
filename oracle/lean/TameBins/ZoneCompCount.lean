module

public import TameBins.ZoneWin
public import TameBins.GapShared

/-!
# Lemma 5, the part without probability

Let a zone `[a,b]` have a stretch at both ends in which there is a cut, with a knot of the best
histogram `s` on both sides of each cut. Then the number of bins of `s` in the zone and the count of
the problem on the zone differ by at most `3 Y + 2`, where `Y` bounds the numbers of bins in the two
stretches (`least_near`, `greatest_near`).

The knots of `s` need not be cuts, since they may have the right count. But `s` can be changed in the
two stretches so that it has both cuts (`exchange`). The best parts on `[a,b]` have both cuts anyway.
Between the cuts all best parts may be exchanged.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace TameBins.Zone
open FreeCuts (Knot below upto loss bins)
open FreeCuts.Notch (loss_middle bins_middle)
open Rigid (IsSeg)
open OracleCount (draw)
open OracleCount.CLT (winCounts winLo winHi)
open Rest (inside steps_iff inside_univ inside_mono inside_congr)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D I J : Set ℝ} {s t u v m : List Knot} {p q z : Knot}
  {a b lo hi p₀ q₀ τ τ₁ τ₂ Y : ℝ} {A : Set Knot} {k : ℕ}

/-- A knot cuts the number of bins into two parts. -/
theorem inside_split (I : Set ℝ) : ∀ s, Steps s → z ∈ s →
    inside I s = inside (I ∩ Iic z.1) s + inside (I ∩ Ici z.1) s
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | p :: q :: s, h, hz => by
    classical
    have h1 := List.isChain_cons_cons.1 h
    have h2 := (List.pairwise_cons.1 (steps_iff.1 h)).1
    simp only [inside, mem_inter_iff, mem_Iic, mem_Ici]
    rcases List.mem_cons.1 hz with rfl | hz
    · have e1 : inside (I ∩ Iic z.1) (q :: s) = 0 := by
        rw [← nonpos_iff_eq_zero]
        have h3 : Steps (q :: s) := h1.2
        calc _ ≤ inside ∅ (q :: s) := le_of_eq (inside_none (I := I ∩ Iic z.1)
              fun x hx hx' => (h2 x hx).1.not_ge hx'.2)
          _ = 0 := inside_empty _
      have e2 : inside (I ∩ Ici z.1) (q :: s) = inside I (q :: s) :=
        inside_all fun x hx => ⟨fun h => h.1, fun h => ⟨h, (h2 x hx).1.le⟩⟩
      rw [e1, e2]
      have := h1.1.1
      simp [this.le, this.not_ge]
    · have ih := inside_split I (q :: s) h1.2 hz
      have h3 : q.1 ≤ z.1 := by
        rcases List.mem_cons.1 hz with rfl | hz
        exacts [le_rfl, ((List.pairwise_cons.1 (steps_iff.1 h1.2)).1 z hz).1.le]
      have h4 := h1.1.1.trans_le h3
      rw [ih]
      simp only [h3, h4.le, h4.not_ge, and_true, and_false, false_and, ite_false]
      ring
where
  inside_all {I J : Set ℝ} : ∀ {s : List Knot}, (∀ x ∈ s, x.1 ∈ I ↔ x.1 ∈ J) →
      inside I s = inside J s
    | [], _ => rfl
    | [_], _ => rfl
    | p :: q :: s, h => by
      classical
      simp only [inside, h p (by simp), h q (by simp)]
      rw [inside_all fun x hx => h x (List.mem_cons_of_mem _ hx)]
  inside_empty : ∀ s : List Knot, inside ∅ s = 0
    | [] => rfl
    | [_] => rfl
    | _ :: q :: s => by simp [inside, inside_empty (q :: s)]
  inside_none {I : Set ℝ} {s : List Knot} (h : ∀ x ∈ s, x.1 ∉ I) :
      inside I s = inside ∅ s := inside_all fun x hx => by simp [h x hx]

theorem inside_Icc (h : Steps s) (hz : z ∈ s) (h1 : a ≤ z.1) (h2 : z.1 ≤ b) :
    inside (Icc a b) s = inside (Icc a z.1) s + inside (Icc z.1 b) s := by
  have e1 : Icc a b ∩ Iic z.1 = Icc a z.1 := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Iic]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans h2⟩, h.2⟩⟩
  have e2 : Icc a b ∩ Ici z.1 = Icc z.1 b := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Ici]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h1.trans h.1, h.2⟩, h.1⟩⟩
  rw [inside_split _ s h hz, e1, e2]

/-! ## Parts of best parts -/

/-- **A part of a best part** is best, and all best parts between the same knots can take its place. -/
theorem seg_part (h : Rigid.IsBest f n A p q s) {x y : Knot} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x.1 < y.1) :
    (∃ r, Rigid.IsBest f n A x y r ∧ inside (Icc x.1 y.1) s = bins r) ∧
    ∀ r, Rigid.IsBest f n A x y r → ∃ s', Rigid.IsBest f n A p q s' ∧
      inside univ s' + inside (Icc x.1 y.1) s = inside univ s + bins r := by
  obtain ⟨u, m, v, rfl⟩ := Gap.exists_split h.1.chain hx hy hxy
  have e := Rest.inside_part h.1.chain
  have hc := List.isChain_split.1 h.1.chain
  have hc2 := hc.2
  rw [← List.cons_append] at hc2
  have hc3 := List.isChain_split.1 hc2
  have hm : IsSeg A x y (x :: (m ++ [y])) :=
    ⟨Gap.middle_steps h.1.chain, rfl, by rw [← List.cons_append]; exact List.getLast?_concat ..,
      fun z hz => h.1.mem z (by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; tauto)⟩
  -- other parts
  have key (r) (hr : IsSeg A x y r) : ∃ w, r = x :: (w ++ [y]) ∧
      IsSeg A p q (u ++ x :: (w ++ y :: v)) := by
    obtain ⟨w, rfl⟩ := hr.form hxy
    refine ⟨w, rfl, ⟨List.isChain_split.2 ⟨hc.1, ?_⟩, ?_, ?_, fun z hz => ?_⟩⟩
    · rw [← List.cons_append]; exact List.isChain_split.2 ⟨hr.chain, hc3.2⟩
    · have := h.1.first; cases u <;> simpa using this
    · have := h.1.last
      rw [List.getLast?_append_of_ne_nil _ (by simp), ← List.cons_append,
        List.getLast?_append_of_ne_nil _ (by simp)] at this ⊢
      exact this
    · by_cases hw : z ∈ w
      · exact hr.mem z (by simp [hw])
      · refine h.1.mem z ?_
        simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
  have hbest : Rigid.IsBest f n A x y (x :: (m ++ [y])) := ⟨hm, fun r hr => by
    obtain ⟨w, rfl, h1⟩ := key r hr
    have := h.2 _ h1
    rw [loss_middle, loss_middle] at this
    linarith⟩
  refine ⟨⟨_, hbest, e⟩, fun r hr => ?_⟩
  obtain ⟨w, rfl, h1⟩ := key r hr.1
  refine ⟨_, ⟨h1, fun s' hs' => le_trans ?_ (h.2 s' hs')⟩, ?_⟩
  · rw [loss_middle, loss_middle]
    have := hr.2 _ hm
    linarith
  · rw [e, inside_univ, inside_univ, bins_middle, bins_middle]; omega

/-! ## The exchange in one stretch -/

/-- **A best histogram with a cut**, close to a given one. `Y` bounds the numbers of bins in `J`. -/
theorem exchange (hf : Density f) (hD : IsClosed D) (hn : 0 < n) (hX : Function.Injective X)
    (hI : Icc lo hi ⊆ D) (hcut : Gap.Cuts f D X lo hi p₀ q₀ τ) (hs : Gap.IsBest f D X s)
    (hp : p ∈ s) (hq : q ∈ s) (h1 : lo ≤ p.1) (h2 : p.1 < p₀) (h3 : q₀ < q.1) (h4 : q.1 < hi)
    (hJ : Icc p.1 q.1 ⊆ J) (hY : ∀ s, Gap.IsBest f D X s → (inside J s : ℝ) ≤ Y) :
    ∃ s', Gap.IsBest f D X s' ∧ (τ, below X τ) ∈ s' ∧ (∀ z : Knot, z.1 ∉ J → (z ∈ s ↔ z ∈ s')) ∧
      ∀ I : Set ℝ, I.OrdConnected → |(inside I s : ℝ) - inside I s'| ≤ Y := by
  have hpq : p.1 < q.1 := by linarith [hcut.1.1, hcut.1.2]
  obtain ⟨u, m, v, rfl⟩ := Gap.exists_split hs.1.chain hp hq hpq
  obtain ⟨m', k1, k2⟩ := Gap.best_with_cut hf hD hn hX hI hcut hs h1 h2 h3 h4
  obtain ⟨-, -, a1, -⟩ := Gap.places hs.1.chain
  obtain ⟨-, -, b1, -⟩ := Gap.places k2.1.chain
  have same (z : Knot) (hz : z.1 ≤ p.1 ∨ q.1 ≤ z.1) :
      z ∈ u ++ p :: (m ++ q :: v) ↔ z ∈ u ++ p :: (m' ++ q :: v) := by
    have c1 : z ∉ m := fun h => by have := a1 z h; rcases hz with hz | hz <;> linarith
    have c2 : z ∉ m' := fun h => by have := b1 z h; rcases hz with hz | hz <;> linarith
    simp only [List.mem_append, List.mem_cons, c1, c2]
  refine ⟨_, k2, by simp [k1], fun z hz => same z ?_, fun I hO => ?_⟩
  · by_contra! hc
    exact hz (hJ ⟨hc.1.le, hc.2.le⟩)
  · have e {w : List Knot} (hw : Gap.IsBest f D X (u ++ p :: (w ++ q :: v))) :
        inside I (u ++ p :: (w ++ q :: v)) = inside (I ∩ Iic p.1) (u ++ p :: (w ++ q :: v)) +
          (inside (I ∩ Ici p.1 ∩ Iic q.1) (u ++ p :: (w ++ q :: v)) +
          inside (I ∩ Ici p.1 ∩ Ici q.1) (u ++ p :: (w ++ q :: v))) := by
      rw [inside_split I _ hw.1.chain (z := p) (by simp),
        inside_split (I ∩ Ici p.1) _ hw.1.chain (z := q) (by simp)]
    have c1 := inside_congr (hO.inter ordConnected_Iic) hs.1.chain k2.1.chain
      fun z hz => same z (.inl hz.2)
    have c2 := inside_congr (I := I ∩ Ici p.1 ∩ Ici q.1) ((hO.inter ordConnected_Ici).inter ordConnected_Ici) hs.1.chain
      k2.1.chain fun z hz => same z (.inr hz.2)
    have mid (w : List Knot) (hw : Gap.IsBest f D X w) :
        (inside (I ∩ Ici p.1 ∩ Iic q.1) w : ℝ) ≤ Y :=
      (Nat.cast_le.2 (inside_mono (I := I ∩ Ici p.1 ∩ Iic q.1)
        (fun x hx => hJ ⟨hx.1.2, hx.2⟩) w)).trans (hY w hw)
    have d1 := mid _ hs
    have d2 := mid _ k2
    rw [e hs, e k2, c1, c2, abs_le]
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ)
      (inside (I ∩ Ici p.1 ∩ Iic q.1) (u ++ p :: (m ++ q :: v))), Nat.cast_nonneg (α := ℝ)
      (inside (I ∩ Ici p.1 ∩ Iic q.1) (u ++ p :: (m' ++ q :: v)))]

/-! ## Both stretches -/

/-- The part `[a',b']` of the zone `[a,b]` has a cut in `(p₀,q₀)` with a knot of each best histogram
on both sides, and the best histograms and parts have at most `Y` bins in it. -/
structure Held (f : ℝ → ℝ) (D : Set ℝ) {n : ℕ} (X : Fin n → ℝ) (a b a' b' p₀ q₀ Y : ℝ) : Prop where
  place : a ≤ a' ∧ a' ≤ p₀ ∧ q₀ ≤ b' ∧ b' ≤ b
  cut : ∃ τ, Gap.Cuts f D X a b p₀ q₀ τ
  left : ∀ s, Gap.IsBest f D X s → ∃ p ∈ s, a < p.1 ∧ a' ≤ p.1 ∧ p.1 < p₀
  right : ∀ s, Gap.IsBest f D X s → ∃ q ∈ s, q₀ < q.1 ∧ q.1 ≤ b' ∧ q.1 < b
  env : Envelops f X a' b' Y

/-- What is used of a sample. The numbers `a₃` and `b₃` are the inner ends of the two stretches. -/
structure Setting (f : ℝ → ℝ) (D : Set ℝ) {n : ℕ} (X : Fin n → ℝ) (a b a₃ b₃ Y₁ Y₂ : ℝ) : Prop where
  dens : Density f
  closed : IsClosed D
  size : 0 < n
  inj : Function.Injective X
  sub : Icc a b ⊆ D
  cont : ContinuousOn f (Icc a b)
  lt : a₃ ≤ b₃
  held₁ : ∃ p₀ q₀, Held f D X a b a a₃ p₀ q₀ Y₁
  held₂ : ∃ p₀ q₀, Held f D X a b b₃ b p₀ q₀ Y₂

variable {a₃ b₃ Y₁ Y₂ : ℝ}

/-- The problem between the two cuts. Best histograms and best parts on `[a,b]` have nearly as many
bins as a best part between the cuts, and each such part can take the place of theirs. -/
theorem between (h : Setting f D X a b a₃ b₃ Y₁ Y₂) : ∃ W : Set ℕ, W.Nonempty ∧ BddAbove W ∧
    (∀ s, Gap.IsBest f D X s → ∃ c ∈ W, (c : ℝ) ≤ inside (Icc a b) s + (Y₁ + Y₂) ∧
      (inside (Icc a b) s : ℝ) ≤ c + 2 * (Y₁ + Y₂) ∧ ∀ k ∈ W, ∃ s', Gap.IsBest f D X s' ∧
        |(inside univ s' : ℝ) + c - (inside univ s + k)| ≤ Y₁ + Y₂) ∧
    ∀ t, Rigid.IsBest f n (Gap.knots D X) (a, below X a) (b, below X b) t →
      ∃ c ∈ W, (c : ℝ) ≤ bins t ∧ (bins t : ℝ) ≤ c + (Y₁ + Y₂) ∧ ∀ k ∈ W, ∃ t',
        Rigid.IsBest f n (Gap.knots D X) (a, below X a) (b, below X b) t' ∧
          bins t' + c = bins t + k := by
  obtain ⟨hf, hD, hn, hX, hI, hc, l, ⟨p₁, q₁, ⟨-, a1, a2, a3⟩, ⟨τ₁, H1⟩, L1, R1, V1⟩,
    p₂, q₂, ⟨b1, b2, b3, -⟩, ⟨τ₂, H2⟩, L2, R2, V2⟩ := h
  obtain ⟨c1, c2⟩ := H1.1
  obtain ⟨c3, c4⟩ := H2.1
  have hab : a < b := by linarith
  have hτ : τ₁ < τ₂ := by linarith
  have d1 : a < τ₁ := by linarith
  have d2 : τ₂ < b := by linarith
  obtain ⟨F, hF, hFf⟩ := exists_ext hab hc
  have hFf' : ∀ x ∈ Icc τ₁ τ₂, f x = F x := fun x hx =>
    hFf x ⟨d1.le.trans hx.1, hx.2.trans d2.le⟩
  have hI1 : Icc a a₃ ⊆ D := (Icc_subset_Icc_right a3).trans hI
  have hI2 : Icc b₃ b ⊆ D := (Icc_subset_Icc_left b1).trans hI
  have hI3 : Icc τ₁ τ₂ ⊆ D := (Icc_subset_Icc d1.le d2.le).trans hI
  have hW := counts_nonempty hτ (hc.mono (Icc_subset_Icc d1.le d2.le)) hn (draw n X)
  refine ⟨winCounts f n τ₁ τ₂ (draw n X), hW.1, hW.2, fun s hs => ?_, fun t ht => ?_⟩
  · obtain ⟨p, hp, k1, -, k2⟩ := L1 s hs
    obtain ⟨q, hq, k3, k4, k5⟩ := R1 s hs
    obtain ⟨s₁, hs₁, m1, -, n1⟩ := exchange hf hD hn hX hI H1 hs hp hq k1.le k2 k3 k5
      (J := Icc a a₃) (Icc_subset_Icc k1.le k4) (V1.core D hI1)
    obtain ⟨p', hp', k1', k0', k2'⟩ := L2 s₁ hs₁
    obtain ⟨q', hq', k3', k4', k5'⟩ := R2 s₁ hs₁
    obtain ⟨s₂, hs₂, m2, o2, n2⟩ := exchange hf hD hn hX hI H2 hs₁ hp' hq' k1'.le k2' k3' k5'
      (J := Icc b₃ b) (Icc_subset_Icc k0' k4') (V2.core D hI2)
    have m3 := (o2 (τ₁, below X τ₁) fun h => by have := h.1; simp only at this; linarith).1 m1
    have near (I : Set ℝ) (hO : I.OrdConnected) : |(inside I s : ℝ) - inside I s₂| ≤ Y₁ + Y₂ := by
      have := abs_sub_le (inside I s : ℝ) (inside I s₁) (inside I s₂)
      linarith [n1 I hO, n2 I hO]
    obtain ⟨j1, j2⟩ := Rest.part_near hF hFf' hI3 hn hX hτ hs₂ m3 m2
    have e := inside_Icc hs₂.1.chain m3 (a := a) (b := b) d1.le (hτ.trans d2).le
    rw [inside_Icc hs₂.1.chain m2 (a := τ₁) (b := b) hτ.le d2.le] at e
    simp only at e
    have e' : (inside (Icc a b) s₂ : ℝ) = inside (Icc a τ₁) s₂ + (inside (Icc τ₁ τ₂) s₂ +
      inside (Icc τ₂ b) s₂) := by exact_mod_cast e
    have i1 : (inside (Icc a τ₁) s₂ : ℝ) ≤ Y₁ := (Nat.cast_le.2 (inside_mono
      (Icc_subset_Icc_right (by linarith)) s₂)).trans (V1.core D hI1 s₂ hs₂)
    have i2 : (inside (Icc τ₂ b) s₂ : ℝ) ≤ Y₂ := (Nat.cast_le.2 (inside_mono
      (Icc_subset_Icc_left (by linarith)) s₂)).trans (V2.core D hI2 s₂ hs₂)
    have i3 := abs_le.1 (near (Icc a b) ordConnected_Icc)
    have i4 : (0 : ℝ) ≤ inside (Icc a τ₁) s₂ := Nat.cast_nonneg _
    have i5 : (0 : ℝ) ≤ inside (Icc τ₂ b) s₂ := Nat.cast_nonneg _
    refine ⟨_, j1, by linarith, by linarith, fun k hk => ?_⟩
    obtain ⟨s', h1, h2⟩ := j2 k hk
    have h2' : (inside univ s' : ℝ) + inside (Icc τ₁ τ₂) s₂ = inside univ s₂ + k := by
      exact_mod_cast h2
    refine ⟨s', h1, ?_⟩
    rw [h2', add_sub_add_right_eq_sub, abs_sub_comm]
    exact near _ ordConnected_univ
  · have m1 := H1.2 a b le_rfl a1 (a2.trans a3) le_rfl t ht
    have m2 := H2.2 a b le_rfl (b1.trans b2) b3 le_rfl t ht
    have m0 := List.mem_of_head? ht.1.first
    have m4 := List.mem_of_getLast? ht.1.last
    obtain ⟨⟨r, hr, er⟩, j2⟩ := seg_part ht m1 m2 hτ
    obtain ⟨⟨r1, hr1, er1⟩, -⟩ := seg_part ht m0 m1 d1
    obtain ⟨⟨r2, hr2, er2⟩, -⟩ := seg_part ht m2 m4 d2
    have e : inside univ t = inside (Icc a b) t :=
      inside_split.inside_all fun x hx => ⟨fun _ => Rest.seg_places ht.1 x hx, fun _ => mem_univ _⟩
    rw [inside_Icc ht.1.chain m1 (a := a) (b := b) d1.le (hτ.trans d2).le,
      inside_Icc ht.1.chain m2 (a := τ₁) (b := b) hτ.le d2.le, inside_univ] at e
    simp only at e er er1 er2
    have i1 := V1.part D hI1 _ _ _ le_rfl (by simp only; linarith) hr1
    have i2 := V2.part D hI2 _ _ _ (by simp only; linarith) le_rfl hr2
    rw [contents_length, ← er1] at i1
    rw [contents_length, ← er2] at i2
    have i4 : (0 : ℝ) ≤ inside (Icc a τ₁) t := Nat.cast_nonneg _
    have i5 : (0 : ℝ) ≤ inside (Icc τ₂ b) t := Nat.cast_nonneg _
    refine ⟨inside (Icc τ₁ τ₂) t, (Rest.part_count hF hFf' hI3 hn hX hτ).2 ⟨r, hr, er.symm⟩,
      by rw [e]; push_cast; linarith, by rw [e]; push_cast; linarith,
      fun k hk => ?_⟩
    obtain ⟨r', hr', rfl⟩ := (Rest.part_count hF hFf' hI3 hn hX hτ).1 hk
    obtain ⟨t', h1, h2⟩ := j2 r' hr'
    exact ⟨t', h1, by simpa only [inside_univ] using h2⟩

/-- **The least count.** -/
theorem least_near (h : Setting f D X a b a₃ b₃ Y₁ Y₂) (hab : a < b) (hs : Gap.IsBest f D X s)
    (hc : (Gap.cells n s).length = least f D X) :
    |(inside (Icc a b) s : ℝ) - winLo f n a b (draw n X)| ≤ 3 * (Y₁ + Y₂) + 2 := by
  obtain ⟨W, hW, -, H, H'⟩ := between h
  obtain ⟨⟨t, ht, e⟩, hmin⟩ := (winParts f D a b n X h.dens hab h.sub h.cont h.size h.inj).1
  obtain ⟨c, c1, c2, c3, c4⟩ := H s hs
  obtain ⟨c', d1, d2, d3, d4⟩ := H' t ht
  have hk := Nat.sInf_mem hW
  have le (k) (hk : k ∈ W) : ((sInf W : ℕ) : ℝ) ≤ k := Nat.cast_le.2 (Nat.sInf_le hk)
  obtain ⟨s', h1, h2⟩ := c4 _ hk
  obtain ⟨t', h3, h4⟩ := d4 _ hk
  have h5 := hmin ⟨t', h3, rfl⟩
  simp only [contents_length] at e h5
  rw [← e] at h5 ⊢
  have h4' : (bins t' : ℝ) + c' = bins t + (sInf W : ℕ) := by exact_mod_cast h4
  have h6 : (inside univ s : ℝ) ≤ inside univ s' + 2 := by
    have := least_le (h1.mem_best h.dens)
    have := (Rest.cells_length n s).1
    have := (Rest.cells_length n s').2
    exact_mod_cast (by omega : inside univ s ≤ inside univ s' + 2)
  have := le c c1
  have := le c' d1
  have := abs_le.1 h2
  rw [abs_le]
  constructor <;> linarith

/-- **The greatest count.** -/
theorem greatest_near (h : Setting f D X a b a₃ b₃ Y₁ Y₂) (hab : a < b) (hs : Gap.IsBest f D X s)
    (hc : (Gap.cells n s).length = greatest f D X) :
    |(inside (Icc a b) s : ℝ) - winHi f n a b (draw n X)| ≤ 3 * (Y₁ + Y₂) + 2 := by
  obtain ⟨W, hW, hW', H, H'⟩ := between h
  obtain ⟨⟨t, ht, e⟩, hmax⟩ := (winParts f D a b n X h.dens hab h.sub h.cont h.size h.inj).2
  obtain ⟨c, c1, c2, c3, c4⟩ := H s hs
  obtain ⟨c', d1, d2, d3, d4⟩ := H' t ht
  have hk := Nat.sSup_mem hW hW'
  have le (k) (hk : k ∈ W) : (k : ℝ) ≤ (sSup W : ℕ) := Nat.cast_le.2 (le_csSup hW' hk)
  obtain ⟨s', h1, h2⟩ := c4 _ hk
  obtain ⟨t', h3, h4⟩ := d4 _ hk
  have h5 := hmax ⟨t', h3, rfl⟩
  simp only [contents_length] at e h5
  rw [← e] at h5 ⊢
  have h4' : (bins t' : ℝ) + c' = bins t + (sSup W : ℕ) := by exact_mod_cast h4
  have h6 : (inside univ s' : ℝ) ≤ inside univ s + 2 := by
    have := le_greatest (h1.mem_best h.dens)
    have := (Rest.cells_length n s).2
    have := (Rest.cells_length n s').1
    exact_mod_cast (by omega : inside univ s' ≤ inside univ s + 2)
  have := le c c1
  have := le c' d1
  have := abs_le.1 h2
  rw [abs_le]
  constructor <;> linarith

end TameBins.Zone
