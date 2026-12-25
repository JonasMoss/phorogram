module

public import TameBins.Defs
public import FreeCuts.Exists

/-!
# Best histograms: lists of knots

The contents of a histogram are positive numbers with sum `n`, so there are finitely many lists.
A histogram stays one with the same contents and the same loss if empty bins are added at its ends.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins
open FreeCuts (Knot below upto loss binLoss height)

variable {n : ℕ} {X : Fin n → ℝ} {f g : ℝ → ℝ} {D : Set ℝ} {s t : List Knot} {p q : Knot}

/-- The places increase and the counts do not decrease. -/
abbrev Steps (s : List Knot) : Prop := s.IsChain fun p q => p.1 < q.1 ∧ p.2 ≤ q.2

/-! ## Contents -/

/-- The contents depend on the counts only. -/
theorem contents_congr (h : s.map Prod.snd = t.map Prod.snd) : contents s = contents t := by
  induction s generalizing t with
  | nil => cases t with
    | nil => rfl
    | cons _ _ => simp at h
  | cons p s ih =>
    cases t with
    | nil => simp at h
    | cons p' t =>
      simp only [List.map_cons, List.cons.injEq] at h
      cases s with
      | nil => cases t with
        | nil => simp [contents]
        | cons _ _ => simp at h
      | cons q s => cases t with
        | nil => simp at h
        | cons q' t =>
          have h2 := h.2
          simp only [List.map_cons, List.cons.injEq] at h2
          rw [contents, contents, ih h.2, h.1, h2.1]

theorem contents_length (s : List Knot) : (contents s).length = FreeCuts.bins s := by
  induction s with
  | nil => rfl
  | cons p s ih => cases s with
    | nil => rfl
    | cons q s =>
      rw [contents, FreeCuts.bins, ← ih]
      split_ifs <;> simp [Nat.add_comm]

theorem contents_pos (s : List Knot) : ∀ k ∈ contents s, 0 < k := by
  induction s with
  | nil => simp [contents]
  | cons p s ih => cases s with
    | nil => simp [contents]
    | cons q s =>
      intro k hk
      rw [contents] at hk
      split_ifs at hk with h
      · rcases List.mem_cons.1 hk with rfl | hk
        · omega
        · exact ih k hk
      · exact ih k hk

theorem contents_sum (s : List Knot) (p : Knot) (h : Steps (p :: s)) :
    (contents (p :: s)).sum + p.2 = ((p :: s).getLast (by simp)).2 := by
  induction s generalizing p with
  | nil => simp [contents]
  | cons q s ih =>
    have h1 := (List.isChain_cons_cons.1 h).1.2
    have h2 := ih q (List.isChain_cons_cons.1 h).2
    rw [List.getLast_cons (by simp : q :: s ≠ []), ← h2, contents]
    split_ifs with h3
    · simp only [List.sum_cons]; omega
    · omega

/-- The possible contents: positive numbers with sum `n`. -/
def lists (n : ℕ) : Set (List ℕ) := {c | (∀ k ∈ c, 0 < k) ∧ c.sum = n}

theorem finite_lists (n : ℕ) : (lists n).Finite :=
  (Set.finite_range fun c : Composition n => c.blocks).subset fun c hc =>
    ⟨⟨c, fun h => hc.1 _ h, hc.2⟩, rfl⟩

theorem lists_length {c : List ℕ} (h : c ∈ lists n) : c.length ≤ n := by
  have := List.length_le_sum_of_one_le c fun k hk => h.1 k hk
  rwa [h.2] at this

theorem IsHist.exists_cons (h : IsHist D X s) : ∃ p t, s = p :: t ∧ p.2 = 0 ∧
    ((p :: t).getLast (by simp)).2 = n := by
  obtain ⟨p, hp, h0⟩ := h.first
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hp
  obtain ⟨q, hq, hn⟩ := h.last
  rw [List.getLast?_eq_some_getLast (by simp), Option.some_inj] at hq
  exact ⟨p, t, rfl, h0, by rw [hq, hn]⟩

theorem IsHist.contents_mem (h : IsHist D X s) : contents s ∈ lists n := by
  obtain ⟨p, t, rfl, h0, h1⟩ := h.exists_cons
  have := contents_sum t p h.chain
  exact ⟨contents_pos _, by omega⟩

theorem best_subset : best f D X ⊆ lists n := fun c hc => by
  obtain ⟨s, hs, rfl⟩ := hc 1 one_pos
  exact hs.1.contents_mem

theorem finite_best (f : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) : (best f D X).Finite :=
  (finite_lists n).subset best_subset

/-- A best histogram has at most `n` occupied bins. -/
theorem best_length {c : List ℕ} (h : c ∈ best f D X) : c.length ≤ n := lists_length (best_subset h)

theorem bddAbove_best (f : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) :
    BddAbove (List.length '' best f D X) :=
  ⟨n, by rintro _ ⟨c, hc, rfl⟩; exact best_length hc⟩

theorem least_le {c : List ℕ} (h : c ∈ best f D X) : least f D X ≤ c.length :=
  Nat.sInf_le ⟨c, h, rfl⟩

theorem le_greatest {c : List ℕ} (h : c ∈ best f D X) : c.length ≤ greatest f D X :=
  le_csSup (bddAbove_best f D X) ⟨c, h, rfl⟩

theorem exists_least (h : (best f D X).Nonempty) : ∃ c ∈ best f D X, c.length = least f D X :=
  Nat.sInf_mem (h.image _)

theorem exists_greatest (h : (best f D X).Nonempty) :
    ∃ c ∈ best f D X, c.length = greatest f D X :=
  Nat.sSup_mem (h.image _) (bddAbove_best f D X)

/-! ## Loss -/

theorem loss_zero (f : ℝ → ℝ) (s : List Knot) : loss f 0 s = 0 := by
  induction s with
  | nil => rfl
  | cons p s ih => cases s with
    | nil => rfl
    | cons q s => rw [loss, ih]; simp [binLoss, height]

/-- The loss depends only on the values of `f` between the first and the last knot. -/
theorem loss_congr (hD : D.OrdConnected) (h : ∀ x ∈ D, f x = g x) (hs : Steps s)
    (hp : ∀ p ∈ s, p.1 ∈ D) : loss f n s = loss g n s := by
  induction s with
  | nil => rfl
  | cons p s ih => cases s with
    | nil => rfl
    | cons q s =>
      have h1 := List.isChain_cons_cons.1 hs
      rw [loss, loss, ih h1.2 fun a ha => hp a (List.mem_cons_of_mem _ ha)]
      have : ∫ x in p.1..q.1, f x = ∫ x in p.1..q.1, g x :=
        intervalIntegral.integral_congr fun x hx => h x (by
          rw [uIcc_of_le h1.1.1.le] at hx
          exact hD.out (hp p (by simp)) (hp q (by simp)) hx)
      rw [binLoss, binLoss, this]

theorem best_congr (hD : D.OrdConnected) (h : ∀ x ∈ D, f x = g x) :
    best f D X = best g D X := by
  have e (s) (hs : IsHist D X s) : loss f n s = loss g n s :=
    loss_congr hD h hs.chain hs.place
  have e2 (ε s) : Near f D X ε s ↔ Near g D X ε s := by
    refine and_congr_right fun hs => forall₂_congr fun s' hs' => ?_
    rw [e s hs, e s' hs']
  simp only [best, e2]

/-! ## Two ways to describe the same histograms -/

/-- Two families of histograms with the same contents and the same losses, up to a constant and up
to any `ε > 0`, have the same contents arbitrarily close to the least loss. -/
theorem near_transfer {α β γ : Type*} {A : α → Prop} {B : β → Prop} {a : α → ℝ} {b : β → ℝ}
    {k : α → γ} {l : β → γ} (c : ℝ)
    (h1 : ∀ x, A x → ∀ ε : ℝ, 0 < ε → ∃ y, B y ∧ l y = k x ∧ b y ≤ a x + c + ε)
    (h2 : ∀ y, B y → ∀ ε : ℝ, 0 < ε → ∃ x, A x ∧ k x = l y ∧ a x + c ≤ b y + ε) (m : γ) :
    (∀ ε : ℝ, 0 < ε → ∃ x, (A x ∧ ∀ x', A x' → a x ≤ a x' + ε) ∧ k x = m) ↔
      ∀ ε : ℝ, 0 < ε → ∃ y, (B y ∧ ∀ y', B y' → b y ≤ b y' + ε) ∧ l y = m := by
  constructor
  · intro h ε hε
    obtain ⟨x, ⟨hx, hn⟩, rfl⟩ := h (ε / 3) (by positivity)
    obtain ⟨y, hy, hl, hb⟩ := h1 x hx (ε / 3) (by positivity)
    refine ⟨y, ⟨hy, fun y' hy' => ?_⟩, hl⟩
    obtain ⟨x', hx', -, ha⟩ := h2 y' hy' (ε / 3) (by positivity)
    linarith [hn x' hx']
  · intro h ε hε
    obtain ⟨y, ⟨hy, hn⟩, rfl⟩ := h (ε / 3) (by positivity)
    obtain ⟨x, hx, hl, hb⟩ := h2 y hy (ε / 3) (by positivity)
    refine ⟨x, ⟨hx, fun x' hx' => ?_⟩, hl⟩
    obtain ⟨y', hy', -, ha⟩ := h1 x' hx' (ε / 3) (by positivity)
    linarith [hn y' hy']

/-! ## Empty bins at the ends -/

/-- Add an empty bin on the left. -/
theorem IsHist.cons (h : IsHist D X (p :: s)) {a : ℝ} (ha : a ∈ D) (hap : a < p.1) :
    IsHist D X ((a, 0) :: p :: s) ∧ loss f n ((a, 0) :: p :: s) = loss f n (p :: s) ∧
      contents ((a, 0) :: p :: s) = contents (p :: s) := by
  have h0 : p.2 = 0 := by obtain ⟨p', hp', h0⟩ := h.first; simp at hp'; rw [hp', h0]
  refine ⟨⟨List.isChain_cons_cons.2 ⟨⟨hap, Nat.zero_le _⟩, h.chain⟩, ⟨_, rfl, rfl⟩,
    by simpa using h.last, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    exacts [ha, h.place z hz]
  · intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · refine ⟨?_, Nat.zero_le _⟩
      have := FreeCuts.below_mono X hap.le
      have := (h.count p (by simp)).1
      simp only; omega
    · exact h.count z hz
  · rw [loss, FreeCuts.binLoss_empty h0.symm, zero_add]
  · rw [contents]; simp [h0]

theorem contents_snoc (s : List Knot) (h : s.getLast? = some q) (b : ℝ) :
    contents (s ++ [(b, q.2)]) = contents s ∧ loss f n (s ++ [(b, q.2)]) = loss f n s := by
  induction s with
  | nil => simp at h
  | cons p s ih => cases s with
    | nil =>
      have : p = q := by simpa using h
      subst this
      simp [contents, loss, FreeCuts.binLoss_empty (p := p) (q := (b, p.2)) rfl]
    | cons r s =>
      obtain ⟨h1, h2⟩ := ih (by simpa using h)
      simp only [List.cons_append] at h1 h2 ⊢
      rw [contents, loss, h1, h2, contents, loss]
      exact ⟨rfl, rfl⟩

/-- Add an empty bin on the right. -/
theorem IsHist.snoc (h : IsHist D X s) (hq : s.getLast? = some q) {b : ℝ} (hb : b ∈ D)
    (hqb : q.1 < b) :
    IsHist D X (s ++ [(b, n)]) ∧ loss f n (s ++ [(b, n)]) = loss f n s ∧
      contents (s ++ [(b, n)]) = contents s := by
  have hn : q.2 = n := by obtain ⟨q', hq', hn⟩ := h.last; rw [hq] at hq'; simp at hq'; rw [hq', hn]
  have hs := contents_snoc (f := f) (n := n) s hq b
  rw [hn] at hs
  refine ⟨⟨?_, ?_, ⟨(b, n), by simp, rfl⟩, ?_, ?_⟩, hs.2, hs.1⟩
  · refine List.isChain_append.2 ⟨h.chain, by simp, ?_⟩
    intro x hx y hy
    rw [hq] at hx
    simp at hx hy
    subst hx; subst hy
    exact ⟨hqb, hn.le⟩
  · obtain ⟨p, hp, h0⟩ := h.first
    exact ⟨p, by rw [List.head?_append, hp]; rfl, h0⟩
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact h.place z hz
    · simp at hz; subst hz; exact hb
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact h.count z hz
    · simp at hz; subst hz
      have h1 := (h.count q (List.mem_of_getLast? hq)).2
      have h2 := FreeCuts.upto_le_below X hqb
      have h3 := FreeCuts.below_le_upto X b
      have h4 := FreeCuts.upto_le X b
      simp only; omega

/-- One may assume that given places to the left and right of all knots are knots. -/
theorem IsHist.pad (h : IsHist D X s) {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D)
    (hD : ∀ x ∈ D, a ≤ x ∧ x ≤ b) :
    ∃ s', IsHist D X s' ∧ s'.head? = some (a, 0) ∧ s'.getLast? = some (b, n) ∧
      loss f n s' = loss f n s ∧ contents s' = contents s ∧
      ∀ z ∈ s', z ∈ s ∨ z = (a, 0) ∨ z = (b, n) := by
  obtain ⟨t, ht, h1, h2, h3, h4⟩ : ∃ t, IsHist D X t ∧ t.head? = some (a, 0) ∧
      loss f n t = loss f n s ∧ contents t = contents s ∧ ∀ z ∈ t, z ∈ s ∨ z = (a, 0) := by
    obtain ⟨p, t, rfl, h0, -⟩ := h.exists_cons
    rcases (hD p.1 (h.place p (by simp))).1.eq_or_lt with e | e
    · exact ⟨_, h, by simp [e, ← h0], rfl, rfl, fun z hz => .inl hz⟩
    · obtain ⟨k1, k2, k3⟩ := h.cons (f := f) ha e
      exact ⟨_, k1, rfl, k2, k3, fun z hz => (List.mem_cons.1 hz).symm⟩
  obtain ⟨q, hq, hn⟩ := ht.last
  rcases (hD q.1 (ht.place q (List.mem_of_getLast? hq))).2.eq_or_lt with e | e
  · exact ⟨t, ht, h1, by rw [hq, ← e, ← hn], h2, h3, fun z hz => (h4 z hz).imp_right .inl⟩
  · obtain ⟨k1, k2, k3⟩ := ht.snoc (f := f) hq hb e
    refine ⟨_, k1, by rw [List.head?_append, h1]; rfl, by simp, k2.trans h2, k3.trans h3, ?_⟩
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact (h4 z hz).imp_right .inl
    · exact .inr (.inr (by simpa using hz))

/-! ## The set of counts -/

/-- There are finitely many lists of contents. So a property of the contents that occurs arbitrarily
close to the least loss holds for some best contents. -/
theorem exists_best {P : List ℕ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∃ s, Near f D X ε s ∧ P (contents s)) : ∃ c ∈ best f D X, P c := by
  by_contra! hc
  have h1 : ∀ c ∈ lists n, ∀ᶠ ε : ℝ in 𝓝[>] 0, P c → ∀ s, Near f D X ε s → contents s ≠ c := by
    intro c _
    by_cases hl : P c
    · have : c ∉ best f D X := fun h => hc c h hl
      simp only [best, mem_ofPred_eq] at this
      push Not at this
      obtain ⟨ε, hε, h⟩ := this
      filter_upwards [Ioo_mem_nhdsGT hε] with ε' hε' _ s hs
      exact h s ⟨hs.1, fun s' h' => (hs.2 s' h').trans (by linarith [hε'.2])⟩
    · exact .of_forall fun _ h => (hl h).elim
  obtain ⟨ε, h2, hε⟩ := (((finite_lists n).eventually_all.2 h1).and self_mem_nhdsWithin).exists
  obtain ⟨s, h3, h4⟩ := h ε hε
  exact h2 _ h3.1.contents_mem h4 s h3 rfl

/-- A number is the length of best contents if it occurs arbitrarily close to the least loss. -/
theorem mem_lengths {m : ℕ} : m ∈ List.length '' best f D X ↔
    ∀ ε : ℝ, 0 < ε → ∃ s, Near f D X ε s ∧ (contents s).length = m := by
  refine ⟨?_, fun h => exists_best (P := fun c => c.length = m) h⟩
  rintro ⟨c, hc, rfl⟩ ε hε
  obtain ⟨s, hs, rfl⟩ := hc ε hε
  exact ⟨s, hs, rfl⟩

end TameBins
