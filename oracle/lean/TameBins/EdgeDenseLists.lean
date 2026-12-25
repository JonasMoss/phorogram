module

public import TameBins.EdgeSparseCost
public import TameBins.ZoneCompCount
public import TameBins.ZoneWin
public import TameBins.RestFlat
import Mathlib.Tactic

/-!
# Dense cells: lists of knots

`hits`: a best list over a stretch has a knot in it, if the cut at one place `z` in the stretch makes
each bin over it cheaper. `swap_left` and `swap_right`: two best lists with the same knot `z` can
exchange their parts on one side of `z`. `compare`: the counts of the window `[c,d]` and of the smaller
window `[a,b]` are close, if best lists can take common knots near `a` and `b` (`Site`).
-/

open Set
noncomputable section
@[expose] public section
namespace TameBins.Edge.Dense
open FreeCuts (Knot below upto)
open Rest (inside inside_univ inside_mono inside_filter steps_iff)

variable {V : ℝ → ℝ} {I : Set ℝ} {m : ℕ} {X : Fin m → ℝ} {p p' q z y : Knot} {e e' : Option Knot}
  {s t u v : List Knot} {a b c d α β M : ℝ} {k : ℕ} {good : Prop}

/-! ## A knot in a stretch -/

theorem length_eq (s : List Knot) : (contents s).length = inside univ s := by
  rw [contents_length, inside_univ]

/-- One more knot does not make a best list better. -/
theorem no_gain (h : Opt V I X p e (u ++ y :: q :: v)) (hz : z ∈ Gap.knots I X) (h1 : y.1 < z.1)
    (h2 : z.1 < q.1) : price V y q ≤ price V y z + price V z q := by
  have k := h.1.tail
  have hc := List.isChain_cons_cons.1 k.chain
  have hy := k.mem y (by simp)
  have hq := k.mem q (by simp)
  have := h.tail (t' := z :: q :: v) ⟨List.isChain_cons_cons.2 ⟨⟨h1, Gap.knots_mono I X y hy z hz h1⟩,
    List.isChain_cons_cons.2 ⟨⟨h2, Gap.knots_mono I X z hz q hq h2⟩, hc.2⟩⟩, rfl,
    fun r hr => by simpa [List.getLast?_cons_cons] using k.last r hr, fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hy
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hz
      · exact k.mem x (List.mem_cons_of_mem _ hx)⟩
  simp only [total] at this
  linarith

/-- One more knot at the end does not make a best list better. -/
theorem no_end (h : Opt V I X p none (u ++ [y])) (hz : z ∈ Gap.knots I X) (h1 : y.1 < z.1) :
    0 ≤ price V y z := by
  have hy := h.1.mem y (by simp)
  have := h.tail (t' := [z]) ⟨List.isChain_cons_cons.2 ⟨⟨h1, Gap.knots_mono I X y hy z hz h1⟩,
    List.isChain_singleton _⟩, rfl, fun r hr => by simp at hr, fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hy
      · rwa [List.mem_singleton.1 hx]⟩
  simpa only [total, add_zero] using this

/-- **A knot in each stretch.** -/
theorem hits (h : Opt V I X p e s) (hz : z ∈ Gap.knots I X) (h1 : α < z.1) (h2 : z.1 < β)
    (gain : ∀ y ∈ Gap.knots I X, ∀ q ∈ Gap.knots I X, y.1 ≤ α → β ≤ q.1 →
      price V y z + price V z q < price V y q)
    (last : ∀ y ∈ Gap.knots I X, y.1 ≤ α → price V y z < 0) (hp : p.1 ≤ α)
    (he : ∀ q ∈ e, β ≤ q.1) : ∃ x ∈ s, x.1 ∈ Ioo α β := by
  by_contra! hc
  obtain ⟨u, v, rfl, hu, hv⟩ := split_at α s h.1.chain
  rcases List.eq_nil_or_concat u with rfl | ⟨u, y, rfl⟩
  · have := h.1.first
    exact (hv p (List.mem_of_mem_head? this)).not_ge hp
  rw [List.concat_eq_append] at hu hc h
  rw [List.append_assoc, List.singleton_append] at h
  have hy := h.1.mem y (by simp)
  have hyα := hu y (by simp)
  cases v with
  | nil =>
    cases e with
    | none => exact (no_end h hz (hyα.trans_lt h1)).not_gt (last y hy hyα)
    | some q =>
      have := h.1.last q rfl
      rw [List.getLast?_concat, Option.some.injEq] at this
      subst this
      linarith [he y rfl]
  | cons q v =>
    have hq := hv q (by simp)
    have hqβ : β ≤ q.1 := by
      by_contra! k
      exact hc q (by simp) ⟨hq, k⟩
    exact (no_gain h hz (hyα.trans_lt h1) (h2.trans_le hqβ)).not_gt
      (gain y hy q (h.1.mem q (by simp)) hyα hqβ)

/-! ## Exchange at a common knot -/

theorem replace (h : IsPart I X p e (u ++ z :: t)) (h' : IsPart I X z e' (z :: v)) :
    IsPart I X p e' (u ++ z :: v) := by
  refine ⟨List.isChain_split.2 ⟨(List.isChain_split.1 h.chain).1, h'.chain⟩, ?_, fun q hq => ?_,
    fun x hx => ?_⟩
  · have := h.first; cases u <;> simpa using this
  · have := h'.last q hq
    rwa [List.getLast?_append_cons]
  · rcases List.mem_append.1 hx with hx | hx
    · exact h.mem x (by simp [hx])
    · exact h'.mem x hx

theorem inside_two (h : Steps (u ++ z :: v)) :
    inside univ (u ++ z :: v) = inside univ (u ++ [z]) + inside univ (z :: v) ∧
    inside (Iic z.1) (u ++ z :: v) = inside univ (u ++ [z]) ∧
    inside (Ici z.1) (u ++ z :: v) = inside univ (z :: v) := by
  classical
  have h3 := List.pairwise_append.1 (steps_iff.1 h)
  have hu : ∀ x ∈ u, x.1 < z.1 := fun x hx => (h3.2.2 x hx z (by simp)).1
  have hv : ∀ x ∈ v, z.1 < x.1 := fun x hx => ((List.pairwise_cons.1 h3.2.1).1 x hx).1
  refine ⟨?_, ?_, ?_⟩
  · simp only [inside_univ]; exact FreeCuts.bins_append _ _ _
  · rw [inside_filter ordConnected_Iic _ h]
    congr 1
    have e1 : u.filter (fun x => decide (x.1 ∈ Iic z.1)) = u :=
      List.filter_eq_self.2 fun x hx => by simp [(hu x hx).le]
    have e2 : v.filter (fun x => decide (x.1 ∈ Iic z.1)) = [] :=
      List.filter_eq_nil_iff.2 fun x hx => by simp [hv x hx]
    rw [List.filter_append, List.filter_cons, e1, e2]; simp
  · rw [inside_filter ordConnected_Ici _ h]
    congr 1
    have e1 : u.filter (fun x => decide (x.1 ∈ Ici z.1)) = [] :=
      List.filter_eq_nil_iff.2 fun x hx => by simp [hu x hx]
    have e2 : v.filter (fun x => decide (x.1 ∈ Ici z.1)) = v :=
      List.filter_eq_self.2 fun x hx => by simp [(hv x hx).le]
    rw [List.filter_append, List.filter_cons, e1, e2]; simp

/-- The part of `s` to the right of `z`, with the part of `t` to the left of it. -/
theorem swap_left (hs : Opt V I X p e s) (ht : Opt V I X p' e t) (h1 : z ∈ s) (h2 : z ∈ t) :
    ∃ r, Opt V I X p' e r ∧
      inside univ r + inside (Iic z.1) s = inside univ s + inside (Iic z.1) t := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem h1
  obtain ⟨u', v', rfl⟩ := List.append_of_mem h2
  have hr := replace ht.1 hs.1.tail
  refine ⟨_, ⟨hr, fun s' hs' => le_trans ?_ (ht.2 s' hs')⟩, ?_⟩
  · rw [total_append, total_append V z v']
    linarith [hs.tail ht.1.tail]
  · rw [(inside_two hr.chain).1, (inside_two hs.1.chain).1, (inside_two hs.1.chain).2.1,
      (inside_two ht.1.chain).2.1]
    ring

/-- The part of `s` to the left of `z`, with the part of `t` to the right of it. -/
theorem swap_right (hs : Opt V I X p e s) (ht : Opt V I X p e' t) (h1 : z ∈ s) (h2 : z ∈ t) :
    ∃ r, Opt V I X p e' r ∧
      inside univ r + inside (Ici z.1) s = inside univ s + inside (Ici z.1) t := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem h1
  obtain ⟨u', v', rfl⟩ := List.append_of_mem h2
  have hr := replace hs.1 ht.1.tail
  refine ⟨_, ⟨hr, fun s' hs' => le_trans ?_ (ht.2 s' hs')⟩, ?_⟩
  · have := hs.2 _ (replace ht.1 hs.1.tail)
    rw [total_append, total_append V z v] at this
    rw [total_append, total_append V z v']
    linarith
  · rw [(inside_two hr.chain).1, (inside_two hs.1.chain).1, (inside_two hs.1.chain).2.2,
      (inside_two ht.1.chain).2.2]
    ring

/-! ## Parts of an interval -/

/-- Two intervals side by side: at most one bin goes over the common end. -/
theorem inside_cover (h : Steps s) (h1 : a ≤ b) (h2 : b ≤ c) :
    inside (Icc a c) s ≤ inside (Icc a b) s + inside (Icc b c) s + 1 := by
  classical
  have hs : Steps (s.filter fun x => x.1 ∈ Icc a c) := steps_iff.2 ((steps_iff.1 h).filter _)
  have key := Rest.inside_le_sum (I := fun i : Bool => if i then Icc a b else Icc b c) {b} _ hs
    fun p hp q hq hpq _ hz => by
      simp only [List.mem_filter, decide_eq_true_eq] at hp hq
      have hz := hz b (by simp)
      rcases le_or_gt q.1 b with k | k
      · exact ⟨true, ⟨hp.2.1, hpq.le.trans k⟩, hq.2.1, k⟩
      · have k2 : b ≤ p.1 := by by_contra! k3; exact hz ⟨k3, k⟩
        exact ⟨false, ⟨k2, hp.2.2⟩, k2.trans hpq.le, hq.2.2⟩
  rw [← inside_filter ordConnected_Icc _ h] at key
  have sub {J : Set ℝ} (hJ : J.OrdConnected) (hJ' : J ⊆ Icc a c) :
      inside J (s.filter fun x => x.1 ∈ Icc a c) = inside J s := by
    rw [inside_filter hJ _ hs, inside_filter hJ _ h, List.filter_filter]
    congr 1
    exact List.filter_congr fun x _ => by
      by_cases hx : x.1 ∈ J
      · simp [hx, hJ' hx, -mem_Icc]
      · simp [hx]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at key
  rw [sub ordConnected_Icc (Icc_subset_Icc_right h2),
    sub ordConnected_Icc (Icc_subset_Icc_left h1)] at key
  exact key.trans (Nat.add_le_add_left ((Finset.card_filter_le _ _).trans
    (Finset.card_singleton _).le) _)

theorem part_ge (h : IsPart I X p e s) : ∀ x ∈ s, p.1 ≤ x.1 := fun x hx => by
  obtain ⟨r, rfl⟩ : ∃ r, s = p :: r := by
    have := h.first
    cases s with
    | nil => simp at this
    | cons y r => simp only [List.head?_cons, Option.some.injEq] at this; exact ⟨r, by rw [this]⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact le_rfl
  · exact ((List.pairwise_cons.1 (steps_iff.1 h.chain)).1 x hx).1.le

theorem part_le (h : IsPart I X p (some q) s) : ∀ x ∈ s, x.1 ≤ q.1 := fun x hx => by
  obtain ⟨r, rfl⟩ := List.getLast?_eq_some_iff.1 (h.last q rfl)
  rcases List.mem_append.1 hx with hx | hx
  · exact ((List.pairwise_append.1 (steps_iff.1 h.chain)).2.2 x hx q (by simp)).1.le
  · rw [List.mem_singleton.1 hx]

theorem left_Icc (h : IsPart I X p e s) (hp : a ≤ p.1) : inside (Iic b) s = inside (Icc a b) s :=
  Rest.inside_same s fun x hx =>
    ⟨fun k => ⟨hp.trans (part_ge h x hx), k⟩, fun k => k.2⟩

theorem right_Icc (h : IsPart I X p (some q) s) (hq : q.1 ≤ b) :
    inside (Ici a) s = inside (Icc a b) s :=
  Rest.inside_same s fun x hx =>
    ⟨fun k => ⟨k, (part_le h x hx).trans hq⟩, fun k => k.1⟩

theorem all_Icc (h : IsPart I X p (some q) s) (hp : a ≤ p.1) (hq : q.1 ≤ b) :
    inside univ s = inside (Icc a b) s :=
  Rest.inside_same s fun x hx =>
    ⟨fun _ => ⟨hp.trans (part_ge h x hx), (part_le h x hx).trans hq⟩, fun _ => mem_univ _⟩

/-! ## Two windows -/

/-- What `Site` says for a larger interval: outside of `[a,b]` there are at most `N` bins. -/
theorem site_wide (h : Site V I X a b good M) (hab : a ≤ b) (hca : c ≤ a) (hbd : b ≤ d) {N : ℝ}
    (hN : ∀ p e s, Opt V I X p e s → (inside (Icc c a) s : ℝ) + inside (Icc b d) s ≤ N) :
    (good → ∃ z ∈ Gap.knots I X, ∃ z' ∈ Gap.knots I X, z.1 ∈ Ioo a b ∧ z'.1 ∈ Ioo a b ∧
      (∀ (p : Knot) (e : Option Knot), p.1 ≤ a → (∀ q ∈ e, b ≤ q.1) → (e = none → ¬ BddAbove I) →
        Passes V I X p e z M ∧ Passes V I X p e z' M) ∧
      ∀ p e s, Opt V I X p e s → (inside (Icc c z.1) s : ℝ) ≤ M + N + 2 ∧
        (inside (Icc z'.1 d) s : ℝ) ≤ M + N + 2) ∧
    (¬ good → ∀ p e s, Opt V I X p e s → (inside (Icc c d) s : ℝ) ≤ M + N + 2) := by
  refine ⟨fun hg => ?_, fun hg p e s hs => ?_⟩
  · obtain ⟨z, hz, z', hz', h1, h2, h3, h4⟩ := h.shared hg
    refine ⟨z, hz, z', hz', h1, h2, h3, fun p e s hs => ?_⟩
    obtain ⟨k1, k2⟩ := h4 p e s hs
    have k3 : (inside (Icc c z.1) s : ℝ) ≤ inside (Icc c a) s + inside (Icc a z.1) s + 1 := by
      exact_mod_cast inside_cover hs.1.chain hca h1.1.le
    have k4 : (inside (Icc z'.1 d) s : ℝ) ≤ inside (Icc z'.1 b) s + inside (Icc b d) s + 1 := by
      exact_mod_cast inside_cover hs.1.chain h2.2.le hbd
    have := hN p e s hs
    have : (0 : ℝ) ≤ inside (Icc c a) s := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ inside (Icc b d) s := Nat.cast_nonneg _
    constructor <;> linarith
  · have k1 := h.all hg p e s hs
    have k2 : (inside (Icc c d) s : ℝ) ≤ inside (Icc c a) s + inside (Icc a d) s + 1 := by
      exact_mod_cast inside_cover hs.1.chain hca (hab.trans hbd)
    have k3 : (inside (Icc a d) s : ℝ) ≤ inside (Icc a b) s + inside (Icc b d) s + 1 := by
      exact_mod_cast inside_cover hs.1.chain hab hbd
    linarith [hN p e s hs]

theorem Passes.mono {M' : ℝ} (h : Passes V I X p e z M) (hM : M ≤ M') : Passes V I X p e z M' :=
  fun s hs => (h s hs).imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans hM⟩

/-- **The site for a larger interval.** -/
theorem site_grow (h : Site V I X a b good M) (hab : a ≤ b) (hca : c ≤ a) (hbd : b ≤ d) {N : ℝ}
    (h0 : 0 ≤ N) (hN : ∀ p e s, Opt V I X p e s →
      (inside (Icc c a) s : ℝ) + inside (Icc b d) s ≤ N) : Site V I X c d good (M + N + 2) := by
  obtain ⟨h1, h2⟩ := site_wide h hab hca hbd hN
  refine ⟨fun hg => ?_, h2⟩
  obtain ⟨z, hz, z', hz', a1, a2, a3, a4⟩ := h1 hg
  have hI : Ioo a b ⊆ Ioo c d := Ioo_subset_Ioo hca hbd
  refine ⟨z, hz, z', hz', hI a1, hI a2, fun p e hp he hn => ?_, a4⟩
  obtain ⟨b1, b2⟩ := a3 p e (hp.trans hca) (fun q hq => hbd.trans (he q hq)) hn
  exact ⟨Passes.mono b1 (by linarith), Passes.mono b2 (by linarith)⟩

/-- Each number in `S` has one in `T` at a distance of at most `D`. -/
def Around (S T : Set ℕ) (D : ℝ) : Prop := ∀ k ∈ S, ∃ l ∈ T, |(k : ℝ) - l| ≤ D

theorem swap_counts {M' : ℝ} {J : Set ℝ} (hp : Passes V I X p e z M) (hp' : Passes V I X p' e' z M)
    (hne : (counts V I X p' e').Nonempty) (hJ : ∀ s, Opt V I X p e s ∨ Opt V I X p' e' s →
      (inside J s : ℝ) ≤ M')
    (hswap : ∀ s t, Opt V I X p e s → Opt V I X p' e' t → z ∈ s → z ∈ t → ∃ r, Opt V I X p' e' r ∧
      inside univ r + inside J s = inside univ s + inside J t) :
    Around (counts V I X p e) (counts V I X p' e') (M + M') := by
  rintro k ⟨s, hs, rfl⟩
  obtain ⟨-, t, ht, -⟩ := hne
  obtain ⟨s₁, hs₁, h1, h2⟩ := hp s hs
  obtain ⟨t₁, ht₁, h3, -⟩ := hp' t ht
  obtain ⟨r, hr, h4⟩ := hswap s₁ t₁ hs₁ ht₁ h1 h3
  refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
  rw [length_eq, length_eq] at *
  have h4 : (inside univ r : ℝ) + inside J s₁ = inside univ s₁ + inside J t₁ := by exact_mod_cast h4
  have h5 := hJ s₁ (.inl hs₁)
  have h6 := hJ t₁ (.inr ht₁)
  have : (0 : ℝ) ≤ inside J s₁ := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ inside J t₁ := Nat.cast_nonneg _
  rw [abs_le] at h2 ⊢
  constructor <;> linarith

/-- **Two windows.** Both ends of the windows lie outside of `[a,b]`, but in `[c,d]`. -/
theorem compare (h : Site V I X a b good M) (hab : a ≤ b) (hca : c ≤ a) (hbd : b ≤ d) {N : ℝ}
    (hM : 0 ≤ M) (h0 : 0 ≤ N)
    (hN : ∀ p e s, Opt V I X p e s → (inside (Icc c a) s : ℝ) + inside (Icc b d) s ≤ N)
    {q q' : Knot} (hp : p.1 ∈ Icc c a) (hp' : p'.1 ∈ Icc c a) (hq : q.1 ∈ Icc b d)
    (hq' : q'.1 ∈ Icc b d) (n1 : (counts V I X p' (some q)).Nonempty)
    (n2 : (counts V I X p' (some q')).Nonempty) :
    Around (counts V I X p (some q)) (counts V I X p' (some q')) (4 * (M + N + 2)) := by
  obtain ⟨h1, h2⟩ := site_wide h hab hca hbd hN
  by_cases hg : good
  · obtain ⟨z, -, z', -, a1, a2, a3, a4⟩ := h1 hg
    have pass {p q : Knot} (hp : p.1 ∈ Icc c a) (hq : q.1 ∈ Icc b d) :=
      a3 p (some q) hp.2 (fun r hr => by cases hr; exact hq.1) (by simp)
    have k1 := swap_counts (M' := M + N + 2) (J := Iic z.1) (pass hp hq).1 (pass hp' hq).1 n1
      (fun s hs => by
        rcases hs with hs | hs
        · rw [left_Icc hs.1 hp.1]; exact (a4 _ _ s hs).1
        · rw [left_Icc hs.1 hp'.1]; exact (a4 _ _ s hs).1)
      fun s t hs ht => swap_left hs ht
    have k2 := swap_counts (M' := M + N + 2) (J := Ici z'.1) (pass hp' hq).2 (pass hp' hq').2 n2
      (fun s hs => by
        rcases hs with hs | hs
        · rw [right_Icc hs.1 hq.2]; exact (a4 _ _ s hs).2
        · rw [right_Icc hs.1 hq'.2]; exact (a4 _ _ s hs).2)
      fun s t hs ht => swap_right hs ht
    intro k hk
    obtain ⟨l, hl, b1⟩ := k1 k hk
    obtain ⟨r, hr, b2⟩ := k2 l hl
    refine ⟨r, hr, (abs_sub_le _ (l : ℝ) _).trans ?_⟩
    linarith
  · rintro k ⟨s, hs, rfl⟩
    obtain ⟨-, t, ht, rfl⟩ := n2
    refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩
    have b1 := h2 hg _ _ s hs
    have b2 := h2 hg _ _ t ht
    rw [length_eq, length_eq, all_Icc hs.1 hp.1 hq.2, all_Icc ht.1 hp'.1 hq'.2]
    have : (0 : ℝ) ≤ inside (Icc c d) s := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ inside (Icc c d) t := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith

/-- The least and the greatest numbers of two such sets. -/
theorem Around.ends {S T : Set ℕ} {D : ℝ} (h : Around S T D) (h' : Around T S D) (hS : S.Nonempty)
    (hT : T.Nonempty) (bS : BddAbove S) (bT : BddAbove T) :
    |((sInf S : ℕ) : ℝ) - (sInf T : ℕ)| ≤ D ∧ |((sSup S : ℕ) : ℝ) - (sSup T : ℕ)| ≤ D := by
  obtain ⟨a, ha, h1⟩ := h _ (Nat.sInf_mem hS)
  obtain ⟨b, hb, h2⟩ := h' _ (Nat.sInf_mem hT)
  obtain ⟨c, hc, h3⟩ := h _ (Nat.sSup_mem hS bS)
  obtain ⟨d, hd, h4⟩ := h' _ (Nat.sSup_mem hT bT)
  have k1 : ((sInf T : ℕ) : ℝ) ≤ a := by exact_mod_cast Nat.sInf_le ha
  have k2 : ((sInf S : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sInf_le hb
  have k3 : (c : ℝ) ≤ (sSup T : ℕ) := by exact_mod_cast le_csSup bT hc
  have k4 : (d : ℝ) ≤ (sSup S : ℕ) := by exact_mod_cast le_csSup bS hd
  simp only [abs_le] at *
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end TameBins.Edge.Dense
