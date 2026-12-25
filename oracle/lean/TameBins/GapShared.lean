module

public import TameBins.GapSeg
public import TameBins.GapCurved

/-!
# From cuts to shared knots

A cut `τ` for all parts of histograms with left counts at their ends (`Cuts`) is a knot of a best core
`s'` that agrees with a given best core `s` outside of the two knots of `s` around the cut
(`best_with_cut`). The knots of `s` may be observations that are counted to the left. Then they are
approximated from the right, and `s'` is a limit. If the two parts agree by `agree`, then `τ` is a
knot of `s` too (`cut_shared`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Gap
open FreeCuts (Knot below upto loss binLoss)
open FreeCuts.Notch (chain_iff)
open Rigid (IsSeg)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s s' u v m : List Knot}
  {p q z : Knot} {lo hi p₀ q₀ τ : ℝ}

/-- All best parts of histograms on intervals between `[p₀,q₀]` and `[lo,hi]`, with left counts at
their ends, have the knot `τ` with its left count. -/
def Cuts (f : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) (lo hi p₀ q₀ τ : ℝ) : Prop :=
  τ ∈ Ioo p₀ q₀ ∧ ∀ a b, lo ≤ a → a ≤ p₀ → q₀ ≤ b → b ≤ hi → ∀ s,
    Rigid.IsBest f n (knots D X) (a, below X a) (b, below X b) s → (τ, below X τ) ∈ s

/-- Each knot is a limit from the right of knots with left counts. -/
theorem shift (hX : Function.Injective X) (h : below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1)
    {P : ℝ → Prop} (hP : ∀ᶠ t in 𝓝 z.1, P t) : ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 z.1) ∧
      ∀ k, z.1 ≤ t k ∧ below X (t k) = z.2 ∧ P (t k) := by
  rcases count_cases hX h.1 h.2 with e | ⟨e, -⟩
  · exact ⟨fun _ => z.1, tendsto_const_nhds, fun k => ⟨le_rfl, e.symm, hP.self_of_nhds⟩⟩
  · have h1 : ∀ᶠ t in 𝓝[>] z.1, z.1 ≤ t ∧ below X t = z.2 ∧ P t := by
      filter_upwards [FreeCuts.upto_right X z.1, mem_nhdsWithin_of_mem_nhds hP,
        self_mem_nhdsWithin] with t h3 h4 h5
      have h6 := FreeCuts.below_le_upto X t
      exact ⟨le_of_lt h5, by omega, h4⟩
    obtain ⟨t, ht, h2⟩ := exists_seq_forall_of_frequently h1.frequently
    exact ⟨t, ht.mono_right nhdsWithin_le_nhds, h2⟩

theorem bin_ends (hf : Integrable f) {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 p.1))
    (hb : Tendsto b atTop (𝓝 q.1)) (h : p.1 < q.1) :
    Tendsto (fun k => binLoss f n (a k, p.2) (b k, q.2)) atTop (𝓝 (binLoss f n p q)) := by
  have h1 := tendsto_bin (n := n) hf h
  have h2 : Tendsto (fun k => (a k, b k)) atTop (𝓝 (p.1, q.1)) := ha.prodMk_nhds hb
  have h3 := h1.comp h2
  simpa only [Function.comp_def] using h3

theorem loss_last (hf : Integrable f) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 q.1)) (m : List Knot) :
    ∀ p : Knot, Steps (p :: (m ++ [q])) →
      Tendsto (fun k => loss f n (p :: (m ++ [(b k, q.2)]))) atTop
        (𝓝 (loss f n (p :: (m ++ [q])))) := by
  induction m with
  | nil =>
    intro p h
    have h1 := bin_ends (n := n) hf (tendsto_const_nhds (x := p.1)) hb
      (List.isChain_cons_cons.1 h).1.1
    simpa only [List.nil_append, loss, add_zero, Prod.mk.eta] using h1
  | cons z m ih =>
    intro p h
    have h1 := (ih z (List.isChain_cons_cons.1 h).2).const_add (binLoss f n p z)
    simpa only [List.cons_append, loss] using h1

/-- The loss of a part is continuous in the end places. -/
theorem loss_ends (hf : Integrable f) {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 p.1))
    (hb : Tendsto b atTop (𝓝 q.1)) (h : Steps (p :: (m ++ [q]))) :
    Tendsto (fun k => loss f n ((a k, p.2) :: (m ++ [(b k, q.2)]))) atTop
      (𝓝 (loss f n (p :: (m ++ [q])))) := by
  cases m with
  | nil =>
    have h1 := bin_ends (n := n) hf ha hb (List.isChain_cons_cons.1 h).1.1
    simpa only [List.nil_append, loss, add_zero] using h1
  | cons z m =>
    have h1 := List.isChain_cons_cons.1 h
    have h2 := (bin_ends (n := n) hf ha (tendsto_const_nhds (x := z.1)) h1.1.1).add
      (loss_last (n := n) hf hb m z h1.2)
    simpa only [List.cons_append, loss, Prod.mk.eta] using h2

/-- A list of knots from `p` to `q` through `z`. -/
theorem seg_through {A : Set Knot} (h : IsSeg A p q s) (hz : z ∈ s) :
    ∃ s₁ s₂, IsSeg A p z s₁ ∧ IsSeg A z q s₂ ∧ loss f n s = loss f n s₁ + loss f n s₂ := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hz
  have hc := List.isChain_split.1 h.chain
  refine ⟨u ++ [z], z :: v, ⟨hc.1, ?_, by simp, fun x hx => h.mem x ?_⟩, ⟨hc.2, rfl, ?_,
    fun x hx => h.mem x (by simp only [List.mem_append]; tauto)⟩, FreeCuts.loss_append u z v⟩
  · have := h.first; cases u <;> simpa using this
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
  · have := h.last; rwa [List.getLast?_append_of_ne_nil _ (by simp)] at this

theorem seg_join {A : Set Knot} {s₁ s₂ : List Knot} (h1 : IsSeg A p z s₁) (h2 : IsSeg A z q s₂)
    (hp : p.1 < z.1) (hq : z.1 < q.1) : ∃ m, z ∈ m ∧ IsSeg A p q (p :: (m ++ [q])) ∧
      loss f n (p :: (m ++ [q])) = loss f n s₁ + loss f n s₂ := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h1.first
  obtain ⟨t', rfl⟩ := List.head?_eq_some_iff.1 h2.first
  obtain ⟨w, hw⟩ := List.getLast?_eq_some_iff.1 h1.last
  obtain ⟨w', hw'⟩ := List.getLast?_eq_some_iff.1 h2.last
  cases w with
  | nil => simp at hw; rw [hw.1] at hp; exact (lt_irrefl _ hp).elim
  | cons x w =>
  cases w' with
  | nil => simp at hw'; rw [hw'.1] at hq; exact (lt_irrefl _ hq).elim
  | cons y w' =>
  rw [List.cons_append, List.cons.injEq] at hw hw'
  obtain ⟨-, rfl⟩ := hw
  obtain ⟨-, rfl⟩ := hw'
  have e : p :: ((w ++ z :: w') ++ [q]) = (p :: w) ++ z :: (w' ++ [q]) := by simp
  refine ⟨w ++ z :: w', by simp, ⟨?_, rfl, ?_, fun x hx => ?_⟩, ?_⟩
  · rw [e]; exact List.isChain_split.2 ⟨h1.chain, h2.chain⟩
  · rw [← List.cons_append]; exact List.getLast?_concat ..
  · rw [e] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h1.mem x (by simp only [List.mem_cons, List.mem_append] at hx ⊢; tauto)
    · exact h2.mem x hx
  · rw [e, FreeCuts.loss_append]; rfl

/-- **A best core with the cut.** -/
theorem best_with_cut (hf : Density f) (hD : IsClosed D) (hn : 0 < n) (hX : Function.Injective X)
    (hI : Icc lo hi ⊆ D) (hcut : Cuts f D X lo hi p₀ q₀ τ)
    (h : IsBest f D X (u ++ p :: (m ++ q :: v))) (h1 : lo ≤ p.1) (h2 : p.1 < p₀) (h3 : q₀ < q.1)
    (h4 : q.1 < hi) : ∃ m', (τ, below X τ) ∈ m' ∧ IsBest f D X (u ++ p :: (m' ++ q :: v)) := by
  obtain ⟨hpq, -, hm, -⟩ := places h.1.chain
  have hmid := middle_steps h.1.chain
  have hmem : ∀ x ∈ p :: (m ++ [q]), x ∈ knots D X := (isBest_part h).1.mem
  have hpX := hmem p (by simp)
  have hqX := hmem q (by simp)
  obtain ⟨a, la, ha⟩ := shift hX hpX.2 ((eventually_lt_nhds h2).and
    ((eventually_all_finite (List.finite_toSet m)).2 fun x hx => eventually_lt_nhds (hm x hx).1))
  obtain ⟨b, lb, hb⟩ := shift hX hqX.2 ((eventually_lt_nhds h4).and (eventually_gt_nhds h3))
  have hτ := hcut.1
  -- the best parts between the approximate ends
  have key (k) : ∃ s, Rigid.IsBest f n (knots D X) (a k, p.2) (b k, q.2) s ∧
      loss f n s ≤ loss f n ((a k, p.2) :: (m ++ [(b k, q.2)])) ∧ (τ, below X τ) ∈ s := by
    obtain ⟨a1, a2, a3, a4⟩ := ha k
    obtain ⟨b1, b2, b3, b4⟩ := hb k
    have hseg : IsSeg (knots D X) (a k, p.2) (b k, q.2) ((a k, p.2) :: (m ++ [(b k, q.2)])) := by
      refine ⟨?_, rfl, by rw [← List.cons_append]; exact List.getLast?_concat .., fun x hx => ?_⟩
      · have h0 := chain_iff.1 hmid
        refine chain_iff.2 ?_
        simp only [List.pairwise_cons, List.pairwise_append, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at h0 ⊢
        refine ⟨fun x hx => ?_, h0.2.1, by simp, fun x hx y hy => ?_⟩
        · rcases hx with hx | rfl
          · exact ⟨a4 x hx, (h0.1 x (.inl hx)).2⟩
          · exact ⟨by simp only; linarith [hτ.1, hτ.2], (h0.1 q (.inr rfl)).2⟩
        · subst hy
          exact ⟨(hm x hx).2.trans_le b1, (h0.2.2.2 x hx q rfl).2⟩
      · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx | rfl
        · exact ⟨hI ⟨h1.trans a1, by simp only; linarith [hτ.1, hτ.2]⟩, a2.le,
            a2 ▸ FreeCuts.below_le_upto X _⟩
        · exact hmem x (by simp [hx])
        · exact ⟨hI ⟨by simp only; linarith [hτ.1, hτ.2], b3.le⟩, b2.le,
            b2 ▸ FreeCuts.below_le_upto X _⟩
    obtain ⟨s, hs⟩ := seg_exists hf hD hn hseg
    refine ⟨s, hs, hs.2 _ hseg, hcut.2 (a k) (b k) (h1.trans a1) a3.le b4.le b3.le s ?_⟩
    rw [a2, b2]; exact hs
  choose L hL hle hτL using key
  choose s₁ s₂ k1 k2 k3 using fun k => seg_through (f := f) (n := n) (hL k).1 (hτL k)
  have lim := loss_ends (n := n) hf.integrable la lb hmid
  -- the losses of the left parts converge along a subsequence
  obtain ⟨C, hC⟩ := seg_lower hf n
  have low {y z : Knot} {t : List Knot} (h : IsSeg (knots D X) y z t) : -C ≤ loss f n t := by
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.first
    exact hC X D _ _ _ h
  obtain ⟨M, hM⟩ := lim.bddAbove_range
  obtain ⟨x₀, -, φ, hφ, lx⟩ := isCompact_Icc.tendsto_subseq (x := fun k => loss f n (s₁ k))
    fun k => ⟨low (k1 k), by
      have h5 := hle k; have h6 := hM ⟨k, rfl⟩; have h7 := low (k2 k)
      rw [k3] at h5; simp only at h6; show _ ≤ M + C; linarith⟩
  have l := hφ.tendsto_atTop
  obtain ⟨t₁, j1, j2⟩ := seg_limit (X := X) (D := D) hf hD hn (la.comp l) tendsto_const_nhds lx
    fun k => ⟨s₁ (φ k), k1 _, le_rfl⟩
  obtain ⟨t₂, j3, j4⟩ := seg_limit (X := X) (D := D) hf hD hn tendsto_const_nhds (lb.comp l)
    ((lim.comp l).sub lx) fun k => ⟨s₂ (φ k), k2 _, by
      have := hle (φ k); rw [k3] at this; simp only [Function.comp]; linarith⟩
  obtain ⟨m', i1, i2, i3⟩ := seg_join (f := f) (n := n) j1 j3 (h2.trans hτ.1) (hτ.2.trans h3)
  have hcore : IsCore D X (u ++ p :: (m' ++ q :: v)) :=
    h.1.replace i2.chain (fun x hx => (i2.mem x (by simp [hx])).1) fun x hx => by
      by_cases hw : x ∈ m'
      · exact (i2.mem x (by simp [hw])).2
      · refine h.1.count x ?_
        simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto
  refine ⟨m', i1, hcore, fun s' hs' => le_trans ?_ (h.2 s' hs')⟩
  rw [FreeCuts.Notch.loss_middle, FreeCuts.Notch.loss_middle, i3]
  linarith

theorem mem_between (h : Steps (u ++ p :: (m ++ q :: v))) (hz : z ∈ u ++ p :: (m ++ q :: v))
    (h1 : p.1 < z.1) (h2 : z.1 < q.1) : z ∈ m := by
  obtain ⟨-, k1, -, k2⟩ := places h
  simp only [List.mem_append, List.mem_cons] at hz
  rcases hz with hz | rfl | hz | rfl | hz
  · exact absurd (k1 z hz) h1.not_gt
  · exact absurd h1 (lt_irrefl _)
  · exact hz
  · exact absurd h2 (lt_irrefl _)
  · exact absurd (k2 z hz) h2.not_gt

/-- The hypotheses of `agree` between knots of `[lo,hi]` to the left of `p₀` and to the right of
`q₀`, with the constant `c`. -/
structure Calm (c : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (lo hi p₀ q₀ : ℝ) : Prop where
  osc : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, |f x - f y| ≤ c * f y
  count : ∀ p q : Knot, lo ≤ p.1 → p.1 < p₀ → q₀ < q.1 → q.1 ≤ hi →
    below X p.1 ≤ p.2 ∧ p.2 ≤ upto X p.1 → below X q.1 ≤ q.2 ∧ q.2 ≤ upto X q.1 →
      3 / 4 * (n * ∫ x in p.1..q.1, f x) ≤ (q.2 : ℝ) - p.2

/-- **A cut is a shared knot**, if `f` varies little on `[lo,hi]`. The constant is absolute. -/
theorem cut_shared : ∃ c : ℝ, 0 < c ∧ ∀ (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ) (X : Fin n → ℝ)
    (a b lo hi p₀ q₀ τ : ℝ), Density f → IsClosed D → 0 < n → Function.Injective X →
    Common f D X → Curved f a b → a < lo → hi < b → Icc lo hi ⊆ D → Calm c f X lo hi p₀ q₀ →
    Cuts f D X lo hi p₀ q₀ τ → ∀ s, IsBest f D X s →
    (∃ p ∈ s, lo ≤ p.1 ∧ p.1 < p₀) → (∃ q ∈ s, q₀ < q.1 ∧ q.1 < hi) → (τ, below X τ) ∈ s := by
  obtain ⟨c, hc, H⟩ := agree
  refine ⟨c, hc, ?_⟩
  rintro f D n X a b lo hi p₀ q₀ τ hf hD hn hX hC hcv ha hb hI hcalm hcut s hs
    ⟨p, hp, p1, p2⟩ ⟨q, hq, q1, q2⟩
  have hpq : p.1 < q.1 := by linarith [hcut.1.1, hcut.1.2]
  obtain ⟨u, m, v, rfl⟩ := exists_split hs.1.chain hp hq hpq
  obtain ⟨m', h1, h2⟩ := best_with_cut hf hD hn hX hI hcut hs p1 p2 q1 q2
  have sub : Icc p.1 q.1 ⊆ Icc lo hi := Icc_subset_Icc p1 q2.le
  obtain ⟨w, w', x, x', k, e1, e2⟩ := H f D n X a b p q _ _ hf hn hC hcv (ha.trans_le p1) hpq
    (q2.trans hb) (fun x hx y hy => hcalm.osc x (sub hx) y (sub hy))
    (hcalm.count p q p1 p2 q1 q2.le (hs.1.count p hp) (hs.1.count q hq)) hs h2 hp hq
    (by simp) (by simp)
  have hτ := hcut.1
  have h3 := mem_between (e2 ▸ h2.1.chain) (z := (τ, below X τ)) (by rw [← e2]; simp [h1])
    (p2.trans hτ.1) (hτ.2.trans q1)
  rw [e1]; simp [h3]

end TameBins.Gap
