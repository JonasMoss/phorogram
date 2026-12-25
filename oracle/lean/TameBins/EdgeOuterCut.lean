module

public import TameBins.EdgeOuterList

/-!
# A shared knot near the outer end, for one sample

Next to the outer end of an arm `I` there are three stretches of the length `h` in the shell `[a,b]`.
All best histograms have knots in the first and in the third one, and there is a cut in the second one
(`Strip`). Then the cut is a knot `z` that all best lists on `I` over the shell can take, and all best
histograms on `D ⊇ I`, and the number of bins changes only by the number of bins in the three
stretches (`Strip.held`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Edge.Out
open FreeCuts (Knot below upto loss bins)
open FreeCuts.Notch (chain_iff)
open Rest (inside inside_univ)
open Rigid (IsSeg)
open Gap (knots)

variable {f : ℝ → ℝ} {I D J : Set ℝ} {n : ℕ} {X : Fin n → ℝ} {p q z : Knot}
  {e : Option Knot} {s t : List Knot} {a b x h Y lo hi p₀ q₀ τ : ℝ}

/-! ## Cuts -/

/-- **A best part with the cut**, compare `Gap.best_with_cut`. -/
theorem part_with_cut (hf : Density f) (hD : IsClosed I) (hn : 0 < n) (hX : Function.Injective X)
    (hI : Icc lo hi ⊆ I) (hcut : Gap.Cuts f I X lo hi p₀ q₀ τ)
    (h : Rigid.IsBest f n (knots I X) p q s) (h1 : lo ≤ p.1) (h2 : p.1 < p₀) (h3 : q₀ < q.1)
    (h4 : q.1 < hi) : ∃ s', Rigid.IsBest f n (knots I X) p q s' ∧ (τ, below X τ) ∈ s' := by
  have hτ := hcut.1
  have hpq : p.1 < q.1 := by linarith [hτ.1, hτ.2]
  obtain ⟨m, rfl⟩ := h.1.form hpq
  have hmid := h.1.chain
  have hmem := h.1.mem
  have hm : ∀ x ∈ m, p.1 < x.1 ∧ x.1 < q.1 := by
    have h0 := chain_iff.1 hmid
    simp only [List.pairwise_cons, List.pairwise_append, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at h0
    exact fun x hx => ⟨(h0.1 x (.inl hx)).1, (h0.2.2.2 x hx q rfl).1⟩
  have hpX := hmem p (by simp)
  have hqX := hmem q (by simp)
  obtain ⟨a, la, ha⟩ := Gap.shift hX hpX.2 ((eventually_lt_nhds h2).and
    ((eventually_all_finite (List.finite_toSet m)).2 fun x hx => eventually_lt_nhds (hm x hx).1))
  obtain ⟨b, lb, hb⟩ := Gap.shift hX hqX.2 ((eventually_lt_nhds h4).and (eventually_gt_nhds h3))
  -- the best parts between the approximate ends
  have key (k) : ∃ s, Rigid.IsBest f n (knots I X) (a k, p.2) (b k, q.2) s ∧
      loss f n s ≤ loss f n ((a k, p.2) :: (m ++ [(b k, q.2)])) ∧ (τ, below X τ) ∈ s := by
    obtain ⟨a1, a2, a3, a4⟩ := ha k
    obtain ⟨b1, b2, b3, b4⟩ := hb k
    have hseg : IsSeg (knots I X) (a k, p.2) (b k, q.2) ((a k, p.2) :: (m ++ [(b k, q.2)])) := by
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
    obtain ⟨s, hs⟩ := Gap.seg_exists hf hD hn hseg
    refine ⟨s, hs, hs.2 _ hseg, hcut.2 (a k) (b k) (h1.trans a1) a3.le b4.le b3.le s ?_⟩
    rw [a2, b2]; exact hs
  choose L hL hle hτL using key
  choose s₁ s₂ k1 k2 k3 using fun k => Gap.seg_through (f := f) (n := n) (hL k).1 (hτL k)
  have lim := Gap.loss_ends (n := n) hf.integrable la lb hmid
  -- the losses of the left parts converge along a subsequence
  obtain ⟨C, hC⟩ := Gap.seg_lower hf n
  have low {y z : Knot} {t : List Knot} (h : IsSeg (knots I X) y z t) : -C ≤ loss f n t := by
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.first
    exact hC X I _ _ _ h
  obtain ⟨M, hM⟩ := lim.bddAbove_range
  obtain ⟨x₀, -, φ, hφ, lx⟩ := isCompact_Icc.tendsto_subseq (x := fun k => loss f n (s₁ k))
    fun k => ⟨low (k1 k), by
      have h5 := hle k; have h6 := hM ⟨k, rfl⟩; have h7 := low (k2 k)
      rw [k3] at h5; simp only at h6; show _ ≤ M + C; linarith⟩
  have l := hφ.tendsto_atTop
  obtain ⟨t₁, j1, j2⟩ := Gap.seg_limit (X := X) (D := I) hf hD hn (la.comp l) tendsto_const_nhds lx
    fun k => ⟨s₁ (φ k), k1 _, le_rfl⟩
  obtain ⟨t₂, j3, j4⟩ := Gap.seg_limit (X := X) (D := I) hf hD hn tendsto_const_nhds (lb.comp l)
    ((lim.comp l).sub lx) fun k => ⟨s₂ (φ k), k2 _, by
      have := hle (φ k); rw [k3] at this; simp only [Function.comp]; linarith⟩
  obtain ⟨m', i1, i2, i3⟩ := Gap.seg_join (f := f) (n := n) j1 j3 (h2.trans hτ.1) (hτ.2.trans h3)
  refine ⟨_, ⟨i2, fun s' hs' => le_trans ?_ (h.2 s' hs')⟩, by simp [i1]⟩
  rw [i3]; linarith

/-- A cut depends on the domain only through the zone. -/
theorem cuts_congr (hI : Icc lo hi ⊆ I) (hD : Icc lo hi ⊆ D)
    (h : Gap.Cuts f I X lo hi p₀ q₀ τ) : Gap.Cuts f D X lo hi p₀ q₀ τ := by
  have key {A B : Set ℝ} (hA : Icc lo hi ⊆ A) {a b : ℝ} {i j : ℕ} (ha : lo ≤ a) (hb : b ≤ hi)
      {s : List Knot} (hs : IsSeg (knots B X) (a, i) (b, j) s) : IsSeg (knots A X) (a, i) (b, j) s :=
    ⟨hs.chain, hs.first, hs.last, fun z hz =>
      ⟨hA (Icc_subset_Icc ha hb (Rest.seg_places hs z hz)), (hs.mem z hz).2⟩⟩
  refine ⟨h.1, fun a b h1 h2 h3 h4 s hs => h.2 a b h1 h2 h3 h4 s ⟨key hI h1 h4 hs.1, fun r hr =>
    hs.2 r (key hD h1 h4 hr)⟩⟩

/-! ## The three stretches -/

/-- What we use of the sample. The second stretch has a cut, and all kinds of best histograms have knots
in the other two. If the arm is not bounded, a best list on it does not end before the third one. -/
structure Strip (f : ℝ → ℝ) (I : Set ℝ) {n : ℕ} (X : Fin n → ℝ) (a b x h Y : ℝ) : Prop where
  pos : 0 < h
  left : a ≤ x
  right : x + 3 * h ≤ b
  nonneg : 0 ≤ Y
  cut : ∃ τ, Gap.Cuts f I X a b (x + h) (x + 2 * h) τ
  hit₁ : ∃ γ > 0, Long.Short f X x (x + h) γ
  hit₂ : ∃ γ > 0, Long.Short f X (x + 2 * h) (x + 3 * h) γ
  tail : ¬ BddAbove I → ∀ p s, Opt (mass f n) I X p none s → p.1 ≤ a → ∃ z ∈ s, x + 2 * h < z.1
  env : Zone.Envelops f X x (x + 3 * h) Y

/-- The knot `z` in the shell `(a,b)` can be taken by all best lists over the shell, and by all best
histograms, and there are at most `E` bins in `J`. -/
structure Held (f : ℝ → ℝ) (I D : Set ℝ) {n : ℕ} (X : Fin n → ℝ) (a b E : ℝ) (z : Knot)
    (J : Set ℝ) : Prop where
  knot : z ∈ Gap.knots I X
  place : z.1 ∈ Ioo a b
  pass : ∀ p e, p.1 ≤ a → (∀ q ∈ e, b ≤ q.1) → (e = none → ¬ BddAbove I) →
    Passes (mass f n) I X p e z E
  list : ∀ p e s, Opt (mass f n) I X p e s → (inside J s : ℝ) ≤ E
  core : ∀ s, Gap.IsBest f D X s → (inside J s : ℝ) ≤ E
  change : ∀ s, Gap.IsBest f D X s → ∃ s', Gap.IsBest f D X s' ∧ z ∈ s' ∧
    |(inside I s' : ℝ) - inside I s| ≤ E ∧
    |((Gap.cells n s').length : ℝ) - (Gap.cells n s).length| ≤ E

variable (hf : Density f) (hn : 0 < n)
include hf hn

/-- Best lists over the shell have knots in both stretches. -/
theorem Strip.hits (H : Strip f I X a b x h Y) (hI : Icc a b ⊆ I)
    (hs : Opt (mass f n) I X p e s) (hp : p.1 ≤ a) (hq : ∀ q ∈ e, b ≤ q.1)
    (hu : e = none → ¬ BddAbove I) :
    Long.Hits x (x + h) s ∧ Long.Hits (x + 2 * h) (x + 3 * h) s := by
  have hh := H.pos
  have h1 := H.left
  have h2 := H.right
  have hps : p ∈ s := List.mem_of_head? hs.1.first
  -- the part up to a knot `y`
  have part {y : Knot} (hy : y ∈ s) {α β γ : ℝ} (hγ : 0 < γ) (hS : Long.Short f X α β γ)
      (hα : a ≤ α) (hαβ : α < β) (hy' : β ≤ y.1) (hβ : β ≤ b) : Long.Hits α β s := by
    obtain ⟨u, m, v, rfl, k1⟩ := hs.sub_part hps hy (by linarith)
    obtain ⟨z, hz, hz'⟩ := hS.best_seg hγ ((Icc_subset_Icc hα hβ).trans hI) (hp.trans hα) hy'
      ((opt_iff hf.integrable hn).1 k1)
    refine ⟨z, ?_, hz'⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; tauto
  obtain ⟨γ₁, g1, H1⟩ := H.hit₁
  obtain ⟨γ₂, g2, H2⟩ := H.hit₂
  have far {y : Knot} (hy : y ∈ s) (hy' : x + 3 * h ≤ y.1) :
      Long.Hits x (x + h) s ∧ Long.Hits (x + 2 * h) (x + 3 * h) s :=
    ⟨part hy g1 H1 h1 (by linarith) (by linarith) (by linarith),
      part hy g2 H2 (by linarith) (by linarith) hy' h2⟩
  cases e with
  | some q => exact far (List.mem_of_getLast? (hs.1.last q rfl)) (h2.trans (hq q rfl))
  | none =>
    obtain ⟨y, hy, hy'⟩ := H.tail (hu rfl) p s hs hp
    rcases le_or_gt (x + 3 * h) y.1 with h3 | h3
    · exact far hy h3
    · exact ⟨part hy g1 H1 h1 (by linarith) (by linarith) (by linarith), y, hy, hy', h3⟩

/-- **The shared knot.** -/
theorem Strip.held (H : Strip f I X a b x h Y) (hIc : IsClosed I) (hDc : IsClosed D)
    (hIo : I.OrdConnected) (hDo : D.OrdConnected) (hX : Function.Injective X) (hI : Icc a b ⊆ I)
    (hID : I ⊆ D) : ∃ z, z.1 ∈ Ioo (x + h) (x + 2 * h) ∧
      ∀ J ⊆ Icc x (x + 3 * h), Held f I D X a b (Y + 2) z J := by
  have hh := H.pos
  have h1 := H.left
  have h2 := H.right
  have hY := H.nonneg
  obtain ⟨τ, hτ⟩ := H.cut
  obtain ⟨c1, c2⟩ := hτ.1
  have hsub : Icc x (x + 3 * h) ⊆ I := (Icc_subset_Icc h1 h2).trans hI
  have hY2 : Y ≤ Y + 2 := by linarith
  refine ⟨(τ, below X τ), ⟨c1, c2⟩, fun J hJ => ⟨⟨hI ⟨by simp only; linarith, by simp only; linarith⟩,
    le_rfl, FreeCuts.below_le_upto X τ⟩, ⟨by simp only; linarith, by simp only; linarith⟩,
    fun p e hp hq hu s hs => ?_, fun p e s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨⟨x₁, hx₁, a1, a2⟩, y₁, hy₁, b1, b2⟩ := H.hits hf hn hI hs hp hq hu
    have hxy : x₁.1 < y₁.1 := by linarith
    obtain ⟨u, m, v, -, k1⟩ := hs.sub_part hx₁ hy₁ hxy
    obtain ⟨t, t1, t2⟩ := part_with_cut hf hIc hn hX hI hτ ((opt_iff hf.integrable hn).1 k1)
      (by linarith) a2 b1 (by linarith)
    obtain ⟨s', r, k2, k3, k4, k5⟩ := hs.exchange hx₁ hy₁ hxy ((opt_iff hf.integrable hn).2 t1)
    refine ⟨s', k2, k3 _ t2, ?_⟩
    have e1 := H.env.part I hsub _ _ _ a1.le b2.le t1
    have e2 := H.env.part I hsub _ _ _ a1.le b2.le ((opt_iff hf.integrable hn).1 k4)
    rw [contents_length] at e1 e2 ⊢
    rw [contents_length]
    have k5' : (bins s' : ℝ) + bins r = bins s + bins t := by exact_mod_cast k5
    have p1 : (0 : ℝ) ≤ bins t := Nat.cast_nonneg _
    have p2 : (0 : ℝ) ≤ bins r := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  · refine (Nat.cast_le.2 (Rest.inside_mono hJ s)).trans ((hs.inside_le hY fun x' y' t k1 k2 k3 =>
      ?_).trans hY2)
    rw [← contents_length]
    exact H.env.part I hsub _ _ _ k1 k2 ((opt_iff hf.integrable hn).1 k3)
  · exact (Nat.cast_le.2 (Rest.inside_mono hJ s)).trans ((H.env.core D (hsub.trans hID) s hs).trans hY2)
  · obtain ⟨γ₁, g1, H1⟩ := H.hit₁
    obtain ⟨γ₂, g2, H2⟩ := H.hit₂
    have hID' := hI.trans hID
    obtain ⟨x₁, hx₁, a1, a2⟩ := H1.best g1 hDo ((Icc_subset_Icc h1 (by linarith)).trans hID') hs
    obtain ⟨y₁, hy₁, b1, b2⟩ := H2.best g2 hDo ((Icc_subset_Icc (by linarith) h2).trans hID') hs
    obtain ⟨s', k1, k2, -, k3⟩ := Zone.exchange hf hDc hn hX hID' (cuts_congr hI hID' hτ) hs hx₁ hy₁
      (by linarith) a2 b1 (by linarith) (J := Icc x (x + 3 * h)) (Icc_subset_Icc a1.le b2.le)
      (H.env.core D (hsub.trans hID))
    refine ⟨s', k1, k2, ?_, ?_⟩
    · rw [abs_sub_comm]; exact (k3 I hIo).trans hY2
    · obtain ⟨i1, i2⟩ := Rest.cells_length n s
      obtain ⟨i3, i4⟩ := Rest.cells_length n s'
      have i5 := abs_le.1 (k3 univ ordConnected_univ)
      have i1' : (inside univ s : ℝ) ≤ (Gap.cells n s).length := by exact_mod_cast i1
      have i2' : ((Gap.cells n s).length : ℝ) ≤ inside univ s + 2 := by exact_mod_cast i2
      have i3' : (inside univ s' : ℝ) ≤ (Gap.cells n s').length := by exact_mod_cast i3
      have i4' : ((Gap.cells n s').length : ℝ) ≤ inside univ s' + 2 := by exact_mod_cast i4
      rw [abs_le]; constructor <;> linarith

end TameBins.Edge.Out
