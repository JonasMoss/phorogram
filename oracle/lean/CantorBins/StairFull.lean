module

public import CantorBins.Tools
public import FreeCuts.Turning
import Mathlib.Tactic

/-!
# Limits of best histograms of strictly increasing densities

A best core of a strictly increasing density meets the data at its knots only (`no_meet`). Best
cores of strictly increasing densities `f j → g` with the same contents have a limit. It is best for
`g` and *full*: inside of an occupied bin it does not meet the data, except at an observation
(`full_limit`). `rest_track` is `Gap.rest_limit` on [0,1], and it says also that the bins of the
limit are limits of bins.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace CantorBins.Stair
open TameBins
open TameBins.Gap (Rest IsCore IsBest cells knots)
open TameBins.FlatPiece (sl ph lsl rsl lph rph core_iff cut)
open FreeCuts (Knot below upto loss binLoss)

variable {n : ℕ} {X : Fin n → ℝ} {f g : ℝ → ℝ} {s : List Knot} {u v : List Knot} {p q : Knot}

/-- A core that does not meet the data inside of an occupied bin, except at an observation. -/
def Full (X : Fin n → ℝ) (s : List Knot) : Prop := ∀ u p q v, s = u ++ p :: q :: v → p.2 < q.2 →
  ∀ x, p.1 < x → x < q.1 → (∀ i, X i ≠ x) → (below X x : ℝ) ≠ p.2 + sl p q * (x - p.1)

/-- Near a place without an observation the counts are constant. -/
theorem count_const {x : ℝ} (hx : ∀ i, X i ≠ x) : ∃ r : ℝ, 0 < r ∧ ∀ y, |y - x| < r →
    (∀ i, X i ≠ y) ∧ below X y = below X x ∧ upto X y = below X x := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i, (X i < y ↔ X i < x) ∧ (X i ≤ y ↔ X i < x) ∧ X i ≠ y := by
    refine Filter.eventually_all.2 fun i => ?_
    rcases lt_or_gt_of_ne (hx i) with h | h
    · filter_upwards [lt_mem_nhds h] with y hy
      exact ⟨iff_of_true hy h, iff_of_true hy.le h, hy.ne⟩
    · filter_upwards [gt_mem_nhds h] with y hy
      exact ⟨iff_of_false hy.not_gt h.not_gt, iff_of_false hy.not_ge h.not_gt, hy.ne'⟩
  obtain ⟨r, h0, h1⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨r, h0, fun y hy => ?_⟩
  have h2 := h1 (y := y) (by rwa [Real.dist_eq])
  refine ⟨fun i => (h2 i).2.2, ?_, ?_⟩
  · unfold below; congr 1; ext i; simp [(h2 i).1]
  · unfold below upto; congr 1; ext i; simp [(h2 i).2.1]

/-- **No free cuts.** A best core of a strictly increasing density meets the data only at its knots.
-/
theorem no_meet (hf : Density f) (hm : StrictMonoOn f (Icc 0 1)) (hn : 0 < n)
    (h : IsBest f (Icc 0 1) X (u ++ p :: q :: v)) (hpq : p.2 < q.2) {x : ℝ}
    (h1 : p.1 < x) (h2 : x < q.1)
    (hx : ∀ i, X i ≠ x) : (below X x : ℝ) ≠ p.2 + sl p q * (x - p.1) := by
  intro he
  obtain ⟨-, g1, g2, -⟩ := core_iff.1 h.1
  obtain ⟨-, k1, k2⟩ := List.pairwise_append.1 g1
  have k1 := List.pairwise_cons.1 k1
  have k3 := List.pairwise_cons.1 k1.2
  have hp0 := (g2 p (by simp)).1.1
  have hq1 := (g2 q (by simp)).1.2
  obtain ⟨r, r0, hr⟩ := count_const hx
  set κ := below X x
  have hs : 0 < sl p q :=
    div_pos (sub_pos.2 (by exact_mod_cast hpq)) (sub_pos.2 (h1.trans h2))
  let K : ℝ → ℝ := fun y => sl p (y, κ) - sl (y, κ) q
  let M : ℝ → ℝ := fun y => ph f n p (y, κ) - ph f n (y, κ) q
  have p1 := sub_pos.2 h1
  have p2 := sub_pos.2 h2
  -- the inequality to the right of `x`
  have key : ∀ᶠ y in 𝓝[>] x, K y ≤ 2 * M y := by
    filter_upwards [Ioo_mem_nhdsGT h2, Ioo_mem_nhdsGT (lt_add_of_pos_right x r0)] with y y1 y2
    obtain ⟨-, c1, c2⟩ := hr y (by rw [abs_lt]; constructor <;> linarith [y2.1, y2.2])
    have hy : ((y, κ) : Knot) ∈ knots (Icc 0 1) X :=
      ⟨⟨hp0.trans (h1.trans y1.1).le, y1.2.le.trans hq1⟩, c1.le, c2.ge⟩
    have h3 := cut hf.integrable hn (u := u ++ [p]) (v := q :: v) (by simpa using h) hy
      (fun a ha => by
        rcases List.mem_append.1 ha with ha | ha
        · exact ((k2 a ha p (by simp)).1.trans h1).trans y1.1
        · rw [List.mem_singleton.1 ha]; exact h1.trans y1.1)
      (fun b hb => by
        rcases List.mem_cons.1 hb with rfl | hb
        · exact y1.2
        · exact y1.2.trans (k3.1 b hb).1) (by simp) (by simp)
    simp only [TameBins.FlatPiece.lph_concat, TameBins.FlatPiece.lsl_concat,
      TameBins.FlatPiece.rph_cons, TameBins.FlatPiece.rsl_cons] at h3
    have h4 : K y < 0 := by
      have q1 : 0 < y - p.1 := by linarith [y1.1]
      have q2 : 0 < q.1 - y := by linarith [y1.2]
      have e1 : (q.2 : ℝ) = p.2 + sl p q * (q.1 - p.1) := by
        have := (sub_pos.2 (h1.trans h2)).ne'
        unfold sl; field_simp; ring
      have e2 : sl p (y, κ) = sl p q * ((x - p.1) / (y - p.1)) := by
        rw [sl, he]; simp only; ring
      have e3 : sl (y, κ) q = sl p q * ((q.1 - x) / (q.1 - y)) := by
        rw [sl, he, e1]; simp only; ring
      have e4 : (x - p.1) / (y - p.1) < 1 := (div_lt_one q1).2 (by linarith [y1.1])
      have e5 : 1 < (q.1 - x) / (q.1 - y) := (one_lt_div q2).2 (by linarith [y1.1])
      simp only [K, e2, e3, ← mul_sub]
      exact mul_neg_of_pos_of_neg hs (by linarith)
    have h5 : M y ^ 2 ≤ (K y - M y) ^ 2 := by
      refine sq_le_sq.2 (h3.trans_eq ?_)
      congr 1; simp only [K, M]; ring
    nlinarith
  -- the limit at `x`
  have cp (c : ℝ) : Continuous fun y => ∫ t in c..y, f t :=
    intervalIntegral.continuous_primitive (fun _ _ => hf.integrable.intervalIntegrable) c
  have cK : ContinuousAt K x := by
    refine ContinuousAt.sub ?_ ?_
    · exact ContinuousAt.div (f := fun _ => (κ : ℝ) - p.2) (g := fun y => y - p.1)
        continuousAt_const (by fun_prop) p1.ne'
    · exact ContinuousAt.div (f := fun _ => (q.2 : ℝ) - κ) (g := fun y => q.1 - y)
        continuousAt_const (by fun_prop) p2.ne'
  have cM : ContinuousAt M x := by
    refine ContinuousAt.sub ?_ ?_
    · exact continuousAt_const.mul ((cp _).continuousAt.div (by fun_prop) p1.ne')
    · refine continuousAt_const.mul (ContinuousAt.div ?_ (by fun_prop) p2.ne')
      have : (fun y => ∫ t in y..q.1, f t) = fun y => -∫ t in q.1..y, f t :=
        funext fun y => intervalIntegral.integral_symm _ _
      change ContinuousAt (fun y => ∫ t in y..q.1, f t) x
      rw [this]; exact (cp _).neg.continuousAt
  have l1 := le_of_tendsto_of_tendsto (cK.tendsto.mono_left nhdsWithin_le_nhds)
    ((cM.tendsto.mono_left nhdsWithin_le_nhds).const_mul 2) key
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have l2 := FreeCuts.mean_lt_mean (z := (x, κ)) hf.integrable (hm.mono Ioo_subset_Icc_self) hp0 h1
    h2 hq1
  have l3 : M x < 0 := by
    simp only [M, ph, ← mul_sub]; exact mul_neg_of_pos_of_neg hn' (sub_neg.2 l2)
  have l4 : K x = 0 := by
    have e1 : (q.2 : ℝ) = p.2 + sl p q * (q.1 - p.1) := by
      have := (sub_pos.2 (h1.trans h2)).ne'
      unfold sl; field_simp; ring
    have a1 : sl p (x, κ) = sl p q := by
      rw [sl, he]; simp only; field_simp; ring
    have a2 : sl (x, κ) q = sl p q := by
      rw [sl, he, e1]; simp only; field_simp; ring
    simp only [K, a1, a2, sub_self]
  linarith

/-! ## Limits -/

/-- `p` and `q` are neighbours in the list. -/
def Bin (p q : Knot) (s : List Knot) : Prop := ∃ u v, s = u ++ p :: q :: v

theorem bin_head : Bin p q (p :: q :: s) := ⟨[], s, rfl⟩

theorem Bin.append (h : Bin p q s) (u : List Knot) : Bin p q (u ++ s) := by
  obtain ⟨a, b, rfl⟩ := h; exact ⟨u ++ a, b, by simp⟩

theorem bin_cons {r r' : Knot} (h : Bin p q (r :: r' :: s)) :
    p = r ∧ q = r' ∨ Bin p q (r' :: s) := by
  obtain ⟨u, v, e⟩ := h
  cases u with
  | nil => simp only [List.nil_append, List.cons.injEq] at e; exact .inl ⟨e.1.symm, e.2.1.symm⟩
  | cons a u => simp only [List.cons_append, List.cons.injEq] at e; exact .inr ⟨u, v, e.2⟩

theorem not_bin_one {r : Knot} : ¬ Bin p q [r] := by
  rintro ⟨u, v, e⟩
  have := congrArg List.length e
  simp at this; omega

/-- Each occupied bin of `s` is a limit of bins of a subsequence of `S`. -/
def Track (s : List Knot) (S : ℕ → List Knot) : Prop := ∀ p q, Bin p q s → p.2 < q.2 →
  ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop, ∃ p' q' : Knot, Bin p' q' (S k) ∧ p'.2 = p.2 ∧ q'.2 = q.2 ∧
    |p'.1 - p.1| < ε ∧ |q'.1 - q.1| < ε

/-- Split off the first occupied bin. -/
theorem split (h : Rest False (Icc 0 1) X p s) {m : ℕ} {c : List ℕ}
    (hc : contents (p :: s) = m :: c) : 0 < m ∧ ∃ (a b : ℝ) (u s' : List Knot),
      p.1 ≤ a ∧ a < b ∧ (below X a ≤ p.2 ∧ p.2 ≤ upto X a) ∧
      Rest False (Icc 0 1) X (b, p.2 + m) s' ∧ contents ((b, p.2 + m) :: s') = c ∧
      p :: s = u ++ (a, p.2) :: (b, p.2 + m) :: s' ∧
      loss f n (p :: s) = binLoss f n (a, p.2) (b, p.2 + m) + loss f n ((b, p.2 + m) :: s') := by
  refine ⟨contents_pos _ m (by rw [hc]; simp), ?_⟩
  induction s generalizing p with
  | nil => simp [contents] at hc
  | cons q s ih =>
    have h1 := (List.isChain_cons_cons.1 h.chain).1
    rw [contents] at hc
    split_ifs at hc with h2
    · simp only [List.cons.injEq] at hc
      have e : q = (q.1, p.2 + m) := by ext <;> simp; omega
      refine ⟨p.1, q.1, [], s, le_rfl, h1.1, h.count p (by simp), ?_⟩
      rw [← e]
      exact ⟨h.tail, hc.2, rfl, rfl⟩
    · have h3 : p.2 = q.2 := by omega
      obtain ⟨a, b, u, s', k1, k2, k4, k5, k6, k7, k8⟩ := ih h.tail hc
      rw [h3]
      refine ⟨a, b, p :: u, s', h1.1.le.trans k1, k2, k4, k5, k6, by rw [k7]; rfl, ?_⟩
      rw [loss, FreeCuts.binLoss_empty h3, zero_add, k8]

/-- **Limits of right parts**, on [0,1]. The bins of the limit are limits of bins. -/
theorem rest_track (hf : Density f) (hn : 0 < n) (c : List ℕ) :
    ∀ (i : ℕ) (t v : ℕ → ℝ) (t₀ v₀ : ℝ) (s : ℕ → List Knot), Tendsto t atTop (𝓝 t₀) →
      Tendsto v atTop (𝓝 v₀) → (∀ k, Rest False (Icc 0 1) X (t k, i) (s k) ∧
        contents ((t k, i) :: s k) = c ∧ loss f n ((t k, i) :: s k) ≤ v k) →
      ∃ s', Rest False (Icc 0 1) X (t₀, i) s' ∧ contents ((t₀, i) :: s') = c ∧
        loss f n ((t₀, i) :: s') ≤ v₀ ∧ Track ((t₀, i) :: s') fun k => (t k, i) :: s k := by
  obtain ⟨C, hC⟩ := Gap.rest_lower hf n
  have hD : IsClosed (Icc (0 : ℝ) 1) := isClosed_Icc
  induction c with
  | nil =>
    intro i t v t₀ v₀ s ht hv h
    have hi : i = n := by simpa [(h 0).2.1] using (h 0).1.sum
    subst hi
    refine ⟨[], ⟨by simp, .inl rfl, ?_, ?_⟩, by simp [contents], ?_,
      fun p q hb => absurd hb not_bin_one⟩
    · simpa using! hD.mem_of_tendsto ht (.of_forall fun k => (h k).1.mem)
    · simpa using Gap.count_limit ht fun k => (h k).1.cnt
    · refine ge_of_tendsto hv (.of_forall fun k => ?_)
      have := (h k).2.2
      rwa [Gap.loss_nil (h k).1.chain (h k).2.1] at this
  | cons m c ih =>
    intro i t v t₀ v₀ s ht hv h
    have hm := (split (f := f) (h 0).1 (h 0).2.1).1
    choose a b u s' h1 h2 h4 h5 h6 h7 h8 using fun k => (split (f := f) (h k).1 (h k).2.1).2
    simp only at h1 h4 h5 h6 h7 h8
    have hD₀ : t₀ ∈ Icc (0 : ℝ) 1 := hD.mem_of_tendsto ht (.of_forall fun k => (h k).1.mem)
    have hX₀ := Gap.count_limit ht fun k => (h k).1.cnt
    have haI (k) : a k ∈ Icc (0 : ℝ) 1 :=
      ⟨(h k).1.mem.1.trans (h1 k), (h2 k).le.trans (h5 k).mem.2⟩
    obtain ⟨⟨a₀, b₀⟩, -, φ, hφ, lab⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
      fun k => show (a k, b k) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from ⟨haI k, (h5 k).mem⟩
    have la : Tendsto (fun k => a (φ k)) atTop (𝓝 a₀) := (continuous_fst.tendsto _).comp lab
    have lb : Tendsto (fun k => b (φ k)) atTop (𝓝 b₀) := (continuous_snd.tendsto _).comp lab
    have ht₀ : t₀ ≤ a₀ := le_of_tendsto_of_tendsto' (ht.comp hφ.tendsto_atTop) la fun k => h1 _
    have haD := hD.mem_of_tendsto la (.of_forall fun k => haI _)
    have haX := Gap.count_limit la fun k => h4 (φ k)
    have lv := hv.comp hφ.tendsto_atTop
    have hle (k) : binLoss f n (a k, i) (b k, i + m) + loss f n ((b k, i + m) :: s' k) ≤ v k :=
      h8 k ▸ (h k).2.2
    have hab : a₀ < b₀ := by
      refine lt_of_le_of_ne (le_of_tendsto_of_tendsto' la lb fun k => (h2 _).le) ?_
      rintro rfl
      have l1 := Gap.bin_short hf hn (i := i) (j := i + m) (by omega) la lb fun k => h2 _
      obtain ⟨k, k1, k2⟩ := ((l1.eventually_gt_atTop (v₀ + 1 + C)).and
        (lv.eventually_lt_const (lt_add_one v₀))).exists
      have := hC _ _ _ _ (h5 (φ k))
      have := hle (φ k)
      simp only [Function.comp] at k1 k2; linarith
    have l1 := (tendsto_bin (n := n) hf.integrable (p := (a₀, i)) (q := (b₀, i + m)) hab).comp
      (la.prodMk_nhds lb)
    obtain ⟨s₁, k1, k2, k3, k4⟩ := ih (i + m) _ _ b₀ _ (fun k => s' (φ k)) lb (lv.sub l1) fun k =>
      ⟨h5 _, h6 _, by have := hle (φ k); simp only [Function.comp]; linarith⟩
    -- the bins of the list without the empty bin in front
    have tr : Track ((a₀, i) :: (b₀, i + m) :: s₁) fun k => (t k, i) :: s k := by
      intro p q hb hpq ε hε
      rcases bin_cons hb with ⟨rfl, rfl⟩ | hb
      · refine hφ.tendsto_atTop.frequently (Eventually.frequently ?_)
        filter_upwards [Metric.tendsto_nhds.1 la ε hε, Metric.tendsto_nhds.1 lb ε hε] with k r1 r2
        rw [Real.dist_eq] at r1 r2
        exact ⟨_, _, ⟨u (φ k), s' (φ k), h7 (φ k)⟩, rfl, rfl, r1, r2⟩
      · refine hφ.tendsto_atTop.frequently ((k4 p q hb hpq ε hε).mono fun k hk => ?_)
        obtain ⟨p', q', ⟨w, w', e⟩, hk⟩ := hk
        refine ⟨p', q', ⟨u (φ k) ++ (a (φ k), i) :: w, w', ?_⟩, hk⟩
        exact (h7 _).trans (by simp only at e; rw [e]; simp)
    have b1 : Rest False (Icc 0 1) X (a₀, i) ((b₀, i + m) :: s₁) :=
      k1.cons hab (Nat.le_add_right _ _) haD haX
    have b2 : contents ((a₀, i) :: (b₀, i + m) :: s₁) = m :: c := by rw [contents, k2]; simp [hm]
    have b3 : loss f n ((a₀, i) :: (b₀, i + m) :: s₁) ≤ v₀ := by rw [loss]; linarith
    rcases ht₀.eq_or_lt with rfl | hlt
    · exact ⟨_, b1, b2, b3, tr⟩
    · refine ⟨_, b1.cons hlt le_rfl hD₀ hX₀, by rw [contents]; simpa using b2, ?_, ?_⟩
      · rw [loss, FreeCuts.binLoss_empty (by rfl), zero_add]; exact b3
      · intro p q hb hpq
        rcases bin_cons hb with ⟨rfl, rfl⟩ | hb
        · exact absurd hpq (lt_irrefl _)
        · exact tr p q hb hpq

/-- A best core on [0,1] is a histogram. -/
theorem hist_of_core (h : IsCore (Icc 0 1) X s) :
    IsHist (Icc 0 1) X s ∧ contents s = cells n s := by
  have hb : BddBelow (Icc (0 : ℝ) 1) := bddBelow_Icc
  have ha : BddAbove (Icc (0 : ℝ) 1) := bddAbove_Icc
  obtain ⟨p, t, rfl, h1, h2⟩ := h.exists_cons
  have h3 := (h1.mono fun h => (h ha).elim).hist (h2.resolve_right fun h => h hb)
  exact ⟨h3, (Gap.core_of_hist h3).2.symm⟩

/-- **The limit is full.** -/
theorem full_limit (hg : Density g) (hn : 0 < n) {c : List ℕ} {f : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hf : ∀ k, Density (f k)) (hm : ∀ k, StrictMonoOn (f k) (Icc 0 1))
    (hfg : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, |f k x - g x| ≤ δ k)
    (hc : ∀ k, c ∈ best (f k) (Icc 0 1) X) :
    ∃ s, IsBest g (Icc 0 1) X s ∧ cells n s = c ∧ Full X s := by
  choose S hS hSc using fun k => Gap.exists_core (hf k) isClosed_Icc hn (hc k)
  have h0 (k) : 0 ≤ δ k := (abs_nonneg _).trans (hfg k 0 (by simp))
  obtain ⟨C, hC⟩ := loss_lower hg n
  let L : Set ℝ := loss g n '' {s | IsHist (Icc 0 1) X s}
  have hb : BddBelow L := ⟨-C, by rintro _ ⟨s, h, rfl⟩; exact hC X _ s h⟩
  have hSh (k) := (hist_of_core (hS k).1).1
  have hl (k) : loss g n (S k) ≤ sInf L + 4 * δ k := by
    refine sub_le_iff_le_add.1 (le_csInf ⟨_, _, hSh k, rfl⟩ ?_)
    rintro _ ⟨s', h', rfl⟩
    have a1 := abs_le.1 (hist_close (h0 k) (hf k).integrable hg.integrable (hfg k) (hSh k))
    have a2 := abs_le.1 (hist_close (h0 k) (hf k).integrable hg.integrable (hfg k) h')
    have a3 := (hS k).2 s' (Gap.core_of_hist h').1
    linarith [a1.1, a2.2]
  choose p t hst hp0 hpn using fun k => (hSh k).exists_cons
  have hR (k) : Rest False (Icc 0 1) X ((p k).1, 0) (t k) := by
    have h := hSh k
    rw [hst] at h
    have e : p k = ((p k).1, 0) := Prod.ext rfl (hp0 k)
    rw [← e]
    exact ⟨h.chain, .inl (hpn k), h.place, h.count⟩
  have e (k) : ((p k).1, 0) :: t k = S k := by
    rw [hst]; congr 1; exact Prod.ext rfl (hp0 k).symm
  obtain ⟨t₀, -, φ, hφ, lt⟩ := isCompact_Icc.tendsto_subseq fun k => (hR k).mem
  have lt : Tendsto (fun k => (p (φ k)).1) atTop (𝓝 t₀) := lt
  obtain ⟨s, k1, k2, k3, k4⟩ := rest_track hg hn c 0 _ (fun k => sInf L + 4 * δ (φ k)) t₀ (sInf L)
    (fun k => t (φ k)) lt
    (by simpa using ((hδ.comp hφ.tendsto_atTop).const_mul 4).const_add (sInf L)) fun k =>
      ⟨hR _, by rw [e, (hist_of_core (hS _).1).2, hSc], by rw [e]; exact hl _⟩
  have hs := k1.hist rfl
  refine ⟨_, Gap.isBest_of_hist hg (Gap.core_of_hist hs).1 fun s' h' =>
    k3.trans (csInf_le hb ⟨s', h', rfl⟩), by rw [(Gap.core_of_hist hs).2, k2], ?_⟩
  intro u p q v e1 hpq x x1 x2 hx he
  obtain ⟨r, r0, hr⟩ := count_const hx
  obtain ⟨k, p', q', ⟨w, w', e2⟩, e3, e4, d1, d2⟩ := (k4 p q ⟨u, v, e1⟩ hpq r r0).exists
  simp only [e] at e2
  -- the same meeting in a bin close by
  have g0 := sub_pos.2 (x1.trans x2)
  set θ := (x - p.1) / (q.1 - p.1) with hθ
  have t0 : 0 < θ := div_pos (sub_pos.2 x1) g0
  have t1 : θ < 1 := (div_lt_one g0).2 (by linarith)
  have ex : x = p.1 + θ * (q.1 - p.1) := by rw [hθ]; field_simp; ring
  have hlt : p'.1 < q'.1 := by
    have := (hSh (φ k)).chain
    rw [e2, List.isChain_append] at this
    exact (List.isChain_cons_cons.1 this.2.1).1.1
  have g1 := sub_pos.2 hlt
  set y := p'.1 + θ * (q'.1 - p'.1) with hy
  have hyx : |y - x| < r := by
    have : y - x = (1 - θ) * (p'.1 - p.1) + θ * (q'.1 - q.1) := by rw [hy, ex]; ring
    rw [this]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_mul, abs_of_pos t0, abs_of_pos (sub_pos.2 t1)]
    nlinarith [sub_pos.2 t1]
  obtain ⟨c1, c2, -⟩ := hr y hyx
  have h3 := hS (φ k)
  rw [e2] at h3
  refine no_meet (hf _) (hm _) hn h3 (by omega) (x := y) (by nlinarith) (by nlinarith) c1 ?_
  rw [c2, he, sl, sl, e3, e4, hy, ex]
  field_simp
  ring

end CantorBins.Stair
