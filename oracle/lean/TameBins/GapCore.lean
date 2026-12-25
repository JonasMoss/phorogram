module

public import TameBins.LinksMove

/-!
# Best histograms on the line are attained, if the end bins may be infinitely long

An infinitely long bin has the loss 0. So a histogram is given by its knots, and the count of the
first knot need not be 0 if the interval `D` is unbounded on the left. The first bin is then
infinitely long. The same holds on the right. We call such a list a *core*. Here are the definitions,
and limits of right parts of histograms (`rest_limit`). See `GapExist.lean` for the result.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Gap
open FreeCuts (Knot below upto loss binLoss height)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s : List Knot} {p q : Knot} {b b' : Prop}

/-- The list `p :: s` is the right part of a histogram. With `b` its last bin may be infinite. -/
structure Rest (b : Prop) (D : Set ℝ) (X : Fin n → ℝ) (p : Knot) (s : List Knot) : Prop where
  chain : Steps (p :: s)
  last : ((p :: s).getLast (by simp)).2 = n ∨ b
  place : ∀ z ∈ p :: s, z.1 ∈ D
  count : ∀ z ∈ p :: s, below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1

/-- The contents of the bins to the right of the first knot, with an infinite last bin. -/
def right (n : ℕ) : List Knot → List ℕ
  | [] => []
  | [p] => if p.2 < n then [n - p.2] else []
  | p :: q :: s => if p.2 < q.2 then (q.2 - p.2) :: right n (q :: s) else right n (q :: s)

/-- The contents of a core. -/
def cells (n : ℕ) : List Knot → List ℕ
  | [] => []
  | p :: s => if 0 < p.2 then p.2 :: right n (p :: s) else right n (p :: s)

/-- The knots of a histogram whose end bins may be infinite. -/
def IsCore (D : Set ℝ) (X : Fin n → ℝ) : List Knot → Prop
  | [] => False
  | p :: s => Rest (¬ BddAbove D) D X p s ∧ (p.2 = 0 ∨ ¬ BddBelow D)

/-- A core with the least loss. -/
def IsBest (f : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) (s : List Knot) : Prop :=
  IsCore D X s ∧ ∀ s', IsCore D X s' → loss f n s ≤ loss f n s'

/-! ## The right part -/

theorem Rest.mem (h : Rest b D X p s) : p.1 ∈ D := h.place p (by simp)

theorem Rest.cnt (h : Rest b D X p s) : below X p.1 ≤ p.2 ∧ p.2 ≤ upto X p.1 := h.count p (by simp)

theorem Rest.tail (h : Rest b D X p (q :: s)) : Rest b D X q s :=
  ⟨(List.isChain_cons_cons.1 h.chain).2, by simpa using h.last,
    fun z hz => h.place z (List.mem_cons_of_mem _ hz),
    fun z hz => h.count z (List.mem_cons_of_mem _ hz)⟩

theorem Rest.cons (h : Rest b D X q s) (h1 : p.1 < q.1) (h2 : p.2 ≤ q.2) (h3 : p.1 ∈ D)
    (h4 : below X p.1 ≤ p.2 ∧ p.2 ≤ upto X p.1) : Rest b D X p (q :: s) :=
  ⟨List.isChain_cons_cons.2 ⟨⟨h1, h2⟩, h.chain⟩, by simpa using h.last,
    fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ h3) (h.place z),
    fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ h4) (h.count z)⟩

theorem Rest.mono (h : Rest b D X p s) (hb : b → b') : Rest b' D X p s :=
  ⟨h.chain, h.last.imp_right hb, h.place, h.count⟩

theorem Rest.le (h : Rest b D X p s) : p.2 ≤ n :=
  (h.count p (by simp)).2.trans (FreeCuts.upto_le X _)

theorem Rest.sum (h : Rest False D X p s) : (contents (p :: s)).sum + p.2 = n :=
  (contents_sum s p h.chain).trans (h.last.resolve_right id)

theorem right_eq (h : ((p :: s).getLast (by simp)).2 = n) :
    right n (p :: s) = contents (p :: s) := by
  induction s generalizing p with
  | nil => simp at h; simp [right, contents, h]
  | cons q s ih => rw [right, contents, ih (by simpa using h)]

/-- The loss of the right part of a histogram is bounded below. -/
theorem rest_lower (hf : Density f) (n : ℕ) : ∃ C : ℝ, ∀ (X : Fin n → ℝ) (D : Set ℝ) p s,
    Rest False D X p s → -C ≤ loss f n (p :: s) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun X D p s _ => by rw [loss_zero]; simp⟩
  obtain ⟨C, hC, h⟩ := bin_lower hf hn
  have key (X : Fin n → ℝ) (D : Set ℝ) (s : List Knot) (p) (hs : Rest False D X p s) :
      -(C * ((n : ℝ) - p.2)) ≤ loss f n (p :: s) := by
    induction s generalizing p with
    | nil => have := hs.last; simp at this; simp [this, loss]
    | cons q s ih =>
      have hc := (List.isChain_cons_cons.1 hs.chain).1
      have h2 := ih q hs.tail
      rw [loss]
      rcases hc.2.eq_or_lt with he | hlt
      · rw [FreeCuts.binLoss_empty he, he]; simpa using h2
      · have h3 := h p q hc.1 hlt hs.tail.le
        have h4 : (p.2 : ℝ) + 1 ≤ q.2 := by exact_mod_cast hlt
        nlinarith
  refine ⟨C * n, fun X D p s hs => le_trans ?_ (key X D s p hs)⟩
  have : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
  nlinarith

theorem loss_nil (h : Steps (p :: s)) (hc : contents (p :: s) = []) : loss f n (p :: s) = 0 := by
  induction s generalizing p with
  | nil => rfl
  | cons q s ih =>
    have h1 := List.isChain_cons_cons.1 h
    rw [contents] at hc
    split_ifs at hc with h2
    rw [loss, ih h1.2 hc, FreeCuts.binLoss_empty (by omega), zero_add]

/-- Split off the first occupied bin. -/
theorem Rest.split (h : Rest False D X p s) {m : ℕ} {c : List ℕ} (hc : contents (p :: s) = m :: c) :
    0 < m ∧ ∃ (a b : ℝ) (s' : List Knot), p.1 ≤ a ∧ a < b ∧ a ∈ D ∧
      (below X a ≤ p.2 ∧ p.2 ≤ upto X a) ∧ Rest False D X (b, p.2 + m) s' ∧
      contents ((b, p.2 + m) :: s') = c ∧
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
      refine ⟨p.1, q.1, s, le_rfl, h1.1, h.place p (by simp), h.count p (by simp), ?_⟩
      rw [← e]
      exact ⟨h.tail, hc.2, rfl⟩
    · have h3 : p.2 = q.2 := by omega
      obtain ⟨a, b, s', k1, k2, k3, k4, k5, k6, k7⟩ := ih h.tail hc
      rw [h3]
      refine ⟨a, b, s', h1.1.le.trans k1, k2, k3, k4, k5, k6, ?_⟩
      rw [loss, FreeCuts.binLoss_empty h3, zero_add, k7]

/-! ## Limits of bins -/

/-- A sequence that is bounded below has a convergent subsequence, or tends to infinity. -/
theorem exists_limit {x : ℕ → ℝ} {A : ℝ} (h : ∀ k, A ≤ x k) :
    Tendsto x atTop atTop ∨ ∃ (φ : ℕ → ℕ) (x₀ : ℝ), StrictMono φ ∧
      Tendsto (fun k => x (φ k)) atTop (𝓝 x₀) := by
  by_cases ht : Tendsto x atTop atTop
  · exact .inl ht
  · rw [tendsto_atTop] at ht
    push Not at ht
    obtain ⟨B, hB⟩ := ht
    obtain ⟨x₀, -, φ, hφ, hl⟩ := (isCompact_Icc (a := A) (b := B)).tendsto_subseq' (x := x)
      (hB.mono fun k hk => ⟨h k, hk.le⟩)
    exact .inr ⟨φ, x₀, hφ, hl⟩

/-- A bin is an average minus twice a mass. -/
theorem bin_eq (f : ℝ → ℝ) (n : ℕ) (p q : Knot) (h : p.1 < q.1) : binLoss f n p q =
    (q.1 - p.1)⁻¹ * (((q.2 : ℝ) - p.2) / n * (((q.2 : ℝ) - p.2) / n - 2 * ∫ x in p.1..q.1, f x)) := by
  have : q.1 - p.1 ≠ 0 := (sub_pos.2 h).ne'
  unfold binLoss height
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · field_simp

/-- The loss of a bin tends to infinity if the length tends to zero. -/
theorem bin_short (hf : Density f) (hn : 0 < n) {i j : ℕ} (hij : i < j) {a b : ℕ → ℝ} {t : ℝ}
    (ha : Tendsto a atTop (𝓝 t)) (hb : Tendsto b atTop (𝓝 t)) (hab : ∀ k, a k < b k) :
    Tendsto (fun k => binLoss f n (a k, i) (b k, j)) atTop atTop := by
  have hd : 0 < ((j : ℝ) - i) / n :=
    div_pos (sub_pos.2 (by exact_mod_cast hij)) (by exact_mod_cast hn)
  have h1 : Tendsto (fun k => (b k - a k)⁻¹) atTop atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using hb.sub ha, ?_⟩)
    exact .of_forall fun k => sub_pos.2 (hab k)
  have h2 := (tendsto_mass hf.integrable t t).comp (ha.prodMk_nhds hb)
  rw [intervalIntegral.integral_same] at h2
  have h3 := (((h2.const_mul 2).const_sub (((j : ℝ) - i) / n)).const_mul (((j : ℝ) - i) / n))
  refine (h1.atTop_mul_pos (by simpa using mul_pos hd hd) h3).congr fun k => ?_
  rw [bin_eq f n _ _ (hab k)]; rfl

/-- The loss of a bin tends to zero if the length tends to infinity. -/
theorem bin_long (hf : Density f) (i j : ℕ) {a b : ℕ → ℝ} (hab : ∀ k, a k < b k)
    (h : Tendsto (fun k => b k - a k) atTop atTop) :
    Tendsto (fun k => binLoss f n (a k, i) (b k, j)) atTop (𝓝 0) := by
  set d := ((j : ℝ) - i) / n
  have h1 := (tendsto_inv_atTop_zero.comp h).mul_const (|d| * (|d| + 2))
  rw [zero_mul] at h1
  refine squeeze_zero_norm (fun k => ?_) h1
  have h2 := hf.mass_nonneg (hab k).le
  have h3 := hf.mass_le_one (hab k).le
  have h4 : 0 < b k - a k := sub_pos.2 (hab k)
  rw [bin_eq f n _ _ (hab k), Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.2 h4)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (inv_pos.2 h4).le
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_of_nonneg (by positivity)]; linarith

theorem below_le_bound (X : Fin n → ℝ) : ∃ M : ℝ, ∀ t, below X t < n → t ≤ M := by
  obtain ⟨M, hM⟩ := (finite_range X).bddAbove
  refine ⟨M, fun t ht => ?_⟩
  by_contra! hc
  refine absurd ht (not_lt.2 (le_of_eq ?_))
  rw [below, Finset.filter_true_of_mem fun i _ => (hM ⟨i, rfl⟩).trans_lt hc]; simp

theorem upto_ge_bound (X : Fin n → ℝ) : ∃ M : ℝ, ∀ t, 0 < upto X t → M ≤ t := by
  obtain ⟨M, hM⟩ := (finite_range X).bddBelow
  refine ⟨M, fun t ht => ?_⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.1 ht
  exact (hM ⟨i, rfl⟩).trans (Finset.mem_filter.1 hi).2

theorem count_limit {t : ℕ → ℝ} {t₀ : ℝ} {i : ℕ} (ht : Tendsto t atTop (𝓝 t₀))
    (h : ∀ k, below X (t k) ≤ i ∧ i ≤ upto X (t k)) : below X t₀ ≤ i ∧ i ≤ upto X t₀ :=
  ⟨(FreeCuts.closed_below X i).mem_of_tendsto ht (.of_forall fun k => (h k).1),
    (FreeCuts.closed_upto X i).mem_of_tendsto ht (.of_forall fun k => (h k).2)⟩

/-- **Limits of right parts.** The last bin of the limit may be infinite. -/
theorem rest_limit (hf : Density f) (hD : IsClosed D) (hn : 0 < n) (c : List ℕ) :
    ∀ (i : ℕ) (t v : ℕ → ℝ) (t₀ v₀ : ℝ), Tendsto t atTop (𝓝 t₀) → Tendsto v atTop (𝓝 v₀) →
      (∀ k, ∃ s, Rest False D X (t k, i) s ∧ contents ((t k, i) :: s) = c ∧
        loss f n ((t k, i) :: s) ≤ v k) →
      ∃ s, Rest (¬ BddAbove D) D X (t₀, i) s ∧ right n ((t₀, i) :: s) = c ∧
        loss f n ((t₀, i) :: s) ≤ v₀ := by
  obtain ⟨C, hC⟩ := rest_lower hf n
  obtain ⟨M, hM⟩ := below_le_bound X
  induction c with
  | nil =>
    intro i t v t₀ v₀ ht hv h
    choose s hs hc hl using h
    have hi : i = n := by simpa [hc 0] using (hs 0).sum
    subst hi
    refine ⟨[], ⟨by simp, .inl rfl, ?_, ?_⟩, by simp [right], ?_⟩
    · simpa using hD.mem_of_tendsto ht (.of_forall fun k => (hs k).mem)
    · simpa using count_limit ht fun k => (hs k).cnt
    · refine ge_of_tendsto hv (.of_forall fun k => ?_)
      have := hl k
      rwa [loss_nil (hs k).chain (hc k)] at this
  | cons m c ih =>
    intro i t v t₀ v₀ ht hv h
    choose s hs hc hl using h
    have hm := (Rest.split (f := f) (hs 0) (hc 0)).1
    choose a b s' h1 h2 h3 h4 h5 h6 h7 using fun k => (Rest.split (f := f) (hs k) (hc k)).2
    simp only at h1 h4 h5 h6 h7
    have hin : i < n := by have := (h5 0).le; simp only at this; omega
    have hD₀ : t₀ ∈ D := hD.mem_of_tendsto ht (.of_forall fun k => (hs k).mem)
    have hX₀ := count_limit ht fun k => (hs k).cnt
    obtain ⟨T, hT⟩ := ht.bddBelow_range
    have hTa (k) : T ≤ a k := (hT ⟨k, rfl⟩).trans (h1 k)
    have haM (k) : a k ≤ M := hM _ ((h4 k).1.trans_lt hin)
    obtain ⟨a₀, -, φ, hφ, la⟩ := isCompact_Icc.tendsto_subseq fun k => ⟨hTa k, haM k⟩
    have ht₀ : t₀ ≤ a₀ := le_of_tendsto_of_tendsto' (ht.comp hφ.tendsto_atTop) la fun k => h1 _
    have haD : a₀ ∈ D := hD.mem_of_tendsto la (.of_forall fun k => h3 _)
    have haX := count_limit la fun k => h4 (φ k)
    -- an empty bin in front, if needed
    have front {s₁ : List Knot} {v₁ : ℝ} (k1 : Rest (¬ BddAbove D) D X (a₀, i) s₁)
        (k2 : right n ((a₀, i) :: s₁) = m :: c) (k3 : loss f n ((a₀, i) :: s₁) ≤ v₁) :
        ∃ s, Rest (¬ BddAbove D) D X (t₀, i) s ∧ right n ((t₀, i) :: s) = m :: c ∧
          loss f n ((t₀, i) :: s) ≤ v₁ := by
      rcases ht₀.eq_or_lt with rfl | hlt
      · exact ⟨s₁, k1, k2, k3⟩
      · refine ⟨_, k1.cons hlt le_rfl hD₀ hX₀, by rw [right]; simpa using k2, ?_⟩
        rw [loss, FreeCuts.binLoss_empty (by rfl), zero_add]; exact k3
    rcases exists_limit (x := fun k => b (φ k)) (A := T) fun k => (hTa _).trans (h2 _).le with
      hb | ⟨ψ, b₀, hψ, lb⟩
    · -- an infinite bin
      have him : i + m = n := by
        refine le_antisymm (h5 0).le ?_
        obtain ⟨k, hk⟩ := (hb.eventually_gt_atTop M).exists
        by_contra! hc'
        exact absurd (hM _ ((h5 (φ k)).cnt.1.trans_lt hc')) (not_le.2 hk)
      have hcn : c = [] := by
        have := (h5 0).sum
        rw [h6 0] at this
        have hp := contents_pos ((b 0, i + m) :: s' 0)
        rw [h6 0] at hp
        cases c with
        | nil => rfl
        | cons x c =>
          have := hp x (by simp)
          simp only [List.sum_cons] at *; omega
      subst hcn
      have hbd : ¬ BddAbove D := fun ⟨B, hB⟩ => by
        obtain ⟨k, hk⟩ := (hb.eventually_gt_atTop B).exists
        exact absurd (hB (h5 (φ k)).mem) (not_le.2 hk)
      refine front (s₁ := []) ⟨by simp, .inr hbd, by simpa using haD, by simpa using haX⟩ ?_ ?_
      · simp only [right, hin, ite_true]; congr 1; omega
      · have l1 := bin_long (n := n) hf i (i + m) (a := fun k => a (φ k)) (b := fun k => b (φ k))
          (fun k => h2 _) (tendsto_atTop_mono (fun k => sub_le_sub_left (haM _) _)
            (tendsto_atTop_add_const_right _ (-M) hb))
        refine le_of_tendsto_of_tendsto' l1 (hv.comp hφ.tendsto_atTop) fun k => ?_
        have := hl (φ k)
        rwa [h7, loss_nil (h5 _).chain (h6 _), add_zero] at this
    · have la' := la.comp hψ.tendsto_atTop
      have lv := hv.comp (hφ.comp hψ).tendsto_atTop
      have hle (k) : binLoss f n (a (φ (ψ k)), i) (b (φ (ψ k)), i + m) +
          loss f n ((b (φ (ψ k)), i + m) :: s' (φ (ψ k))) ≤ v (φ (ψ k)) := h7 _ ▸ hl _
      have hab : a₀ < b₀ := by
        refine lt_of_le_of_ne (le_of_tendsto_of_tendsto' la' lb fun k => (h2 _).le) ?_
        rintro rfl
        have l1 := bin_short hf hn (i := i) (j := i + m) (by omega) la' lb fun k => h2 _
        obtain ⟨k, k1, k2⟩ := ((l1.eventually_gt_atTop (v₀ + 1 + C)).and
          (lv.eventually_lt_const (lt_add_one v₀))).exists
        have := hC _ _ _ _ (h5 (φ (ψ k)))
        have := hle k
        simp only [Function.comp] at k1 k2; linarith
      have l1 := (tendsto_bin (n := n) hf.integrable (p := (a₀, i)) (q := (b₀, i + m)) hab).comp
        (la'.prodMk_nhds lb)
      obtain ⟨s₁, k1, k2, k3⟩ := ih (i + m) _ _ b₀ _ lb (lv.sub l1) fun k =>
        ⟨s' (φ (ψ k)), h5 _, h6 _, by have := hle k; simp only [Function.comp]; linarith⟩
      refine front (k1.cons hab (by simp) haD haX) ?_ ?_
      · rw [right, k2]; simp [hm]
      · rw [loss]; linarith

end TameBins.Gap
