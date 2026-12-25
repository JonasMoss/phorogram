module

public import TameBins.GapAgree

/-!
# Limits of parts of histograms

`seg_limit`: lists of knots from `p k` to `q k` with bounded losses have a limit, if the end places
converge. So the least loss between two given knots is attained (`seg_exists`). The proof is that of
`rest_limit`, without infinite bins.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Gap
open FreeCuts (Knot below upto loss binLoss)
open Rigid (IsSeg)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {A : Set Knot} {s s' : List Knot}
  {p q z : Knot}

theorem seg_tail (h : IsSeg A p q (p :: z :: s)) : IsSeg A z q (z :: s) :=
  ⟨(List.isChain_cons_cons.1 h.chain).2, rfl, by simpa using h.last,
    fun x hx => h.mem x (List.mem_cons_of_mem _ hx)⟩

theorem seg_cons (h : IsSeg A z q (z :: s)) (hp : p ∈ A) (h1 : p.1 < z.1) (h2 : p.2 ≤ z.2) :
    IsSeg A p q (p :: z :: s) :=
  ⟨List.isChain_cons_cons.2 ⟨⟨h1, h2⟩, h.chain⟩, rfl, by simpa using h.last,
    fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ hp) (h.mem x)⟩

theorem seg_one (hp : p ∈ A) : IsSeg A p p [p] := ⟨by simp, rfl, rfl, by simpa using hp⟩

/-- The end knot is the last one. -/
theorem seg_le : ∀ {s : List Knot} {p : Knot}, IsSeg A p q (p :: s) → p.1 ≤ q.1 ∧ p.2 ≤ q.2
  | [], p, h => by have := h.last; simp at this; subst this; exact ⟨le_rfl, le_rfl⟩
  | z :: s, p, h => by
    have h1 := (List.isChain_cons_cons.1 h.chain).1
    have h2 := seg_le (seg_tail h)
    exact ⟨h1.1.le.trans h2.1, h1.2.trans h2.2⟩

theorem seg_sum (h : IsSeg A p q (p :: s)) : (contents (p :: s)).sum + p.2 = q.2 := by
  rw [contents_sum s p h.chain]
  have := h.last
  rw [List.getLast?_eq_some_getLast (by simp), Option.some_inj] at this
  rw [this]

theorem seg_lower (hf : Density f) (n : ℕ) : ∃ C : ℝ, ∀ (X : Fin n → ℝ) (D : Set ℝ) (q p) s,
    IsSeg (knots D X) p q (p :: s) → -C ≤ loss f n (p :: s) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun X D q p s _ => by rw [loss_zero]; simp⟩
  obtain ⟨C, hC, h⟩ := bin_lower hf hn
  have key (X : Fin n → ℝ) (D : Set ℝ) (q : Knot) (s : List Knot) (p)
      (hs : IsSeg (knots D X) p q (p :: s)) :
      -(C * ((q.2 : ℝ) - p.2)) ≤ loss f n (p :: s) := by
    induction s generalizing p with
    | nil => have := hs.last; simp at this; simp [this, loss]
    | cons z s ih =>
      have hc := (List.isChain_cons_cons.1 hs.chain).1
      have h2 := ih z (seg_tail hs)
      rw [loss]
      rcases hc.2.eq_or_lt with he | hlt
      · rw [FreeCuts.binLoss_empty he, he]; simpa using h2
      · have h3 := h p z hc.1 hlt ((hs.mem z (by simp)).2.2.trans (FreeCuts.upto_le X _))
        have h4 : (p.2 : ℝ) + 1 ≤ z.2 := by exact_mod_cast hlt
        nlinarith
  refine ⟨C * n, fun X D q p s hs => le_trans ?_ (key X D q s p hs)⟩
  have h1 : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
  have h2 : (q.2 : ℝ) ≤ n := by
    exact_mod_cast (hs.mem q (List.mem_of_getLast? hs.last)).2.2.trans (FreeCuts.upto_le X _)
  nlinarith

/-- Split off the first occupied bin. -/
theorem seg_split (h : IsSeg A p q (p :: s)) {m : ℕ} {c : List ℕ}
    (hc : contents (p :: s) = m :: c) :
    0 < m ∧ ∃ (a b : ℝ) (s' : List Knot), p.1 ≤ a ∧ a < b ∧ (a, p.2) ∈ A ∧
      IsSeg A (b, p.2 + m) q ((b, p.2 + m) :: s') ∧ contents ((b, p.2 + m) :: s') = c ∧
      loss f n (p :: s) = binLoss f n (a, p.2) (b, p.2 + m) + loss f n ((b, p.2 + m) :: s') := by
  refine ⟨contents_pos _ m (by rw [hc]; simp), ?_⟩
  induction s generalizing p with
  | nil => simp [contents] at hc
  | cons z s ih =>
    have h1 := (List.isChain_cons_cons.1 h.chain).1
    rw [contents] at hc
    split_ifs at hc with h2
    · simp only [List.cons.injEq] at hc
      have e : z = (z.1, p.2 + m) := by ext <;> simp; omega
      refine ⟨p.1, z.1, s, le_rfl, h1.1, h.mem p (by simp), ?_⟩
      rw [← e]
      exact ⟨seg_tail h, hc.2, rfl⟩
    · have h3 : p.2 = z.2 := by omega
      obtain ⟨a, b, s', k1, k2, k3, k5, k6, k7⟩ := ih (seg_tail h) hc
      rw [h3]
      refine ⟨a, b, s', h1.1.le.trans k1, k2, k3, k5, k6, ?_⟩
      rw [loss, FreeCuts.binLoss_empty h3, zero_add, k7]

theorem knots_limit (hD : IsClosed D) {t : ℕ → ℝ} {t₀ : ℝ} {i : ℕ} (ht : Tendsto t atTop (𝓝 t₀))
    (h : ∀ k, (t k, i) ∈ knots D X) : (t₀, i) ∈ knots D X :=
  ⟨hD.mem_of_tendsto ht (.of_forall fun k => (h k).1), count_limit ht fun k => (h k).2⟩

/-- Limits of lists with the same contents. -/
theorem seg_limit' (hf : Density f) (hD : IsClosed D) (hn : 0 < n) (N : ℕ) (c : List ℕ) :
    ∀ (i : ℕ) (t r v : ℕ → ℝ) (t₀ r₀ v₀ : ℝ), Tendsto t atTop (𝓝 t₀) → Tendsto r atTop (𝓝 r₀) →
      Tendsto v atTop (𝓝 v₀) →
      (∀ k, ∃ s, IsSeg (knots D X) (t k, i) (r k, N) ((t k, i) :: s) ∧
        contents ((t k, i) :: s) = c ∧ loss f n ((t k, i) :: s) ≤ v k) →
      ∃ s, IsSeg (knots D X) (t₀, i) (r₀, N) ((t₀, i) :: s) ∧ loss f n ((t₀, i) :: s) ≤ v₀ := by
  obtain ⟨C, hC⟩ := seg_lower hf n
  induction c with
  | nil =>
    intro i t r v t₀ r₀ v₀ ht hr hv h
    choose s hs hc hl using h
    have hi : i = N := by simpa [hc 0] using seg_sum (hs 0)
    subst hi
    have h0 := knots_limit hD (i := i) ht fun k => (hs k).mem _ (by simp)
    have h1 := knots_limit hD hr fun k => (hs k).mem _ (List.mem_of_getLast? (hs k).last)
    have h2 : 0 ≤ v₀ := ge_of_tendsto hv (.of_forall fun k => by
      have := hl k; rwa [loss_nil (hs k).chain (hc k)] at this)
    rcases (le_of_tendsto_of_tendsto' ht hr fun k => (seg_le (hs k)).1).eq_or_lt with rfl | hlt
    · exact ⟨[], seg_one h0, by simpa [loss] using h2⟩
    · refine ⟨[(r₀, i)], seg_cons (seg_one h1) h0 hlt le_rfl, ?_⟩
      rw [loss, FreeCuts.binLoss_empty (by rfl), zero_add]; simpa [loss] using h2
  | cons m c ih =>
    intro i t r v t₀ r₀ v₀ ht hr hv h
    choose s hs hc hl using h
    have hm := (seg_split (f := f) (n := n) (hs 0) (hc 0)).1
    choose a b s' h1 h2 h3 h5 h6 h7 using fun k =>
      (seg_split (f := f) (n := n) (hs k) (hc k)).2
    simp only at h1 h3 h5 h6 h7
    have hD₀ := knots_limit hD (i := i) ht fun k => (hs k).mem _ (by simp)
    obtain ⟨T, hT⟩ := ht.bddBelow_range
    obtain ⟨M, hM⟩ := hr.bddAbove_range
    have hTa (k) : T ≤ a k := (hT ⟨k, rfl⟩).trans (h1 k)
    have hbM (k) : b k ≤ M := (seg_le (h5 k)).1.trans (hM ⟨k, rfl⟩)
    obtain ⟨a₀, -, φ, hφ, la⟩ := isCompact_Icc.tendsto_subseq fun k =>
      ⟨hTa k, (h2 k).le.trans (hbM k)⟩
    obtain ⟨b₀, -, ψ, hψ, lb⟩ := isCompact_Icc.tendsto_subseq (x := fun k => b (φ k)) fun k =>
      ⟨(hTa _).trans (h2 _).le, hbM _⟩
    have ht₀ : t₀ ≤ a₀ := le_of_tendsto_of_tendsto' (ht.comp hφ.tendsto_atTop) la fun k => h1 _
    have haD := knots_limit hD la fun k => h3 (φ k)
    have la' := la.comp hψ.tendsto_atTop
    have lv := hv.comp (hφ.comp hψ).tendsto_atTop
    have hle (k) : binLoss f n (a (φ (ψ k)), i) (b (φ (ψ k)), i + m) +
        loss f n ((b (φ (ψ k)), i + m) :: s' (φ (ψ k))) ≤ v (φ (ψ k)) := h7 _ ▸ hl _
    have hab : a₀ < b₀ := by
      refine lt_of_le_of_ne (le_of_tendsto_of_tendsto' la' lb fun k => (h2 _).le) ?_
      rintro rfl
      have l1 := bin_short hf hn (i := i) (j := i + m) (by omega) la' lb fun k => h2 _
      obtain ⟨k, k1, k2⟩ := ((l1.eventually_gt_atTop (v₀ + 1 + C)).and
        (lv.eventually_lt_const (lt_add_one v₀))).exists
      have := hC _ _ _ _ _ (h5 (φ (ψ k)))
      have := hle k
      simp only [Function.comp] at k1 k2; linarith
    have l1 := (tendsto_bin (n := n) hf.integrable (p := (a₀, i)) (q := (b₀, i + m)) hab).comp
      (la'.prodMk_nhds lb)
    obtain ⟨s₁, k1, k3⟩ := ih (i + m) _ _ _ b₀ r₀ _ lb (hr.comp (hφ.comp hψ).tendsto_atTop)
      (lv.sub l1) fun k =>
      ⟨s' (φ (ψ k)), h5 _, h6 _, by have := hle k; simp only [Function.comp]; linarith⟩
    have k4 := seg_cons k1 haD hab (by simp)
    rcases ht₀.eq_or_lt with rfl | hlt
    · exact ⟨_, k4, by rw [loss]; linarith⟩
    · refine ⟨_, seg_cons k4 hD₀ hlt le_rfl, ?_⟩
      rw [loss, FreeCuts.binLoss_empty (by rfl), zero_add, loss]; linarith

/-- **Limits of parts of histograms.** -/
theorem seg_limit (hf : Density f) (hD : IsClosed D) (hn : 0 < n) {N i : ℕ} {t r v : ℕ → ℝ}
    {t₀ r₀ v₀ : ℝ} (ht : Tendsto t atTop (𝓝 t₀)) (hr : Tendsto r atTop (𝓝 r₀))
    (hv : Tendsto v atTop (𝓝 v₀))
    (h : ∀ k, ∃ s, IsSeg (knots D X) (t k, i) (r k, N) s ∧ loss f n s ≤ v k) :
    ∃ s, IsSeg (knots D X) (t₀, i) (r₀, N) s ∧ loss f n s ≤ v₀ := by
  have h' (k) : ∃ s, IsSeg (knots D X) (t k, i) (r k, N) ((t k, i) :: s) ∧
      loss f n ((t k, i) :: s) ≤ v k := by
    obtain ⟨s, h1, h2⟩ := h k
    obtain ⟨s, rfl⟩ := List.head?_eq_some_iff.1 h1.first
    exact ⟨s, h1, h2⟩
  choose s hs hl using h'
  have hfin : (range fun k => contents ((t k, i) :: s k)).Finite := by
    refine ((finite_Iic n).biUnion fun j _ => finite_lists j).subset ?_
    rintro _ ⟨k, rfl⟩
    have h1 := seg_sum (hs k)
    have h2 := ((hs k).mem _ (List.mem_of_getLast? (hs k).last)).2.2.trans (FreeCuts.upto_le X _)
    simp only at h1 h2
    exact mem_biUnion (show (contents ((t k, i) :: s k)).sum ∈ Iic n by simp only [mem_Iic]; omega)
      ⟨contents_pos _, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, ∃ᶠ k in atTop, contents ((t k, i) :: s k) = c := by
    by_contra! hno
    have h1 := (eventually_all_finite hfin).2 fun c _ => hno c
    obtain ⟨k, hk⟩ := h1.exists
    exact hk _ ⟨k, rfl⟩ rfl
  obtain ⟨φ, hφ, hφc⟩ := extraction_of_frequently_atTop hc
  have l := hφ.tendsto_atTop
  obtain ⟨s₀, h1, h2⟩ := seg_limit' hf hD hn N c i _ _ _ t₀ r₀ v₀ (ht.comp l) (hr.comp l)
    (hv.comp l) fun k => ⟨s (φ k), hs _, hφc k, hl _⟩
  exact ⟨_, h1, h2⟩

/-- **The least loss between two knots is attained.** -/
theorem seg_exists (hf : Density f) (hD : IsClosed D) (hn : 0 < n)
    (h : IsSeg (knots D X) p q s) : ∃ s', Rigid.IsBest f n (knots D X) p q s' := by
  obtain ⟨C, hC⟩ := seg_lower hf n
  let S : Set ℝ := loss f n '' {s | IsSeg (knots D X) p q s}
  have hb : BddBelow S := ⟨-C, by
    rintro _ ⟨s, h, rfl⟩
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.first
    exact hC X D _ _ _ h⟩
  have hv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨s', h1, h2⟩ := seg_limit (X := X) (i := p.2) (N := q.2) hf hD hn
    (tendsto_const_nhds (x := p.1)) (tendsto_const_nhds (x := q.1)) (hv.const_add (sInf S))
    fun k => by
      obtain ⟨_, ⟨s, h1, rfl⟩, h2⟩ := exists_lt_of_csInf_lt (s := S) ⟨_, s, h, rfl⟩
        (lt_add_of_pos_right (sInf S) (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity))
      exact ⟨s, h1, h2.le⟩
  exact ⟨s', h1, fun s'' h'' => by
    rw [add_zero] at h2; exact h2.trans (csInf_le hb ⟨s'', h'', rfl⟩)⟩

end TameBins.Gap
