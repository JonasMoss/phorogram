module

public import TameBins.GapCore

/-!
# The best contents are the contents of the best cores

A core is a list of knots whose end bins may be infinitely long, see `GapCore.lean`. For every
density and every closed interval `D`, the contents in `best f D X` are exactly the contents of the
cores with the least loss: `exists_core` and `IsBest.mem_best`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Gap
open FreeCuts (Knot below upto loss binLoss height)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s : List Knot} {p q : Knot}

/-! ## Cores and histograms -/

theorem IsCore.exists_cons (h : IsCore D X s) : ∃ p t, s = p :: t ∧ Rest (¬ BddAbove D) D X p t ∧
    (p.2 = 0 ∨ ¬ BddBelow D) := by
  cases s with
  | nil => exact h.elim
  | cons p t => exact ⟨p, t, rfl, h⟩

/-- A histogram is a core with the same contents. -/
theorem core_of_hist (h : IsHist D X s) : IsCore D X s ∧ cells n s = contents s := by
  obtain ⟨p, t, rfl, h0, h1⟩ := h.exists_cons
  exact ⟨⟨⟨h.chain, .inl h1, h.place, h.count⟩, .inl h0⟩, by simp [cells, h0, right_eq h1]⟩

theorem bin_le (hf : Density f) (h : p.1 < q.1) (h1 : p.2 ≤ q.2) (h2 : q.2 ≤ n) :
    binLoss f n p q ≤ (q.1 - p.1)⁻¹ := by
  rw [bin_eq f n p q h]
  have h3 := hf.mass_nonneg h.le
  have h4 : (0 : ℝ) < (q.1 - p.1)⁻¹ := inv_pos.2 (sub_pos.2 h)
  have h1' : (p.2 : ℝ) ≤ q.2 := by exact_mod_cast h1
  have h2' : (q.2 : ℝ) ≤ n := by exact_mod_cast h2
  have h5 : 0 ≤ ((q.2 : ℝ) - p.2) / n := div_nonneg (by linarith) (by positivity)
  have h6 : ((q.2 : ℝ) - p.2) / n ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) p.2]) (by positivity)
  calc _ ≤ (q.1 - p.1)⁻¹ * 1 := mul_le_mul_of_nonneg_left (by nlinarith) h4.le
    _ = _ := mul_one _

theorem below_eq_zero {M t : ℝ} (hM : ∀ t, 0 < upto X t → M ≤ t) (h : t < M) : below X t = 0 := by
  by_contra! hc
  exact absurd (hM t ((Nat.pos_of_ne_zero hc).trans_le (FreeCuts.below_le_upto X t))) (not_le.2 h)

theorem upto_eq {M t : ℝ} (hM : ∀ t, below X t < n → t ≤ M) (h : M < t) : upto X t = n := by
  refine le_antisymm (FreeCuts.upto_le X t) ?_
  by_contra! hc
  exact absurd (hM t ((FreeCuts.below_le_upto X t).trans_lt hc)) (not_le.2 h)

/-- The infinite last bin can be made finite, at a small cost. -/
theorem Rest.realize (hf : Density f) (h : Rest (¬ BddAbove D) D X p s) {ε : ℝ} (hε : 0 < ε) :
    ∃ s', Rest False D X p s' ∧ contents (p :: s') = right n (p :: s) ∧
      loss f n (p :: s') ≤ loss f n (p :: s) + ε := by
  induction s generalizing p with
  | nil =>
    rcases h.le.eq_or_lt with e | e
    · exact ⟨[], ⟨h.chain, .inl e, h.place, h.count⟩, by simp [contents, right, e],
        by simp [loss, hε.le]⟩
    have hD : ¬ BddAbove D := h.last.resolve_left (by simpa using e.ne)
    obtain ⟨M, hM⟩ := below_le_bound X
    obtain ⟨r, hr, hr'⟩ := not_bddAbove_iff.1 hD (max M (p.1 + ε⁻¹))
    have h1 := (le_max_right _ _).trans_lt hr'
    have h2 := upto_eq hM ((le_max_left _ _).trans_lt hr')
    have h3 : p.1 < r := (lt_add_of_pos_right _ (inv_pos.2 hε)).trans h1
    refine ⟨[(r, n)], Rest.cons ⟨by simp, .inl rfl, by simpa using hr, ?_⟩ h3 e.le
      h.mem h.cnt, by simp [contents, right, e], ?_⟩
    · simpa [h2] using (FreeCuts.below_le_upto X r).trans (FreeCuts.upto_le X r)
    · have h4 := bin_le hf (p := p) (q := (r, n)) h3 e.le le_rfl
      have h5 : (r - p.1)⁻¹ ≤ ε := inv_le_of_inv_le₀ hε (by linarith)
      simp only [loss]; simp only at h4; linarith
  | cons q s ih =>
    obtain ⟨s', h1, h2, h3⟩ := ih h.tail
    have h4 := (List.isChain_cons_cons.1 h.chain).1
    refine ⟨q :: s', h1.cons h4.1 h4.2 h.mem h.cnt, ?_, ?_⟩
    · rw [contents, right, h2]
    · rw [loss, loss]; linarith

theorem Rest.hist (h : Rest False D X p s) (h0 : p.2 = 0) : IsHist D X (p :: s) :=
  ⟨h.chain, ⟨p, rfl, h0⟩, ⟨_, List.getLast?_eq_some_getLast (by simp), h.last.resolve_right id⟩,
    h.place, h.count⟩

/-- **A core is a limit of histograms** with the same contents. -/
theorem IsCore.realize (hf : Density f) (h : IsCore D X s) {ε : ℝ} (hε : 0 < ε) :
    ∃ s', IsHist D X s' ∧ contents s' = cells n s ∧ loss f n s' ≤ loss f n s + ε := by
  obtain ⟨p, t, rfl, h1, h2⟩ := h.exists_cons
  obtain ⟨t', k1, k2, k3⟩ := h1.realize hf (half_pos hε)
  rcases Nat.eq_zero_or_pos p.2 with h0 | h0
  · exact ⟨p :: t', k1.hist h0, by simp [cells, h0, k2], by linarith⟩
  obtain ⟨M, hM⟩ := upto_ge_bound X
  obtain ⟨r, hr, hr'⟩ := not_bddBelow_iff.1 (h2.resolve_left h0.ne') (min M (p.1 - (ε / 2)⁻¹))
  have h3 := hr'.trans_le (min_le_right _ _)
  have h4 := below_eq_zero hM (hr'.trans_le (min_le_left _ _))
  have h5 : r < p.1 := h3.trans (sub_lt_self _ (inv_pos.2 (half_pos hε)))
  refine ⟨(r, 0) :: p :: t', (k1.cons (p := (r, 0)) h5 (Nat.zero_le _) hr (by simp [h4])).hist rfl,
    by simp [contents, cells, h0, k2], ?_⟩
  have h6 := bin_le hf (p := (r, 0)) (q := p) h5 (Nat.zero_le _) k1.le
  have h7 : (p.1 - r)⁻¹ ≤ ε / 2 := inv_le_of_inv_le₀ (half_pos hε) (by linarith)
  rw [loss]; simp only at h6; linarith

/-- To have the least loss of all cores it is enough to compare with histograms. -/
theorem isBest_of_hist (hf : Density f) (h : IsCore D X s)
    (h1 : ∀ s', IsHist D X s' → loss f n s ≤ loss f n s') : IsBest f D X s := by
  refine ⟨h, fun s' h' => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨t, k1, -, k3⟩ := h'.realize hf hε
  exact (h1 t k1).trans k3

/-- The contents of a best core are best contents. -/
theorem IsBest.mem_best (hf : Density f) (h : IsBest f D X s) : cells n s ∈ best f D X := by
  intro ε hε
  obtain ⟨t, k1, k2, k3⟩ := h.1.realize hf hε
  refine ⟨t, ⟨k1, fun s' h' => k3.trans ?_⟩, k2⟩
  linarith [h.2 s' (core_of_hist h').1]

/-- If `D` is the line there are histograms with a negative loss. -/
theorem exists_neg (hf : Density f) (h1 : ¬ BddBelow D) (h2 : ¬ BddAbove D) (hn : 0 < n)
    (X : Fin n → ℝ) : ∃ s, IsHist D X s ∧ loss f n s < 0 := by
  have hl : ∀ᶠ R : ℝ in atTop, 1 / 2 < ∫ x in -R..R, f x := by
    have := intervalIntegral_tendsto_integral hf.integrable tendsto_neg_atTop_atBot tendsto_id
    rw [hf.total] at this
    exact this.eventually_const_lt (by norm_num)
  obtain ⟨M, hM⟩ := below_le_bound X
  obtain ⟨m, hm⟩ := upto_ge_bound X
  obtain ⟨R, h3, h4⟩ := (hl.and (eventually_gt_atTop 0)).exists
  obtain ⟨a, ha, ha'⟩ := not_bddBelow_iff.1 h1 (min m (-R))
  obtain ⟨b, hb, hb'⟩ := not_bddAbove_iff.1 h2 (max M R)
  have h5 := below_eq_zero hm (ha'.trans_le (min_le_left _ _))
  have h6 := upto_eq hM ((le_max_left _ _).trans_lt hb')
  have h7 : a < -R := ha'.trans_le (min_le_right _ _)
  have h8 : R < b := (le_max_right _ _).trans_lt hb'
  have hab : a < b := by linarith
  refine ⟨[(a, 0), (b, n)], ⟨by simp [hab], ⟨_, rfl, rfl⟩, ⟨(b, n), rfl, rfl⟩, ?_, ?_⟩, ?_⟩
  · simp [ha, hb]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨h5.le, Nat.zero_le _⟩
    · exact ⟨(FreeCuts.below_le_upto X b).trans (FreeCuts.upto_le X b), h6.ge⟩
  · have h9 : ∫ x in -R..R, f x ≤ ∫ x in a..b, f x :=
      intervalIntegral.integral_mono_interval h7.le (by linarith) h8.le
        (.of_forall hf.nonneg) hf.integrable.intervalIntegrable
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [show loss f n [(a, 0), (b, n)] = binLoss f n (a, 0) (b, n) by simp [loss],
      bin_eq f n _ _ hab]
    simp only [Nat.cast_zero, sub_zero, div_self hn', one_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.2 (sub_pos.2 hab)) (by linarith)

/-- **The best contents are attained** by a core with the least loss. -/
theorem exists_core (hf : Density f) (hD : IsClosed D) (hn : 0 < n) {c : List ℕ}
    (hc : c ∈ best f D X) : ∃ s, IsBest f D X s ∧ cells n s = c := by
  have h (k : ℕ) := hc (1 / ((k : ℝ) + 1)) (by positivity)
  choose s hs hsc using h
  obtain ⟨C, hC⟩ := loss_lower hf n
  let S : Set ℝ := loss f n '' {s | IsHist D X s}
  have hb : BddBelow S := ⟨-C, by rintro _ ⟨s, h, rfl⟩; exact hC X D s h⟩
  have hl : Tendsto (fun k => loss f n (s k)) atTop (𝓝 (sInf S)) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using this.const_add (sInf S)) (fun k => csInf_le hb ⟨_, (hs k).1, rfl⟩)
      fun k => ?_
    refine sub_le_iff_le_add.1 (le_csInf ⟨_, _, (hs k).1, rfl⟩ ?_)
    rintro _ ⟨s', h', rfl⟩
    exact sub_le_iff_le_add.2 ((hs k).2 s' h')
  suffices H : ∃ s, IsCore D X s ∧ cells n s = c ∧ loss f n s ≤ sInf S by
    obtain ⟨s, k1, k2, k3⟩ := H
    exact ⟨s, isBest_of_hist hf k1 fun s' h' => k3.trans (csInf_le hb ⟨s', h', rfl⟩), k2⟩
  choose p t hst h0 _ using fun k => (hs k).1.exists_cons
  have hR (k) : Rest False D X (p k) (t k) := by
    have h := (hs k).1
    rw [hst] at h
    obtain ⟨q, hq, hqn⟩ := h.last
    rw [List.getLast?_eq_some_getLast (by simp), Option.some_inj] at hq
    exact ⟨h.chain, .inl (hq ▸ hqn), h.place, h.count⟩
  cases c with
  | nil => have := (best_subset hc).2; simp at this; omega
  | cons m c =>
    have hm := (Rest.split (f := f) (hR 0) (hst 0 ▸ hsc 0)).1
    choose a b s' h1 h2 h3 h4 h5 h6 h7 using fun k =>
      (Rest.split (f := f) (hR k) (hst k ▸ hsc k)).2
    simp only [h0, zero_add] at h4 h5 h6 h7
    obtain ⟨M, hM⟩ := below_le_bound X
    obtain ⟨L, hL⟩ := upto_ge_bound X
    have haM (k) : a k ≤ M := hM _ ((h4 k).1.trans_lt hn)
    have hbL (k) : L ≤ b k := hL _ (hm.trans_le (h5 k).cnt.2)
    have hle (k) : loss f n (s k) = binLoss f n (a k, 0) (b k, m) + loss f n ((b k, m) :: s' k) := by
      rw [← h7]; congr 1; exact hst k
    rcases exists_limit (x := fun k => -a k) (A := -M) fun k => neg_le_neg (haM k) with
      ha | ⟨φ, a₀, hφ, la⟩
    · -- the first bin is infinite
      have hbd : ¬ BddBelow D := fun ⟨B, hB⟩ => by
        obtain ⟨k, hk⟩ := (ha.eventually_gt_atTop (-B)).exists
        exact absurd (hB (h3 k)) (by linarith)
      have l1 := bin_long (n := n) hf 0 m h2
        (tendsto_atTop_add_left_of_le _ L hbL ha)
      rcases exists_limit hbL with hb' | ⟨ψ, b₀, hψ, lb⟩
      · exfalso
        have hbd' : ¬ BddAbove D := fun ⟨B, hB⟩ => by
          obtain ⟨k, hk⟩ := (hb'.eventually_gt_atTop B).exists
          exact absurd (hB (h5 k).mem) (not_le.2 hk)
        obtain ⟨s₁, k1, k2⟩ := exists_neg hf hbd hbd' hn X
        have k3 : ∀ᶠ k in atTop, loss f n (s k) = binLoss f n (a k, 0) (b k, m) := by
          filter_upwards [hb'.eventually_gt_atTop M] with k hk
          have hmn : m = n := by
            refine le_antisymm (h5 k).le ?_
            by_contra! hc'
            exact absurd (hM _ ((h5 k).cnt.1.trans_lt hc')) (not_le.2 hk)
          have hcn : contents ((b k, m) :: s' k) = [] := by
            have := (h5 k).sum
            rw [List.eq_nil_iff_forall_not_mem]
            intro x hx
            have h8 := contents_pos _ x hx
            have h9 := List.le_sum_of_mem hx
            simp only at this; omega
          rw [hle, loss_nil (h5 k).chain hcn, add_zero]
        have k4 := tendsto_nhds_unique (hl.congr' k3) l1
        exact absurd (csInf_le hb ⟨s₁, k1, rfl⟩) (by rw [k4]; exact not_le.2 k2)
      · obtain ⟨s₁, k1, k2, k3⟩ := rest_limit hf hD hn c m _ _ b₀ _ lb
          ((hl.sub l1).comp hψ.tendsto_atTop) fun k => ⟨s' (ψ k), h5 _, h6 _, by
            simp only [Function.comp]; rw [hle]; linarith⟩
        exact ⟨(b₀, m) :: s₁, ⟨k1, .inr hbd⟩, by simp [cells, hm, k2], by simpa using k3⟩
    · have la : Tendsto (fun k => a (φ k)) atTop (𝓝 (-a₀)) := by simpa using la.neg
      obtain ⟨s₁, k1, k2, k3⟩ := rest_limit hf hD hn (m :: c) 0 _ _ (-a₀) _ la
        (hl.comp hφ.tendsto_atTop) fun k => ⟨(b (φ k), m) :: s' (φ k),
          (h5 _).cons (h2 _) (Nat.zero_le _) (h3 _) (h4 _), by simp [contents, hm, h6], by
            simp only [Function.comp]; rw [hle, loss]⟩
      exact ⟨(-a₀, 0) :: s₁, ⟨k1, .inl rfl⟩, by simp [cells, k2], k3⟩

end TameBins.Gap
