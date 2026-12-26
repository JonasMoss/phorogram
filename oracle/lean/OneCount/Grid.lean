module

public import OneCount.High
public import OneCount.ObsCuts

/-!
# High bins are likely

`high_likely`: let `f` be positive on the compact interval `[A, B]` in `D`. With a probability that
tends to one, all bins of all best cores in the interval are high, up to a distance `ε` from its two
ends. If the core has a knot at `A`, then this is so up to `A`. For a fine grid has a shared knot in
each cell, and enough observations in each cell, and `bin_high` applies to a few cells around the
bin.
-/

open MeasureTheory Set Filter TameBins
open scoped Topology
noncomputable section
@[expose] public section
namespace OneCount
open FreeCuts (Knot below upto)
open Gap (IsBest IsCore knots)
open OracleCount.LineCount (LWHP CutOK)
open UniqueKnots (High)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {p z y : Knot} {u v : List Knot}
  {A B ε : ℝ}

theorem next_le (h : IsCore D X (u ++ p :: z :: v)) (hy : y ∈ u ++ p :: z :: v)
    (h1 : p.1 < y.1) : z.1 ≤ y.1 := by
  have p1 := List.pairwise_append.1 (FlatPiece.core_iff.1 h).2.1
  have p2 := List.pairwise_cons.1 p1.2.1
  have p3 := List.pairwise_cons.1 p2.2
  simp only [List.mem_append, List.mem_cons] at hy
  rcases hy with hy | rfl | rfl | hy
  · exact absurd (p1.2.2 y hy p (by simp)).1 h1.not_gt
  · exact absurd h1 (lt_irrefl _)
  · exact le_rfl
  · exact (p3.1 y hy).1.le

theorem le_prev (h : IsCore D X (u ++ p :: z :: v)) (hy : y ∈ u ++ p :: z :: v)
    (h1 : y.1 < z.1) : y.1 ≤ p.1 := by
  by_contra! h2
  exact absurd (next_le h hy h2) h1.not_ge

/-- **High bins are likely.** -/
theorem high_likely (h : Plain f D) (hAB : A < B) (hI : Icc A B ⊆ D)
    (hpos : ∀ x ∈ Icc A B, 0 < f x) (hε : 0 < ε) : ∃ ω, LWHP f fun n X => ∀ u p z v,
      IsBest f D X (u ++ p :: z :: v) → A ≤ p.1 → p.1 ≤ B - ε →
        (A + ε ≤ p.1 ∨ ∃ P ∈ u ++ p :: z :: v, P.1 = A) → z.1 ≤ B ∧ High f n ω p z := by
  have hf := h.shape.density
  obtain ⟨Z, hZ⟩ := exists_parts h
  obtain ⟨w, hw⟩ := hZ.exists_var h.cont _ A B hAB hI le_rfl
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hAB.le) (h.cont.mono hI)
  set m := f x₀ with hm
  have m0 : 0 < m := hpos x₀ hx₀
  have hmin : ∀ x ∈ Icc A B, m ≤ f x := fun x hx => hmin hx
  refine ⟨m / 16, ?_⟩
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hw.cont) (m / 16) (by positivity)
  -- the grid
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((B - A) * 4 / δ) ((B - A) * 3 / ε))
  have hBA : 0 < B - A := sub_pos.2 hAB
  have N0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) ((le_max_left _ _).trans_lt hN)
  set g := (B - A) / N with hg
  have g0 : 0 < g := by positivity
  have g1 : g * 4 < δ := by
    have := (le_max_left _ _).trans_lt hN
    rw [div_lt_iff₀ hδ] at this
    rw [hg, div_mul_eq_mul_div, div_lt_iff₀ N0]; linarith
  have g2 : g * 3 < ε := by
    have := (le_max_right _ _).trans_lt hN
    rw [div_lt_iff₀ hε] at this
    rw [hg, div_mul_eq_mul_div, div_lt_iff₀ N0]; linarith
  have gN : N * g = B - A := by rw [hg]; field_simp
  let t : ℕ → ℝ := fun i => A + i * g
  have ts (i : ℕ) : t (i + 1) = t i + g := by simp only [t]; push_cast; ring
  have tA (i : ℕ) : A ≤ t i := le_add_of_nonneg_right (by positivity)
  have tB {i : ℕ} (hi : i ≤ N) : t i ≤ B := by
    have : (i : ℝ) * g ≤ N * g := by gcongr
    simp only [t]; linarith
  set κ := (m * g) ^ 2 / (64 * (B - A)) with hκ
  have cell (i : ℕ) (hi : i ∈ Finset.range N) : ∃ v ∈ Ioo (t i) (t (i + 1)),
      LWHP f fun _ X => (∃ k, X k ∈ Ioo (t i) (t (i + 1)) ∧
        ∀ s, IsBest f D X s → (X k, below X (X k)) ∈ s) ∧ CutOK univ f X v κ := by
    have hi := Finset.mem_range.1 hi
    have h1 : t i < t (i + 1) := by rw [ts]; linarith
    obtain ⟨a, b, a1, ab, b1, hc⟩ := hZ.exists_curved h1
      ((Ioo_subset_Icc_self.trans (Icc_subset_Icc (tA i) (tB hi))).trans hI)
    obtain ⟨v, hv⟩ := exists_between ab
    refine ⟨v, ⟨a1.trans_lt hv.1, hv.2.trans_le b1⟩, ?_⟩
    refine LWHP.and ((obs_likely hf h.domain hc le_rfl ab le_rfl).transfer
      (.of_forall fun n X ⟨k, h1, h2⟩ => ⟨k, Ioo_subset_Ioo a1 b1 h1, h2⟩))
      (Gap.cut_const hf hc hv (by positivity))
  choose! c hc hcell using cell
  refine ((LWHP.ball (Finset.range N) hcell).and (LWHP.of_ae fun n => ae_injective f n)).transfer ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨hX, hinj⟩ u p z v hs hpA hpB hend
  have hpz := (step hs.1).1
  -- the cell of `p`
  set j := ⌊(p.1 - A) / g⌋₊ with hj
  have j1 : t j ≤ p.1 := by
    have := Nat.floor_le (div_nonneg (sub_nonneg.2 hpA) g0.le)
    rw [← hj, le_div_iff₀ g0] at this
    simp only [t]; linarith
  have j2 : p.1 < t (j + 1) := by
    have := Nat.lt_floor_add_one ((p.1 - A) / g)
    rw [← hj, div_lt_iff₀ g0] at this
    simp only [t]; push_cast; linarith
  have j3 : j + 3 ≤ N := by
    have : ((j + 3 : ℕ) : ℝ) * g < ((N + 1 : ℕ) : ℝ) * g := by
      have : (j : ℝ) * g ≤ p.1 - A := by simp only [t] at j1; linarith
      push_cast; linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast lt_of_mul_lt_mul_right this g0.le)
  obtain ⟨⟨k₁, a1, b1⟩, -⟩ := hX (j + 1) (Finset.mem_range.2 (by omega))
  obtain ⟨⟨k₂, a2, b2⟩, -⟩ := hX (j + 2) (Finset.mem_range.2 (by omega))
  have hz1 : z.1 ≤ X k₁ := next_le hs.1 (b1 _ hs) (j2.trans a1.1)
  have hz2 : z.1 ≤ X k₂ := hz1.trans (a1.2.trans a2.1).le
  have B3 := tB j3
  have e1 := ts j
  have e2 := ts (j + 1)
  have e3 := ts (j + 2)
  simp only [show j + 1 + 1 = j + 2 from rfl, show j + 2 + 1 = j + 3 from rfl] at e2 e3 a1 a2
  refine ⟨by linarith [a1.2, a2.2], ?_⟩
  obtain ⟨P, hP, P1, P2, P3⟩ : ∃ P ∈ u ++ p :: z :: v, A ≤ P.1 ∧ P.1 ≤ p.1 ∧ t j - g ≤ P.1 := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0] at j1 j2 e1 ⊢
      have t0 : t 0 = A := by simp [t]
      rcases hend with h | ⟨P, h1, h2⟩
      · linarith
      · exact ⟨P, h1, h2.ge, h2.trans_le hpA, by linarith⟩
    · obtain ⟨⟨k, a, b⟩, -⟩ := hX (j - 1) (Finset.mem_range.2 (by omega))
      have e := ts (j - 1)
      rw [Nat.sub_add_cancel h0] at e a
      exact ⟨_, b _ hs, (tA _).trans a.1.le, (a.2.le.trans j1), by simp only; linarith [a.1]⟩
  obtain ⟨-, hcut⟩ := hX (j + 1) (Finset.mem_range.2 (by omega))
  have hcv := hc (j + 1) (Finset.mem_range.2 (by omega))
  simp only [show j + 1 + 1 = j + 2 from rfl] at hcv
  have low {x y : ℝ} (hx : A ≤ x) (hxy : x ≤ y) (hy : y ≤ B) : m * (y - x) ≤ ∫ x in x..y, f x := by
    have := intervalIntegral.integral_mono_on hxy intervalIntegrable_const
      (hf.integrable.intervalIntegrable) fun s hs => hmin s ⟨hx.trans hs.1, hs.2.trans hy⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hκ' : 64 * (κ * (B - A)) ≤ (∫ x in t (j + 1)..t (j + 2), f x) ^ 2 := by
    have := low (tA (j + 1)) (show t (j + 1) ≤ t (j + 2) by linarith) (by linarith)
    rw [show t (j + 2) - t (j + 1) = g by linarith] at this
    calc 64 * (κ * (B - A)) = (m * g) ^ 2 := by rw [hκ]; field_simp
      _ ≤ _ := by gcongr
  have cnt := Gap.count_of_cut hf hn hinj hcv.1 hcv.2 hκ' hcut (p := P)
    (q := (X k₂, below X (X k₂)))
    P1 (P2.trans_lt j2) a2.1 (by simp only; linarith [a2.2]) (hs.1.count P hP)
    ⟨le_rfl, FreeCuts.below_le_upto X _⟩
  have PQ : P.1 ≤ X k₂ := by linarith [a2.1]
  refine bin_high (l := 3 / 4 * m) hf.integrable hn hs hP (b2 _ hs) P2 hz2 hw P1
    (by simp only; linarith [a2.2]) ?_ (by linarith) (le_trans ?_ cnt)
  · have := hu (X k₂) ⟨P1.trans PQ, by linarith [a2.2]⟩ P.1 ⟨P1, by linarith [a2.2]⟩ (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [a2.2])
    rw [Real.dist_eq] at this
    exact (le_abs_self _).trans this.le
  · have := low P1 PQ (by linarith [a2.2])
    calc 3 / 4 * m * (n * (X k₂ - P.1)) = 3 / 4 * (n * (m * (X k₂ - P.1))) := by ring
      _ ≤ _ := by gcongr

end OneCount
