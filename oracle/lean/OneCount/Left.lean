module

public import OneCount.Grid
public import OneCount.Sweep

/-!
# The bins near the left end

`left_likely`: for `b` inside of `D`, the bins of the best cores on the left of `b` satisfy
`LeftOk`, with a probability that tends to one. There are two cases. If `f` increases from the left
end up to some `c`, then the mean of `f` in a bin on the left of `c` is at most the value at its
right end, so `edge` is positive there. Also no empty bin follows an occupied one, by
`Gap.neighbours`. On the right of `c` all bins are high. If `f` decreases from the first point `α`
of `D`, then `f α > 0`, and all bins are high up to `α`: one can add an empty first bin that starts
at `α`.
-/

open MeasureTheory Set Filter TameBins
open scoped Topology
noncomputable section
@[expose] public section
namespace OneCount
open FreeCuts (Knot below upto loss binLoss height mean)
open Rigid (edge mean_mem)
open Gap (IsBest IsCore knots)
open OracleCount.LineCount (LWHP)
open UniqueKnots (High)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {a p z : Knot} {u v s : List Knot}
  {b c α : ℝ}

/-! ## Where `f` increases -/

theorem edge_pos_of_mono (hf : Integrable f) (hn : 0 < n) (hc : p.2 < z.2) (hpz : p.1 < z.1)
    (hm : MonotoneOn f (Icc p.1 z.1)) : 0 < edge f n p z z.1 := by
  have h0 := height_pos hn hpz hc
  have h1 := (mean_mem (a := p) (b := z) (l := f p.1) hf hpz fun x hx =>
    ⟨hm ⟨le_rfl, hpz.le⟩ hx hx.1, hm hx ⟨hpz.le, le_rfl⟩ hx.2⟩).2
  have : edge f n p z z.1 = height n p z * (height n p z + 2 * (f z.1 - mean f p z)) := by
    rw [edge]; ring
  rw [this]
  exact mul_pos h0 (by linarith)

/-- No empty bin follows an occupied one. -/
theorem empty_of_mono (hf : Integrable f) (hn : 0 < n)
    (h : IsBest f D X (u ++ a :: p :: z :: v)) (hc : p.2 = z.2)
    (hm : MonotoneOn f (Icc a.1 z.1)) : a.2 = p.2 := by
  by_contra hne
  obtain ⟨h1, h2⟩ := step h.1
  obtain ⟨h3, -⟩ := step (u := u ++ [a]) (v := v) (by simpa using h.1)
  have h0 := height_pos hn h1 (lt_of_le_of_ne h2 hne)
  have h4 := Gap.neighbours (u := []) (v := []) hf hn
    (Gap.isBest_part (m := [p]) (by simpa using h))
  have hp : p.1 ∈ Icc a.1 z.1 := ⟨h1.le, h3.le⟩
  have i1 := (mean_mem (a := a) (b := p) (l := f a.1) hf h1 fun x hx =>
    ⟨hm ⟨le_rfl, by linarith⟩ ⟨hx.1, by linarith [hx.2]⟩ hx.1,
      hm ⟨hx.1, by linarith [hx.2]⟩ hp hx.2⟩).2
  have i2 := (mean_mem (a := p) (b := z) (r := f z.1) hf h3 fun x hx =>
    ⟨hm hp ⟨by linarith [hx.1], hx.2⟩ hx.1,
      hm ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith, le_rfl⟩ hx.2⟩).1
  rw [show height n p z = 0 by simp [height, hc]] at h4
  nlinarith

/-- A high bin is not empty. -/
theorem lt_of_high {ω : ℝ} (hn : 0 < n) (h : High f n ω p z) (hpz : p.1 < z.1) : p.2 < z.2 :=
  lt_of_height hn hpz (by linarith [h.high, h.nonneg hpz])

/-! ## An empty first bin -/

/-- The first point of `D` can be added as a knot. -/
theorem add_first (h : IsBest f D X s) (hα : IsLeast D α) (hX : ∀ i, X i ∈ D)
    (hs : ∀ y ∈ s, y.1 ≠ α) : IsBest f D X ((α, 0) :: s) := by
  obtain ⟨p, t, rfl, -, hp⟩ := h.1.exists_cons
  have hp : p.2 = 0 := hp.resolve_right fun hb => hb ⟨α, hα.2⟩
  obtain ⟨-, h1, h2, h3, h4⟩ := FlatPiece.core_iff.1 h.1
  have h0 : below X α = 0 := by
    rw [below, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ => (hα.2 (hX i)).not_gt
  refine ⟨FlatPiece.core_iff.2 ⟨by simp, List.pairwise_cons.2 ⟨fun y hy => ?_, h1⟩, ?_, ?_, ?_⟩,
    fun s' hs' => ?_⟩
  · exact ⟨lt_of_le_of_ne (hα.2 (h2 y hy).1) (hs y hy).symm, Nat.zero_le _⟩
  · intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨hα.1, h0.le, Nat.zero_le _⟩
    · exact h2 y hy
  · simp
  · simpa [List.getLast?_cons_cons] using h4
  · rw [loss, FreeCuts.binLoss_empty (by simp [hp]), zero_add]
    exact h.2 s' hs'

/-! ## The theorem -/

theorem Plain.pos_first (h : Plain f D) (hc : c ∈ interior D)
    (hαc : α < c) (hm : StrictAntiOn f (Icc α c)) : 0 < f α :=
  (h.pos c hc).trans (hm ⟨le_rfl, hαc.le⟩ ⟨hαc.le, le_rfl⟩ hαc)

theorem exists_right (hb : b ∈ interior D) : ∃ B ∈ interior D, b < B := by
  obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 isOpen_interior b hb
  exact ⟨b + ε / 2, hs (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith),
    by linarith⟩

theorem exists_left (hb : b ∈ interior D) : ∃ B ∈ interior D, B < b := by
  obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 isOpen_interior b hb
  exact ⟨b - ε / 2, hs (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith),
    by linarith⟩

theorem Icc_interior (hD : D.OrdConnected) {A B : ℝ} (hA : A ∈ interior D) (hB : B ∈ interior D) :
    Icc A B ⊆ interior D := by
  intro x hx
  obtain ⟨A', hA', h1⟩ := exists_left hA
  obtain ⟨B', hB', h2⟩ := exists_right hB
  exact interior_maximal (Ioo_subset_Icc_self.trans
    (hD.out (interior_subset hA') (interior_subset hB'))) isOpen_Ioo ⟨h1.trans_le hx.1,
      hx.2.trans_lt h2⟩

/-- **The bins on the left of `b` are as they should be**, with a probability that tends to one. -/
theorem left_likely (h : Plain f D) (hb : b ∈ interior D) :
    LWHP f fun _ X => LeftOk f D X b := by
  have hf := h.shape.density
  have hi := hf.integrable
  have hD := h.domain.interval
  obtain ⟨c, hc, hcase⟩ := left_end h
  obtain ⟨M, hM, bM, cM⟩ : ∃ M ∈ interior D, b ≤ M ∧ c ≤ M := by
    rcases le_total b c with k | k
    exacts [⟨c, hc, k, le_rfl⟩, ⟨b, hb, le_rfl, k⟩]
  obtain ⟨B, hB, MB⟩ := exists_right hM
  rcases hcase with hm | ⟨α, hα, αc, hm⟩
  · -- `f` increases from the left end
    obtain ⟨A, hA, Ac⟩ := exists_left hc
    have hAB : Icc A B ⊆ interior D := Icc_interior hD hA hB
    set ε := min ((c - A) / 2) (B - M) with hε
    have ε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have ε1 : ε ≤ (c - A) / 2 := min_le_left _ _
    have ε2 : ε ≤ B - M := min_le_right _ _
    obtain ⟨ω, hω⟩ := high_likely h (by linarith : A < B) (hAB.trans interior_subset)
      (fun x hx => h.pos x (hAB hx)) ε0
    obtain ⟨Z, hZ⟩ := exists_parts h
    obtain ⟨a', b', a1, ab, b1, hcv⟩ := hZ.exists_curved (show A + ε < c by linarith)
      (fun x hx => interior_subset (hAB ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    refine (hω.and (obs_likely hf h.domain hcv le_rfl ab le_rfl)).transfer ?_
    filter_upwards [eventually_gt_atTop 0] with n hn X ⟨hH, k, hk, hk'⟩
    have mono {x y : ℝ} (hx : x ∈ D) (hy : y ≤ c) : MonotoneOn f (Icc x y) := by
      refine hm.monotoneOn.mono fun t ht => ⟨hD.out hx (interior_subset hc) ⟨ht.1, ht.2.trans hy⟩,
        ht.2.trans hy⟩
    -- on the right of `c`
    have high {u : List Knot} {p z : Knot} {v : List Knot} (hs : IsBest f D X (u ++ p :: z :: v))
        (hz : z.1 ≤ b) (hcz : c < z.1) : High f n ω p z := by
      have h1 := le_prev hs.1 (hk' _ hs) (by simp only; linarith [hk.2])
      have h2 := (step hs.1).1
      simp only at h1
      exact (hH u p z v hs (by linarith [hk.1]) (by linarith) (.inl (by linarith [hk.1]))).2
    refine ⟨fun u p z v hs hz hpz => ?_, fun u a p z v hs hz e => ?_⟩
    · have h2 := (step hs.1).1
      rcases le_or_gt z.1 c with hzc | hzc
      · exact edge_pos_of_mono hi hn hpz h2 (mono (hs.1.place p (by simp)) hzc)
      · exact high_edge hi (high hs hz hzc) h2 ⟨h2.le, le_rfl⟩
    · rcases le_or_gt z.1 c with hzc | hzc
      · exact empty_of_mono hi hn hs e (mono (hs.1.place a (by simp)) hzc)
      · have hs : IsBest f D X ((u ++ [a]) ++ p :: z :: v) := by simpa using hs
        exact absurd e (lt_of_high hn (high hs hz hzc) (step hs.1).1).ne
  · -- `f` decreases from the first point
    have αB : α < B := by linarith
    have hAB : Icc α B ⊆ D := hD.out hα.1 (interior_subset hB)
    obtain ⟨ω, hω⟩ := high_likely h αB hAB (fun x hx => by
      rcases hx.1.eq_or_lt with rfl | hx1
      · exact h.pos_first hc αc hm
      · rcases hx.2.eq_or_lt with rfl | hx2
        · exact h.pos _ hB
        · exact h.pos x (interior_maximal (Ioo_subset_Icc_self.trans hAB) isOpen_Ioo ⟨hx1, hx2⟩))
      (sub_pos.2 MB)
    refine (hω.and (LWHP.of_ae fun n => ae_mem hf h.domain n)).transfer ?_
    filter_upwards [eventually_gt_atTop 0] with n hn X ⟨hH, hX⟩
    have high {u : List Knot} {p z : Knot} {v : List Knot} (hs : IsBest f D X (u ++ p :: z :: v))
        (hz : z.1 ≤ b) : High f n ω p z := by
      have h1 := (step hs.1).1
      have h2 := hα.2 (hs.1.place p (by simp))
      by_cases he : ∃ y ∈ u ++ p :: z :: v, y.1 = α
      · exact (hH u p z v hs h2 (by linarith) (.inr he)).2
      · push Not at he
        exact (hH ((α, 0) :: u) p z v (by simpa using add_first hs hα hX he) h2 (by linarith)
          (.inr ⟨(α, 0), by simp, rfl⟩)).2
    refine ⟨fun u p z v hs hz _ => ?_, fun u a p z v hs hz e => ?_⟩
    · have h2 := (step hs.1).1
      exact high_edge hi (high hs hz) h2 ⟨h2.le, le_rfl⟩
    · have hs : IsBest f D X ((u ++ [a]) ++ p :: z :: v) := by simpa using hs
      exact absurd e (lt_of_high hn (high hs hz) (step hs.1).1).ne

end OneCount
