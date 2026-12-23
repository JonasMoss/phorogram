module

public import AlmostSure.Trim
import Mathlib.Tactic

/-! # Pasting states on the blocks (Lemma 5)

Each state is trimmed. One bin fills the gap at each inner block end. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {w : Batch} {v q : ℝ} {f g : ℝ → ℝ} {n K : ℕ} {z : ℕ → ℝ}

theorem edges_measurable (K : ℕ) (z : ℕ → ℝ) (v : ℝ) : MeasurableSet (edges K z v) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc

theorem mem_edges {J : ℕ} {x : ℝ} (h0 : 0 < J) (hJ : J < K) (h : x ∈ Icc (z J - v) (z J + v)) :
    x ∈ edges K z v :=
  mem_iUnion₂.mpr ⟨J, Finset.mem_Ico.mpr ⟨h0, hJ⟩, h⟩

theorem sq_integrableOn (h : Dens f g) : IntegrableOn (fun x => g x ^ 2) (Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (h.sq 0 1)

/-- One more bin near an inner block end. -/
theorem edge_add (h : Dens f g) {r p r' : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ p) (h2 : p ≤ r') (h3 : r' ≤ 1)
    (he : Icc r p ⊆ edges K z v) :
    (∫ x in Ioc 0 r ∩ edges K z v, g x ^ 2) + ∫ x in r..p, g x ^ 2 ≤
      ∫ x in Ioc 0 r' ∩ edges K z v, g x ^ 2 := by
  have hi := sq_integrableOn h
  have hs : Ioc 0 r ∩ edges K z v ∪ Ioc r p ⊆ Ioc 0 r' ∩ edges K z v := by
    rintro x (hx | hx)
    · exact ⟨⟨hx.1.1, hx.1.2.trans (h1.trans h2)⟩, hx.2⟩
    · exact ⟨⟨h0.trans_lt hx.1, hx.2.trans h2⟩, he ⟨hx.1.le, hx.2⟩⟩
  have hs' : Ioc 0 r' ∩ edges K z v ⊆ Ioc 0 1 := fun x hx => ⟨hx.1.1, hx.1.2.trans h3⟩
  have hd : Disjoint (Ioc 0 r ∩ edges K z v) (Ioc r p) :=
    disjoint_left.mpr fun x hx hx' => (mem_Ioc.mp hx').1.not_ge hx.1.2
  rw [intervalIntegral.integral_of_le h1, ← setIntegral_union hd measurableSet_Ioc
    (hi.mono_set (subset_union_left.trans (hs.trans hs')))
    (hi.mono_set (subset_union_right.trans (hs.trans hs')))]
  exact setIntegral_mono_set (hi.mono_set hs') (Eventually.of_forall fun x => sq_nonneg _)
    (Eventually.of_forall fun _ hx => hs hx)

/-- **Lemma 5.** Note that all bins of the blocks in E are kept. -/
theorem paste (h : Dens f g) (hn : 0 < n) (hz : IsBlocks K z (4*v)) (hv : 0 < v) (hq : 0 ≤ q)
    (hR : RegAt f n v q w) {s : ℕ → Cells} (hs : States w K z s) {E : Set ℕ}
    (hE : ∀ J ∈ E, J+1 ∉ E) :
    ∃ B, FreePartition B ∧
      ∑ e ∈ B, binCost f n w e ≤ ∑ J ∈ Finset.range K, stateCost f n w (z J) (z (J+1)) (s J) +
        3 * K * q + 16 * n * v^2 * ∫ x in Ioc 0 1 ∩ edges K z (2*v), g x ^ 2 ∧
      (∀ J ∈ E, J < K → (s J).bins ⊆ B) ∧
      (∃ D : Bins, D.card ≤ 2*K ∧ ∀ J < K, ∀ e ∈ (s J).bins,
        e ∈ B ∨ Icc e.1 e.2 ⊆ edges K z (2*v) ∨ e ∈ D) ∧
      ∃ D : Bins, D.card ≤ 2*K ∧ ∀ e ∈ B,
        (∃ J < K, e ∈ (s J).bins) ∨ Icc e.1 e.2 ⊆ edges K z (2*v) ∨ e ∈ D := by
  classical
  have hv4 : 0 < 4*v := by linarith
  have h01 {j : ℕ} (hj : j ≤ K) := hz.mem hv4 hj
  have htrim (J : ℕ) : ∃ t : ℝ × ℝ × Bins, J < K → Trimmed f n v q w (z J) (z (J+1)) (J ≠ 0)
      (J+1 ≠ K) (J ∈ E) (s J) t.1 t.2.1 t.2.2 := by
    by_cases hJ : J < K
    · obtain ⟨p, r, P, h1⟩ := (hs J hJ).trim h.cont hn hv hR hq (h01 hJ.le).1
        (h01 hJ).2 (by linarith [hz.gap J hJ]) (J ∈ E)
      exact ⟨(p, r, P), fun _ => h1⟩
    · exact ⟨(0, 0, ∅), fun h' => (hJ h').elim⟩
  choose t ht using htrim
  let p J := (t J).1
  let r J := (t J).2.1
  let P J := (t J).2.2
  have ht (J) (hJ : J < K) : Trimmed f n v q w (z J) (z (J+1)) (J ≠ 0) (J+1 ≠ K) (J ∈ E) (s J)
    (p J) (r J) (P J) := ht J hJ
  -- paste the first j+1 blocks
  have key : ∀ j < K, ∃ B, PartOn 0 (r j) B ∧
      ∑ e ∈ B, binCost f n w e ≤
        ∑ J ∈ Finset.range (j+1), stateCost f n w (z J) (z (J+1)) (s J) + (3*j+2)*q +
          16 * n * v^2 * ∫ x in Ioc 0 (r j) ∩ edges K z (2*v), g x ^ 2 ∧
      (∀ J ≤ j, P J ⊆ B) ∧ ∀ e ∈ B, (∃ J ≤ j, e ∈ P J) ∨ Icc e.1 e.2 ⊆ edges K z (2*v) := by
    intro j
    induction j with
    | zero =>
      intro hK
      have h1 := ht 0 hK
      have h2 : p 0 = 0 := (h1.eq_left (by simp)).trans hz.zero
      refine ⟨P 0, h2 ▸ h1.part, ?_, fun J hJ => ?_, fun e he => Or.inl ⟨0, le_rfl, he⟩⟩
      · have h3 : 0 ≤ ∫ x in Ioc 0 (r 0) ∩ edges K z (2*v), g x ^ 2 :=
          integral_nonneg fun x => sq_nonneg _
        have h4 : 0 ≤ 16 * n * v^2 * ∫ x in Ioc 0 (r 0) ∩ edges K z (2*v), g x ^ 2 := by positivity
        rw [Finset.sum_range_one]
        push_cast
        linarith [h1.cost]
      · rw [Nat.le_zero.mp hJ]
    | succ j ih =>
      intro hj
      obtain ⟨B, i1, i2, i3, i4⟩ := ih (by omega)
      have h1 := ht j (by omega)
      have h2 := ht (j+1) hj
      have hgap := hz.gap j (by omega)
      have hgap' := hz.gap (j+1) hj
      have hr0 : 0 ≤ r j := by linarith [h1.right.1, (h01 (j := j) (by omega)).1]
      have hr1 : r (j+1) ≤ 1 := h2.right.2.trans (h01 (j := j+1+1) (by omega)).2
      have hpr : p (j+1) ≤ r (j+1) := by linarith [h2.left.2, h2.right.1]
      have hlen : v ≤ p (j+1) - r j := by
        by_cases hjE : j ∈ E
        · linarith [h2.far_left (by omega) (hE j hjE), h1.right.2]
        · linarith [h1.far_right (by omega) hjE, h2.left.1]
      have hrp : r j < p (j+1) := by linarith
      have hedge : Icc (r j) (p (j+1)) ⊆ edges K z (2*v) := fun x hx =>
        mem_edges (J := j+1) (by omega) hj ⟨by linarith [hx.1, h1.right.1],
          by linarith [hx.2, h2.left.2]⟩
      have hbin := PartOn.single hrp
      have hnew := i1.union hbin hr0 hrp.le
      have hdis := hnew.disjoint h2.part
      refine ⟨B ∪ {(r j, p (j+1))} ∪ P (j+1), hnew.union h2.part (hr0.trans hrp.le) hpr,
        ?_, fun J hJ => ?_, fun e he => ?_⟩
      · rw [Finset.sum_union hdis, Finset.sum_union (i1.disjoint hbin), Finset.sum_singleton,
          Finset.sum_range_succ _ (j+1)]
        have k1 := binCost_le h.cont hn hv hR hr0 (hpr.trans hr1) hlen
        have k2 := freeCost_le h n hrp.le
        have k3 : (p (j+1) - r j)^2 ≤ 16*v^2 := by
          have : p (j+1) - r j ≤ 4*v := by linarith [h2.left.2, h1.right.1]
          calc _ ≤ (4*v)^2 := by gcongr
            _ = _ := by ring
        have k4 : 0 ≤ ∫ x in (r j)..(p (j+1)), g x ^ 2 :=
          intervalIntegral.integral_nonneg_of_forall hrp.le fun x => sq_nonneg _
        have k5 : n * ((p (j+1) - r j)^2 * ∫ x in (r j)..(p (j+1)), g x ^ 2) ≤
            16 * n * v^2 * ∫ x in (r j)..(p (j+1)), g x ^ 2 := by
          calc _ ≤ n * (16*v^2 * ∫ x in (r j)..(p (j+1)), g x ^ 2) := by gcongr
            _ = _ := by ring
        have k6 := mul_le_mul_of_nonneg_left (edge_add h hr0 hrp.le hpr hr1 hedge)
          (by positivity : 0 ≤ 16 * n * v^2)
        have k7 := h2.cost
        push_cast
        rw [mul_add] at k6
        linarith
      · rcases Nat.le_succ_iff.mp hJ with hJ | rfl
        · exact (i3 J hJ).trans (Finset.subset_union_left.trans Finset.subset_union_left)
        · exact Finset.subset_union_right
      · rcases Finset.mem_union.mp he with he | he
        · rcases Finset.mem_union.mp he with he | he
          · exact (i4 e he).imp_left fun ⟨J, hJ, h'⟩ => ⟨J, by omega, h'⟩
          · rw [Finset.mem_singleton] at he; subst he; exact Or.inr hedge
        · exact Or.inl ⟨j+1, le_rfl, he⟩
  obtain ⟨j, rfl⟩ : ∃ j, K = j+1 := ⟨K-1, by have := hz.pos; omega⟩
  obtain ⟨B, i1, i2, i3, i4⟩ := key j (by omega)
  have hend : r j = 1 := ((ht j (by omega)).eq_right (by simp)).trans hz.one
  rw [hend] at i1 i2
  -- the exceptional bins
  have hold (J : ℕ) : ∃ D : Bins, D.card ≤ 2 ∧ (J < j+1 → ∀ e ∈ (s J).bins,
      e ∈ B ∨ Icc e.1 e.2 ⊆ edges (j+1) z (2*v) ∨ e ∈ D) := by
    by_cases hJ : J < j+1
    · obtain ⟨D, h1, h2⟩ := (ht J hJ).old
      refine ⟨D, h1, fun _ e he => ?_⟩
      have h3 := (hs J hJ).part.proper e he
      have h4 := (hs J hJ).le_left
      have h5 := (hs J hJ).le_right
      rcases h2 e he with h6 | ⟨hL, h6⟩ | ⟨hR', h6⟩ | h6
      · exact Or.inl (i3 J (by omega) h6)
      · exact Or.inr (Or.inl fun x hx => mem_edges (by omega) hJ
          ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      · exact Or.inr (Or.inl fun x hx => mem_edges (J := J+1) (by omega) (by omega)
          ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      · exact Or.inr (Or.inr h6)
    · exact ⟨∅, by simp, fun h' => (hJ h').elim⟩
  have hnew (J : ℕ) : ∃ D : Bins, D.card ≤ 2 ∧ (J < j+1 → ∀ e ∈ P J, e ∈ (s J).bins ∨ e ∈ D) := by
    by_cases hJ : J < j+1
    · obtain ⟨D, h1, h2⟩ := (ht J hJ).new
      exact ⟨D, h1, fun _ => h2⟩
    · exact ⟨∅, by simp, fun h' => (hJ h').elim⟩
  choose D₁ d1 d2 using hold
  choose D₂ d3 d4 using hnew
  have hcard {D : ℕ → Bins} (hD : ∀ J, (D J).card ≤ 2) :
      ((Finset.range (j+1)).biUnion D).card ≤ 2*(j+1) :=
    (Finset.card_biUnion_le_card_mul _ _ 2 fun J _ => hD J).trans_eq (by simp [mul_comm])
  refine ⟨B, PartOn.free.mp i1, ?_, fun J hJ hJ' => ((ht J hJ').keeps hJ).trans (i3 J (by omega)),
    ⟨(Finset.range (j+1)).biUnion D₁, hcard d1, fun J hJ e he => ?_⟩,
    (Finset.range (j+1)).biUnion D₂, hcard d3, fun e he => ?_⟩
  · refine i2.trans ?_
    push_cast
    linarith
  · exact (d2 J hJ e he).imp_right fun h' => h'.imp_right fun h' =>
      Finset.mem_biUnion.mpr ⟨J, Finset.mem_range.mpr hJ, h'⟩
  · rcases i4 e he with ⟨J, hJ, h'⟩ | h'
    · rcases d4 J (by omega) e h' with h' | h'
      · exact Or.inl ⟨J, by omega, h'⟩
      · exact Or.inr (Or.inr (Finset.mem_biUnion.mpr ⟨J, Finset.mem_range.mpr (by omega), h'⟩))
    · exact Or.inr (Or.inl h')

end OracleCount.AlmostSure
