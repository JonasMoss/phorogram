module

public import GridGeneral.GridChain
public import GridGeneral.Model

/-! # Best grid partitions between two knots

A best grid partition is also best between any two of its knots. So

* no split of a bin and no join of two neighbouring bins lowers the cost,
* between two knots it is a least cost chain, so it passes o on `Through` and avoids o on `Around`,
  if the forced sites of these events are knots.

Sites are counted from the grid point k/G. `IsKnot B x` says that no bin of B has x in its
interior. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n G k : ℕ} {X : Fin n → ℝ} {B C : Bins} {l r : ℝ} {i j e p q o R M : ℕ}

/-- The i-th grid point. -/
def gp (G i : ℕ) : ℝ := (i:ℝ)/G

theorem gp_lt (hG : 0 < G) : gp G i < gp G j ↔ i < j := by
  unfold gp; rw [div_lt_div_iff_of_pos_right (by exact_mod_cast hG), Nat.cast_lt]

theorem gp_le (hG : 0 < G) : gp G i ≤ gp G j ↔ i ≤ j := by
  unfold gp; rw [div_le_div_iff_of_pos_right (by exact_mod_cast hG), Nat.cast_le]

theorem gp_nonneg (G i : ℕ) : 0 ≤ gp G i := by unfold gp; positivity

theorem gp_le_one (hG : 0 < G) : gp G i ≤ 1 ↔ i ≤ G := by
  unfold gp; rw [div_le_one (by exact_mod_cast hG), Nat.cast_le]

theorem gp_inj (hG : 0 < G) : gp G i = gp G j ↔ i = j := by
  simp only [le_antisymm_iff, gp_le hG]

theorem cost_gp (f : ℝ → ℝ) (X : Fin n → ℝ) (G k i j : ℕ) :
    cellCost f X (gp G k) (1/G) i j = n * binLossOf f X (gp G (k+i)) (gp G (k+j)) := by
  simp only [cellCost, gp, pt_grid]

/-! ### Knots -/

/-- The ends of a bin are knots. -/
theorem knot_left (hB : PartitionOn (OnGrid G) B) (h : (l,r) ∈ B) : IsKnot B l := by
  intro e he hl
  have h1 := (hB.proper _ h).2.1
  have h2 := (hB.proper e he).2.1
  rcases hB.sep e he _ h with rfl | h3 | h3
  · exact absurd hl (lt_irrefl _)
  · exact h3
  · dsimp only at h1 h3; linarith

theorem knot_right (hB : PartitionOn (OnGrid G) B) (h : (l,r) ∈ B) : IsKnot B r := by
  intro e he hl
  have h1 := (hB.proper _ h).2.1
  have h2 := (hB.proper e he).2.1
  rcases hB.sep e he _ h with rfl | h3 | h3
  · exact le_rfl
  · dsimp only at h1 h3; linarith
  · dsimp only at h1 h3; linarith

/-- The bin of a point, with grid indices. -/
theorem bin_index (hG : 0 < G) (hB : PartitionOn (OnGrid G) B) {e : ℝ × ℝ} (he : e ∈ B) :
    ∃ i j, i < j ∧ j ≤ G ∧ e = (gp G i, gp G j) := by
  obtain ⟨⟨i, -, h1⟩, j, h2, h3⟩ := hB.knots e he
  have h4 := (hB.proper e he).2.1
  refine ⟨i, j, ?_, h2, Prod.ext h1 h3⟩
  rw [h1, h3] at h4
  exact (gp_lt hG).1 h4

/-- A site that is not a knot lies inside a bin. -/
theorem straddle_bin (hG : 0 < G) (hB : PartitionOn (OnGrid G) B) (h : ¬ IsKnot B (gp G e)) :
    ∃ i j, i < e ∧ e < j ∧ j ≤ G ∧ (gp G i, gp G j) ∈ B := by
  simp only [IsKnot, not_forall, not_le] at h
  obtain ⟨d, hd, h1, h2⟩ := h
  obtain ⟨i, j, -, h4, rfl⟩ := bin_index hG hB hd
  exact ⟨i, j, (gp_lt hG).1 h1, (gp_lt hG).1 h2, h4, hd⟩

/-- The bin that ends at a knot, and the bin that starts at a knot. -/
theorem bin_before (hG : 0 < G) (hB : PartitionOn (OnGrid G) B) (h : IsKnot B (gp G e))
    (h0 : 0 < e) (h1 : e ≤ G) : ∃ i, i < e ∧ (gp G i, gp G e) ∈ B := by
  obtain ⟨d, hd, h2⟩ := hB.covers (gp G (e-1)) ⟨gp_nonneg _ _, by
    refine lt_of_lt_of_le ((gp_lt hG).2 (show e - 1 < e by omega)) ((gp_le_one hG).2 h1)⟩
  obtain ⟨i, j, h3, h4, rfl⟩ := bin_index hG hB hd
  have h5 := (gp_le hG).1 h2.1
  have h6 := (gp_lt hG).1 h2.2
  have h7 := (gp_le hG).1 (h _ hd ((gp_lt hG).2 (by omega)))
  obtain rfl : j = e := by omega
  exact ⟨i, h3, hd⟩

theorem bin_after (hG : 0 < G) (hB : PartitionOn (OnGrid G) B) (h : IsKnot B (gp G e))
    (h1 : e < G) : ∃ j, e < j ∧ j ≤ G ∧ (gp G e, gp G j) ∈ B := by
  obtain ⟨d, hd, h2⟩ := hB.covers (gp G e) ⟨gp_nonneg _ _,
    lt_of_lt_of_le ((gp_lt hG).2 h1) ((gp_le_one hG).2 le_rfl)⟩
  obtain ⟨i, j, h3, h4, rfl⟩ := bin_index hG hB hd
  have h5 := (gp_le hG).1 h2.1
  have h6 := (gp_lt hG).1 h2.2
  rcases h5.eq_or_lt with rfl | h7
  · exact ⟨j, h3, h4, hd⟩
  · exact absurd ((gp_le hG).1 (h _ hd ((gp_lt hG).2 h7))) (by omega)

/-! ### The squared error between knots -/

theorem sqErr_bin (hB : PartitionOn (OnGrid G) B) (h : (l,r) ∈ B) :
    sqErr f X B l r = binLossOf f X l r := by
  have h1 := (hB.proper _ h).2.1
  dsimp only at h1
  rw [binLossOf, sqErr, intervalIntegral.integral_of_le h1.le,
    intervalIntegral.integral_of_le h1.le, ← integral_Ico_eq_integral_Ioc,
    ← integral_Ico_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
  have h4 := hB.histogram_eq X h hx
  simp only [h4]; ring

/-- n times the squared error of B between the sites p and q. -/
def Q (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (G k p q : ℕ) : ℝ :=
  n * sqErr f X B (gp G (k+p)) (gp G (k+q))

theorem Q_add (hf : Continuous f) (hG : 0 < G) (hB : PartitionOn (OnGrid G) B) (h1 : p ≤ e)
    (h2 : e ≤ q) (h3 : k + q ≤ G) : Q f X B G k p q = Q f X B G k p e + Q f X B G k e q := by
  unfold Q
  rw [← mul_add, sqErr_add hf hB.free (gp_nonneg _ _) ((gp_le hG).2 (by omega))
    ((gp_le hG).2 (by omega)) ((gp_le_one hG).2 h3)]

theorem Q_bin (hB : PartitionOn (OnGrid G) B) (h : (gp G (k+p), gp G (k+q)) ∈ B) :
    Q f X B G k p q = cellCost f X (gp G k) (1/G) p q := by rw [Q, sqErr_bin hB h, cost_gp]

theorem opt_shift (f : ℝ → ℝ) (X : Fin n → ℝ) (G k p q : ℕ) :
    optBetween (cellCost f X (gp G k) (1/G)) p q =
      opt (cellCost f X (gp G (k+p)) (1/G)) (q-p) := by
  simp only [optBetween, gp, cellCost_shift]

/-- Between knots every partition is a chain. -/
theorem opt_le_Q (hf : Continuous f) (hG : 0 < G) (hB : PartitionOn (OnGrid G) B) (hpq : p ≤ q)
    (hq : k + q ≤ G) (h1 : IsKnot B (gp G (k+p))) (h2 : IsKnot B (gp G (k+q))) :
    optBetween (cellCost f X (gp G k) (1/G)) p q ≤ Q f X B G k p q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases hpq.eq_or_lt with rfl | hpq
    · rw [optBetween_self, Q, sqErr, intervalIntegral.integral_same, mul_zero]
    obtain ⟨i, hi, hb⟩ := bin_before hG hB h2 (by omega) hq
    have h3 : k + p ≤ i := by
      by_contra h
      have := (gp_le hG).1 (h1 _ hb ((gp_lt hG).2 (by omega)))
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
    have h4 := ih m (by omega) (by omega) (by omega) (knot_left hB hb)
    rw [Q_add hf hG hB (show p ≤ m by omega) (show m ≤ q by omega) hq, Q_bin hB hb]
    linarith [optBetween_add (cellCost f X (gp G k) (1/G)) (show p ≤ m by omega)
      (show m ≤ q by omega), optBetween_le_one (cellCost f X (gp G k) (1/G)) (show m < q by omega)]

/-- **A best grid partition is best between two of its knots.** -/
theorem fit_replace (hf : Continuous f) (h : GridFit f X G B) (hl : 0 ≤ l) (hlr : l < r)
    (hr : r ≤ 1) (hk : IsKnot B l) (hk' : IsKnot B r) (hp : Patch (OnGrid G) l r C) :
    sqErr f X B l r ≤ lossOf f X C := by
  obtain ⟨hB, hmin⟩ := h
  let L := insideBins B 0 l
  let M := insideBins B l r
  let R := insideBins B r 1
  have h0 : IsKnot B 0 := fun e he ht => (ht.not_ge (hB.proper _ he).1).elim
  have h1 : IsKnot B 1 := fun e he _ => (hB.proper _ he).2.2
  have hL := hB.inside_patch le_rfl (hlr.le.trans hr) h0 hk
  have hM := hB.inside_patch hl hr hk hk'
  have hR := hB.inside_patch (hl.trans hlr.le) le_rfl hk' h1
  have heq : L ∪ M ∪ R = B := by
    ext e
    simp only [L, M, R, insideBins, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((h'|h')|h') <;> exact h'.1
    · intro he
      rcases lt_or_ge e.1 l with ht | ht
      · exact Or.inl (Or.inl ⟨he, (hB.proper _ he).1, hk e he ht⟩)
      rcases lt_or_ge e.1 r with ht' | ht'
      · exact Or.inl (Or.inr ⟨he, ht, hk' e he ht'⟩)
      · exact Or.inr ⟨he, ht', (hB.proper _ he).2.2⟩
  have hLM := hL.append hM hl hlr.le
  have hLC := hL.append hp hl hlr.le
  have hnew := hLC.append hR (hl.trans hlr.le) hr
  have hP : PartitionOn (OnGrid G) (L ∪ C ∪ R) :=
    ⟨hnew.proper, hnew.knots, hnew.sep, hnew.covers⟩
  have hb := hmin _ hP
  rw [hB.histLoss_cont X hf, hP.histLoss_cont X hf] at hb
  rw [← heq, hLM.lossOf_append hR, hLC.lossOf_append hR, hL.lossOf_append hM,
    hL.lossOf_append hp] at hb
  have h2 := hB.inside_lossOf hf X hl hlr hr hk hk'
  have h3 : sqErr f X B l r = lossOf f X M := h2.symm
  rw [h3]
  linarith only [hb]

section fit
variable (hf : Continuous f) (hG : 0 < G) (h : GridFit f X G B)
include hf hG h

/-- Between knots a best partition is a least cost chain. -/
theorem Q_le_opt (hpq : p < q) (hq : k + q ≤ G) (h1 : IsKnot B (gp G (k+p)))
    (h2 : IsKnot B (gp G (k+q))) :
    Q f X B G k p q ≤ optBetween (cellCost f X (gp G k) (1/G)) p q := by
  obtain ⟨C, hC, hl⟩ := chain_patch (k := k+p) f X hG (q-p) (by omega)
  rw [pt_grid, show k + p + (q-p) = k + q by omega] at hC
  rw [opt_shift]
  refine le_of_le_of_eq ?_ hl
  exact mul_le_mul_of_nonneg_left (fit_replace hf h (gp_nonneg _ _) ((gp_lt hG).2 (by omega))
    ((gp_le_one hG).2 hq) h1 h2 hC) (Nat.cast_nonneg n)

/-- (S): no split of a bin lowers the cost. -/
theorem fit_split (hb : (gp G (k+i), gp G (k+j)) ∈ B) (hie : i < e) (hej : e < j) :
    cellCost f X (gp G k) (1/G) i j ≤
      cellCost f X (gp G k) (1/G) i e + cellCost f X (gp G k) (1/G) e j := by
  have hj : k + j ≤ G := (gp_le_one hG).1 (h.1.proper _ hb).2.2
  have h1 := Q_le_opt hf hG h (hie.trans hej) hj (knot_left h.1 hb) (knot_right h.1 hb)
  rw [Q_bin h.1 hb] at h1
  linarith [optBetween_add (cellCost f X (gp G k) (1/G)) hie.le hej.le,
    optBetween_le_one (cellCost f X (gp G k) (1/G)) hie,
    optBetween_le_one (cellCost f X (gp G k) (1/G)) hej]

/-- (J): joining two neighbouring bins does not lower the cost. -/
theorem fit_join (hb : (gp G (k+i), gp G (k+e)) ∈ B) (hb' : (gp G (k+e), gp G (k+j)) ∈ B) :
    cellCost f X (gp G k) (1/G) i e + cellCost f X (gp G k) (1/G) e j ≤
      cellCost f X (gp G k) (1/G) i j := by
  have hj : k + j ≤ G := (gp_le_one hG).1 (h.1.proper _ hb').2.2
  have hie : i < e := by have := (gp_lt hG).1 (h.1.proper _ hb).2.1; omega
  have hej : e < j := by have := (gp_lt hG).1 (h.1.proper _ hb').2.1; omega
  have h1 := Q_le_opt hf hG h (hie.trans hej) hj (knot_left h.1 hb) (knot_right h.1 hb')
  rw [Q_add hf hG h.1 hie.le hej.le hj, Q_bin h.1 hb, Q_bin h.1 hb'] at h1
  exact h1.trans (optBetween_le_one _ (hie.trans hej))

/-- A forced site is a knot if no long bin contains it. -/
theorem fit_forced (hF : Forced (cellCost f X (gp G k) (1/G)) M e)
    (hL : ∀ i j, i < k+e → k+e < j → (gp G i, gp G j) ∈ B → k+e ≤ i + M ∧ j ≤ k+e + M)
    (hM : M ≤ e) : IsKnot B (gp G (k+e)) := by
  by_contra hne
  obtain ⟨i, j, h1, h2, -, hb⟩ := straddle_bin hG h.1 hne
  obtain ⟨h3, h4⟩ := hL i j h1 h2 hb
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
  have h5 := hF i j (by omega) (by omega) (by omega) (by omega)
  linarith [fit_split hf hG h hb (show i < e by omega) (show e < j by omega)]

/-- On `Through` the site o is a knot. -/
theorem fit_through (hT : Through (cellCost f X (gp G k) (1/G)) o R) (hoG : k + o + R ≤ G)
    (hR : R + R^2 ≤ o)
    (hL : ∀ e, o ≤ e + R → e ≤ o + R → ∀ i j, i < k+e → k+e < j → (gp G i, gp G j) ∈ B →
      k+e ≤ i + R^2 ∧ j ≤ k+e + R^2) : IsKnot B (gp G (k+o)) := by
  obtain ⟨d₁, d₂, a1, a2, a3, a4, F1, F2, hT⟩ := hT
  have k1 := fit_forced hf hG h F1 (hL d₁ a3 (by omega)) (by omega)
  have k2 := fit_forced hf hG h F2 (hL d₂ (by omega) a4) (by omega)
  by_contra hne
  obtain ⟨i, j, h1, h2, h3, hb⟩ := straddle_bin hG h.1 hne
  have h4 : k + d₁ ≤ i := by
    by_contra h'
    have := (gp_le hG).1 (k1 _ hb ((gp_lt hG).2 (by omega))); omega
  have h5 : j ≤ k + d₂ := (gp_le hG).1 (k2 _ hb ((gp_lt hG).2 (by omega)))
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
  have h6 := hT i j (by omega) (by omega) (by omega) (by omega)
  have h7 := Q_le_opt hf hG h (show d₁ < d₂ by omega) (by omega) k1 k2
  rw [Q_add hf hG h.1 (show d₁ ≤ i by omega) (show i ≤ d₂ by omega) (by omega),
    Q_add hf hG h.1 (show i ≤ j by omega) (show j ≤ d₂ by omega) (by omega), Q_bin h.1 hb] at h7
  linarith [opt_le_Q (X := X) hf hG h.1 (show d₁ ≤ i by omega) (by omega) k1 (knot_left h.1 hb),
    opt_le_Q (X := X) hf hG h.1 (show j ≤ d₂ by omega) (by omega) (knot_right h.1 hb) k2]

/-- On `Around` the site o is not a knot. -/
theorem fit_around (hT : Around (cellCost f X (gp G k) (1/G)) o R) (hoG : k + o + R ≤ G)
    (hR : R + R^2 ≤ o)
    (hL : ∀ e, o ≤ e + R → e ≤ o + R → ∀ i j, i < k+e → k+e < j → (gp G i, gp G j) ∈ B →
      k+e ≤ i + R^2 ∧ j ≤ k+e + R^2) : ¬ IsKnot B (gp G (k+o)) := by
  obtain ⟨d₁, d₂, a1, a2, a3, a4, F1, F2, hT⟩ := hT
  have k1 := fit_forced hf hG h F1 (hL d₁ a3 (by omega)) (by omega)
  have k2 := fit_forced hf hG h F2 (hL d₂ (by omega) a4) (by omega)
  intro k3
  have h7 := Q_le_opt hf hG h (show d₁ < d₂ by omega) (by omega) k1 k2
  rw [Q_add hf hG h.1 a1.le a2.le (by omega)] at h7
  linarith [opt_le_Q (X := X) hf hG h.1 a1.le (by omega) k1 k3,
    opt_le_Q (X := X) hf hG h.1 a2.le (by omega) k3 k2]

end fit

end OracleCount.GridGeneral
