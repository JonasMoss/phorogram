module

public import Budget.SmallTally
import Mathlib.Tactic

/-! # Two knots per cell are enough

The cost of a bin e for the linear density is n|e|³/12 plus a defect. The defect of the union of two
neighbouring bins is at most the sum of their defects (`defect_merge`). So the bins of a partition
can be merged inside cells until each visited cell has at most two knots. Each new bin costs at most
n|e|³/12 (`thin_out`). -/

open MeasureTheory ProbabilityTheory Set Filter OracleCount.GridH1
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk SharpCount AlmostSure

variable {n M : ℕ} {P : Bins} {a b l m r : ℝ} {w : Batch}

/-- Replace the bins (l,m) and (m,r) by (l,r). -/
def mergeBin (P : Bins) (l m r : ℝ) : Bins := insert (l,r) ((P.erase (l,m)).erase (m,r))

theorem merge_part (h : PartOn a b P) (h1 : (l,m) ∈ P) (h2 : (m,r) ∈ P) :
    PartOn a b (mergeBin P l m r) := by
  have p1 := h.proper _ h1
  have p2 := h.proper _ h2
  simp only at p1 p2
  have old (e) (he : e ∈ (P.erase (l,m)).erase (m,r)) : e ∈ P ∧ (e.2 ≤ l ∨ r ≤ e.1) := by
    obtain ⟨n2, he⟩ := Finset.mem_erase.mp he
    obtain ⟨n1, he⟩ := Finset.mem_erase.mp he
    have p := h.proper e he
    refine ⟨he, ?_⟩
    rcases (h.sep e he _ h1).resolve_left n1 with h3 | h3
    · exact .inl h3
    · rcases (h.sep e he _ h2).resolve_left n2 with h4 | h4
      · simp only at h3 h4; linarith
      · exact .inr h4
  refine ⟨fun e he => ?_, fun e he d hd => ?_, fun t ht => ?_⟩
  · rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨p1.1, p1.2.1.trans p2.2.1, p2.2.2⟩
    · exact h.proper e (old e he).1
  · rcases Finset.mem_insert.mp he with rfl | he <;> rcases Finset.mem_insert.mp hd with rfl | hd
    · exact .inl rfl
    · exact .inr ((old d hd).2.symm)
    · exact .inr (old e he).2
    · exact h.sep e (old e he).1 d (old d hd).1
  · obtain ⟨e, he, h3⟩ := h.covers t ht
    by_cases n1 : e = (l,m)
    · subst n1
      exact ⟨(l,r), Finset.mem_insert_self _ _, h3.1, h3.2.trans p2.2.1⟩
    by_cases n2 : e = (m,r)
    · subst n2
      exact ⟨(l,r), Finset.mem_insert_self _ _, p1.2.1.le.trans h3.1, h3.2⟩
    exact ⟨e, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨n2, Finset.mem_erase.mpr ⟨n1, he⟩⟩),
      h3⟩

theorem merge_sum {A : Type*} [AddCommMonoid A] (h : PartOn a b P) (h1 : (l,m) ∈ P)
    (h2 : (m,r) ∈ P) (φ : ℝ × ℝ → A) :
    ∑ e ∈ mergeBin P l m r, φ e + (φ (l,m) + φ (m,r)) = ∑ e ∈ P, φ e + φ (l,r) := by
  have p1 := h.proper _ h1
  have p2 := h.proper _ h2
  simp only at p1 p2
  have h3 : (l,r) ∉ (P.erase (l,m)).erase (m,r) := fun hm => by
    have h4 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2)
    rcases (h.sep _ h4.2 _ h1).resolve_left h4.1 with h5 | h5 <;> simp only at h5 <;> linarith
  have h4 : (m,r) ∈ P.erase (l,m) := Finset.mem_erase.mpr ⟨fun h5 => by
    simp only [Prod.mk.injEq] at h5; linarith, h2⟩
  rw [mergeBin, Finset.sum_insert h3, ← Finset.sum_erase_add _ _ h1, ← Finset.sum_erase_add _ _ h4]
  abel

/-- The part of the cost that comes from the height. -/
def defect (n : ℕ) (w : Batch) (e : ℝ × ℝ) : ℝ := binCost lin n w e - n*(e.2-e.1)^3/12

theorem defect_eq (hn : 0 < n) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    defect n w (l,r) = (cnt w l r - n*(r-l)*(1/2+(l+r)/2))^2/(n*(r-l)) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have h1 : r-l ≠ 0 := (sub_pos.mpr hlr).ne'
  rw [defect, lin_cost hl hlr.le hr]
  field_simp
  ring

/-- Cauchy-Schwarz for two terms. -/
theorem div_add_div_same_le (p q : ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (p+q)^2/(c+d) ≤ p^2/c + q^2/d := by
  rw [div_add_div _ _ hc.ne' hd.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_pos hc hd).le (sq_nonneg (p*d - q*c)), sq_nonneg (p*d - q*c)]

theorem defect_merge (hn : 0 < n) (hl : 0 ≤ l) (hlm : l < m) (hmr : m < r) (hr : r ≤ 1) :
    defect n w (l,r) ≤ defect n w (l,m) + defect n w (m,r) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := sub_pos.mpr hlm
  have h2 := sub_pos.mpr hmr
  rw [defect_eq hn hl (hlm.trans hmr) hr, defect_eq hn hl hlm (hmr.le.trans hr),
    defect_eq hn (hl.trans hlm.le) hmr hr]
  have h3 : (cnt w l r:ℝ) = cnt w l m + cnt w m r := by exact_mod_cast cnt_add hlm.le hmr.le
  have key := div_add_div_same_le (cnt w l m - n*(m-l)*(1/2+(l+m)/2))
    (cnt w m r - n*(r-m)*(1/2+(m+r)/2)) (mul_pos hn' h1) (mul_pos hn' h2)
  refine le_trans (le_of_eq ?_) key
  rw [h3]
  congr 1 <;> ring

/-- What a partition obtained from P by merging inside cells satisfies. -/
structure Thin (M : ℕ) (x : ℕ → ℝ) (n : ℕ) (w : Batch) (P Q : Bins) : Prop where
  part : PartOn 0 1 Q
  left : ∀ e ∈ Q, ∃ d ∈ P, d.1 = e.1
  cell : ∀ e ∈ Q, e ∈ P ∨ ∃ k < M, x k ≤ e.1 ∧ e.2 ≤ x (k+1)
  cost : ∑ e ∈ Q, defect n w e ≤ ∑ e ∈ P, defect n w e

variable {x : ℕ → ℝ} {Q : Bins}

theorem Thin.merge (h : Thin M x n w P Q) (hn : 0 < n) (h1 : (l,m) ∈ Q) (h2 : (m,r) ∈ Q) {k : ℕ}
    (hk : k < M) (hl : x k ≤ l) (hr : r ≤ x (k+1)) :
    Thin M x n w P (mergeBin Q l m r) ∧ (mergeBin Q l m r).card + 1 = Q.card := by
  have p1 := h.part.proper _ h1
  have p2 := h.part.proper _ h2
  simp only at p1 p2
  have old (e) (he : e ∈ (Q.erase (l,m)).erase (m,r)) : e ∈ Q :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).2
  refine ⟨⟨merge_part h.part h1 h2, fun e he => ?_, fun e he => ?_, ?_⟩, ?_⟩
  · rcases Finset.mem_insert.mp he with rfl | he
    · exact h.left (l,m) h1
    · exact h.left e (old e he)
  · rcases Finset.mem_insert.mp he with rfl | he
    · exact .inr ⟨k, hk, hl, hr⟩
    · exact h.cell e (old e he)
  · have h3 := merge_sum h.part h1 h2 (defect n w)
    have h4 := defect_merge (w := w) hn p1.1 p1.2.1 p2.2.1 p2.2.2
    linarith [h.cost]
  · have h3 := merge_sum h.part h1 h2 (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h3
    omega

/-- The bin that starts at a given knot. -/
theorem next_bin (h : PartOn 0 1 Q) {e : ℝ × ℝ} (he : e ∈ Q) (h1 : e.2 < 1) :
    ∃ r, (e.2,r) ∈ Q := by
  have p := h.proper e he
  obtain ⟨d, hd, h2⟩ := h.covers e.2 ⟨p.1.trans p.2.1.le, h1⟩
  have h3 : d.1 = e.2 := by
    refine le_antisymm h2.1 ?_
    rcases h.sep e he d hd with h4 | h4 | h4
    · subst h4; exact absurd h2.2 (lt_irrefl _)
    · exact h4
    · linarith [p.2.1, h2.2]
  exact ⟨d.2, by rw [← h3]; exact hd⟩

/-- **Two knots per cell are enough.** -/
theorem thin_out (hP : PartOn 0 1 P) (hn : 0 < n) {V : ℕ}
    (hx0 : x 0 = 0) (hx1 : x M = 1) (hV : ∀ W : Finset ℕ, W ⊆ Finset.range M →
      (∀ k ∈ W, ∃ d ∈ P, d.1 ∈ Ioc (x k) (x (k+1))) → W.card ≤ V) :
    ∃ Q, Thin M x n w P Q ∧ Q.card ≤ 2*V+1 := by
  classical
  have hex : ∃ c, ∃ Q, Thin M x n w P Q ∧ Q.card = c :=
    ⟨_, P, ⟨hP, fun e he => ⟨e, he, rfl⟩, fun e he => .inl he, le_rfl⟩, rfl⟩
  obtain ⟨Q, hQ, hcard⟩ := Nat.find_spec hex
  have hmin (Q') (hQ' : Thin M x n w P Q') : Q.card ≤ Q'.card := by
    rw [hcard]; exact Nat.find_min' hex ⟨Q', hQ', rfl⟩
  refine ⟨Q, hQ, ?_⟩
  let R := Q.filter fun e => 0 < e.1
  have hcell (e) (he : e ∈ R) : ∃ k < M, e.1 ∈ Ioc (x k) (x (k+1)) := by
    obtain ⟨he, h0⟩ := Finset.mem_filter.mp he
    have p := hQ.part.proper e he
    obtain ⟨k, -, h1, h2⟩ := exists_cell (x := x) (Nat.zero_le M) (z := e.1)
      (by rw [hx0, hx1]; exact ⟨h0, p.2.1.le.trans p.2.2⟩)
    exact ⟨k, h1, h2⟩
  choose! κ hκ hκ' using hcell
  have h1 : (R.image κ).card ≤ V := by
    refine hV _ (fun k hk => ?_) fun k hk => ?_
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (hκ e he)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨d, hd, h2⟩ := hQ.left e (Finset.mem_filter.mp he).1
      exact ⟨d, hd, by rw [h2]; exact hκ' e he⟩
  have hlt {e d : ℝ × ℝ} (he : e ∈ Q) (hd : d ∈ Q) (hne : e ≠ d) : e.1 < d.1 ∨ d.1 < e.1 := by
    have p := hQ.part.proper e he
    have q := hQ.part.proper d hd
    rcases (hQ.part.sep e he d hd).resolve_left hne with h2 | h2
    · exact .inl (p.2.1.trans_le h2)
    · exact .inr (q.2.1.trans_le h2)
  have h2 : R.card ≤ 2*(R.image κ).card := by
    refine Finset.card_le_mul_card_image _ 2 fun k _ => ?_
    by_contra! hc
    obtain ⟨e₁, e₂, e₃, k1, k2, k3, n12, n13, n23⟩ := Finset.two_lt_card_iff.mp hc
    simp only [Finset.mem_filter] at k1 k2 k3
    -- three knots in a cell in increasing order
    have key (e d g : ℝ × ℝ) (he : e ∈ R ∧ κ e = k) (hd : d ∈ R ∧ κ d = k) (hg : g ∈ R ∧ κ g = k)
        (h3 : e.1 < d.1) (h4 : d.1 < g.1) : False := by
      have e1 := (Finset.mem_filter.mp he.1).1
      have d1 := (Finset.mem_filter.mp hd.1).1
      have g1 := (Finset.mem_filter.mp hg.1).1
      have pe := hQ.part.proper e e1
      have pd := hQ.part.proper d d1
      have pg := hQ.part.proper g g1
      have h5 : e.2 ≤ d.1 := by
        rcases hQ.part.sep e e1 d d1 with h6 | h6 | h6
        · rw [h6] at h3; exact absurd h3 (lt_irrefl _)
        · exact h6
        · linarith
      obtain ⟨r, hr⟩ := next_bin hQ.part e1 (by linarith)
      have pr := hQ.part.proper _ hr
      simp only at pr
      have h6 : r ≤ g.1 := by
        rcases hQ.part.sep _ hr g g1 with h7 | h7 | h7
        · rw [← h7] at h4; simp only at h4; linarith
        · exact h7
        · simp only at h7; linarith
      have c1 := hκ' e he.1
      have c3 := hκ' g hg.1
      rw [he.2] at c1
      rw [hg.2] at c3
      obtain ⟨h8, h9⟩ := hQ.merge hn (l := e.1) (m := e.2) e1 hr (by rw [← he.2]; exact hκ e he.1)
        c1.1.le (h6.trans c3.2)
      have := hmin _ h8
      omega
    rcases hlt (Finset.mem_filter.mp k1.1).1 (Finset.mem_filter.mp k2.1).1 n12 with a1 | a1 <;>
    rcases hlt (Finset.mem_filter.mp k1.1).1 (Finset.mem_filter.mp k3.1).1 n13 with a2 | a2 <;>
    rcases hlt (Finset.mem_filter.mp k2.1).1 (Finset.mem_filter.mp k3.1).1 n23 with a3 | a3
    · exact key _ _ _ k1 k2 k3 a1 a3
    · exact key _ _ _ k1 k3 k2 a2 a3
    · linarith
    · exact key _ _ _ k3 k1 k2 a2 a1
    · exact key _ _ _ k2 k1 k3 a1 a2
    · linarith
    · exact key _ _ _ k2 k3 k1 a3 a2
    · exact key _ _ _ k3 k2 k1 a3 a1
  have h3 : (Q.filter fun e => ¬ 0 < e.1).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun e he d hd => ?_
    obtain ⟨he, h4⟩ := Finset.mem_filter.mp he
    obtain ⟨hd, h5⟩ := Finset.mem_filter.mp hd
    by_contra hne
    have p := hQ.part.proper e he
    have q := hQ.part.proper d hd
    rcases hlt he hd hne with h6 | h6 <;> linarith [p.1, q.1]
  have h4 := Finset.card_filter_add_card_filter_not (s := Q) (fun e : ℝ × ℝ => 0 < e.1)
  change R.card + _ = _ at h4
  omega

/-- The value of the thin partition. -/
theorem Thin.value (h : Thin M x n w P Q) (hP : PartOn 0 1 P) {L : ℝ} (hL : 0 ≤ L)
    (hx : ∀ k < M, x (k+1) - x k ≤ L) (t : ℝ) :
    val t n w Q ≤ val 0 n w P + (n*L^3/12 + t)*Q.card := by
  classical
  have h1 (S : Bins) : ∑ e ∈ S, binCost lin n w e =
      ∑ e ∈ S, defect n w e + ∑ e ∈ S, n*(e.2-e.1)^3/12 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by rw [defect]; ring
  have h2 : ∑ e ∈ Q, n*(e.2-e.1)^3/12 ≤ ∑ e ∈ P, n*(e.2-e.1)^3/12 + Q.card*(n*L^3/12) := by
    rw [← Finset.sum_filter_add_sum_filter_not Q (· ∈ P)]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => (Finset.mem_filter.mp he).2)
        fun e he _ => ?_
      have := sub_pos.mpr (hP.proper e he).2.1
      positivity
    · have h3 (e) (he : e ∈ Q.filter fun e => ¬ e ∈ P) : n*(e.2-e.1)^3/12 ≤ n*L^3/12 := by
        obtain ⟨he, h4⟩ := Finset.mem_filter.mp he
        obtain ⟨k, hk, h5, h6⟩ := (h.cell e he).resolve_left h4
        have := sub_pos.mpr (h.part.proper e he).2.1
        have h7 : e.2-e.1 ≤ L := by linarith [hx k hk]
        gcongr
      refine (Finset.sum_le_sum h3).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have : (Q.filter fun e => ¬ e ∈ P).card ≤ Q.card := Finset.card_filter_le _ _
      gcongr
  rw [val, val, h1, h1, zero_mul, add_zero]
  linarith [h.cost]

end OracleCount.Budget
