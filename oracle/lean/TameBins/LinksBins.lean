module

public import TameBins.LinksMove
public import TailCounts.Line

/-!
# Lists of knots and sets of bins

The theorems on the line and on [0,1] use finite sets of disjoint bins [l,r), and a bin counts the
observations in it. A list of knots that count the observations strictly to the left gives such a
set, and each such set comes from a list: a gap between two bins becomes an empty bin.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins
open FreeCuts (Knot below upto loss binLoss height)
open OracleCount (Bins LineFit sampleMass binValue occupied)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s : List Knot} {B : Bins}

/-! ## Sums over neighbours -/

/-- The sum of `φ (a, b)` over neighbours `a`, `b` in the list. -/
def pairSum (φ : ℝ × ℝ → ℝ) : List ℝ → ℝ
  | a :: b :: L => φ (a, b) + pairSum φ (b :: L)
  | _ => 0

/-- The bins of an increasing list. -/
theorem bins_of_list (L : List ℝ) (a : ℝ) (h : (a :: L).IsChain (· < ·)) :
    ∃ B : Bins, (∀ e ∈ B, e.1 < e.2 ∧ a ≤ e.1 ∧ e.1 ∈ a :: L ∧ e.2 ∈ a :: L) ∧
      (∀ e ∈ B, ∀ g ∈ B, e = g ∨ e.2 ≤ g.1 ∨ g.2 ≤ e.1) ∧
      (∀ x, a ≤ x → x < (a :: L).getLast (by simp) → ∃ e ∈ B, x ∈ Ico e.1 e.2) ∧
      ∀ φ, pairSum φ (a :: L) = ∑ e ∈ B, φ e := by
  induction L generalizing a with
  | nil => exact ⟨∅, by simp, by simp, fun x h1 h2 => absurd h2 (not_lt.2 h1), by simp [pairSum]⟩
  | cons b L ih =>
    have hc := List.isChain_cons_cons.1 h
    obtain ⟨B, h1, h2, h3, h4⟩ := ih b hc.2
    have hn : (a, b) ∉ B := fun hm => (h1 _ hm).2.1.not_gt hc.1
    refine ⟨insert (a, b) B, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · simp [hc.1]
      · obtain ⟨k1, k2, k3, k4⟩ := h1 e he
        exact ⟨k1, hc.1.le.trans k2, List.mem_cons_of_mem _ k3, List.mem_cons_of_mem _ k4⟩
    · intro e he g hg
      rcases Finset.mem_insert.1 he with rfl | he <;> rcases Finset.mem_insert.1 hg with rfl | hg
      · exact .inl rfl
      · exact .inr (.inl (h1 g hg).2.1)
      · exact .inr (.inr (h1 e he).2.1)
      · exact h2 e he g hg
    · intro x hx hx'
      rcases lt_or_ge x b with hb | hb
      · exact ⟨_, Finset.mem_insert_self _ _, hx, hb⟩
      · obtain ⟨e, he, hxe⟩ := h3 x hb (by rwa [List.getLast_cons (by simp)] at hx')
        exact ⟨e, Finset.mem_insert_of_mem he, hxe⟩
    · intro φ
      rw [pairSum, h4, Finset.sum_insert hn]

/-- An increasing list whose bins are the given ones and the gaps between them. -/
theorem list_of_bins (B : Bins) (hp : ∀ e ∈ B, e.1 < e.2)
    (hs : ∀ e ∈ B, ∀ g ∈ B, e = g ∨ e.2 ≤ g.1 ∨ g.2 ≤ e.1) (hB : B.Nonempty) :
    ∃ (a : ℝ) (L : List ℝ), (a :: L).IsChain (· < ·) ∧
      (∀ x ∈ a :: L, ∃ e ∈ B, x = e.1 ∨ x = e.2) ∧
      (∀ e ∈ B, a ≤ e.1 ∧ e.2 ≤ (a :: L).getLast (by simp)) ∧
      ∀ φ : ℝ × ℝ → ℝ, (∀ u v, a ≤ u → (∀ e ∈ B, e.2 ≤ u ∨ v ≤ e.1) → φ (u, v) = 0) →
        pairSum φ (a :: L) = ∑ e ∈ B, φ e := by
  classical
  induction B using Finset.induction_on_min_value (fun e : ℝ × ℝ => e.1) with
  | empty => simp at hB
  | insert e B he hmin ih =>
    obtain ⟨l, r⟩ := e
    have hlr : l < r := hp _ (Finset.mem_insert_self _ _)
    have hr : ∀ g ∈ B, r ≤ g.1 := by
      intro g hg
      have h1 := hp g (Finset.mem_insert_of_mem hg)
      rcases hs _ (Finset.mem_insert_self _ _) g (Finset.mem_insert_of_mem hg) with h | h | h
      · exact (he (h ▸ hg)).elim
      · exact h
      · exact ((h1.trans_le h).not_ge (hmin g hg)).elim
    rcases B.eq_empty_or_nonempty with rfl | hB'
    · refine ⟨l, [r], by simp [hlr], by simp, by simp, fun φ _ => by simp [pairSum]⟩
    obtain ⟨a, L, h1, h2, h3, h4⟩ := ih (fun g hg => hp g (Finset.mem_insert_of_mem hg))
      (fun g hg g' hg' => hs g (Finset.mem_insert_of_mem hg) g' (Finset.mem_insert_of_mem hg')) hB'
    have hra : r ≤ a := by
      obtain ⟨g, hg, h⟩ := h2 a (by simp)
      have h5 := hr g hg
      have h6 := hp g (Finset.mem_insert_of_mem hg)
      rcases h with h | h <;> linarith
    have hsum (φ : ℝ × ℝ → ℝ) (hφ : ∀ u v, l ≤ u →
        (∀ e ∈ insert (l, r) B, e.2 ≤ u ∨ v ≤ e.1) → φ (u, v) = 0) :
        φ (l, r) + pairSum φ (a :: L) = ∑ e ∈ insert (l, r) B, φ e := by
      rw [Finset.sum_insert he, h4 φ fun u v hu h => hφ u v (by linarith) fun g hg => ?_]
      rcases Finset.mem_insert.1 hg with rfl | hg
      · exact .inl (hra.trans hu)
      · exact h g hg
    have hlast : r ≤ (a :: L).getLast (by simp) := by
      obtain ⟨g, hg⟩ := hB'
      linarith [(h3 g hg).2, hr g hg, hp g (Finset.mem_insert_of_mem hg)]
    have hmem : ∀ x ∈ a :: L, ∃ e ∈ insert (l, r) B, x = e.1 ∨ x = e.2 := fun x hx => by
      obtain ⟨g, hg, h⟩ := h2 x hx
      exact ⟨g, Finset.mem_insert_of_mem hg, h⟩
    rcases hra.eq_or_lt with rfl | hlt
    · refine ⟨l, r :: L, List.isChain_cons_cons.2 ⟨hlr, h1⟩, ?_, ?_, fun φ hφ => ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨_, Finset.mem_insert_self _ _, .inl rfl⟩
        · exact hmem x hx
      · rw [List.getLast_cons (by simp)]
        intro g hg
        rcases Finset.mem_insert.1 hg with rfl | hg
        · exact ⟨le_rfl, hlast⟩
        · exact ⟨hmin g hg, (h3 g hg).2⟩
      · rw [pairSum, hsum φ hφ]
    · refine ⟨l, r :: a :: L, List.isChain_cons_cons.2 ⟨hlr, List.isChain_cons_cons.2 ⟨hlt, h1⟩⟩,
        ?_, ?_, fun φ hφ => ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨_, Finset.mem_insert_self _ _, .inl rfl⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨_, Finset.mem_insert_self _ _, .inr rfl⟩
        · exact hmem x hx
      · rw [List.getLast_cons (by simp), List.getLast_cons (by simp)]
        intro g hg
        rcases Finset.mem_insert.1 hg with rfl | hg
        · exact ⟨le_rfl, hlast⟩
        · exact ⟨hmin g hg, (h3 g hg).2⟩
      · have h0 : φ (r, a) = 0 := hφ r a hlr.le fun g hg => by
          rcases Finset.mem_insert.1 hg with rfl | hg
          · exact .inl le_rfl
          · exact .inr (h3 g hg).1
        rw [pairSum, pairSum, h0, zero_add, hsum φ hφ]

/-! ## Loss and number of occupied bins -/

/-- The knot at `t` that counts the observations strictly to the left. -/
def leftKnot (X : Fin n → ℝ) (t : ℝ) : Knot := (t, below X t)

/-- The value one for an occupied bin. -/
def isOcc (X : Fin n → ℝ) (e : ℝ × ℝ) : ℝ := by
  classical exact if 0 < sampleMass X e.1 e.2 then 1 else 0

theorem sampleMass_below (X : Fin n → ℝ) {l r : ℝ} (h : l ≤ r) :
    sampleMass X l r = ((below X r : ℝ) - below X l) / n := by
  have e (t : ℝ) : OracleCount.leftCDF X t = (below X t : ℝ) / n := by
    simp [OracleCount.leftCDF, below, Finset.sum_boole]
  rw [OracleCount.sampleMass_eq X h, e, e, sub_div]

theorem binLoss_left (f : ℝ → ℝ) (X : Fin n → ℝ) {l r : ℝ} (h : l < r) :
    binLoss f n (leftKnot X l) (leftKnot X r) = binValue f X l r := by
  have hw : r - l ≠ 0 := (sub_pos.2 h).ne'
  have e : height n (leftKnot X l) (leftKnot X r) = sampleMass X l r / (r - l) := by
    rw [sampleMass_below X h.le, height, div_div]; rfl
  rw [binLoss, e, binValue, intervalIntegral.integral_of_le (by exact h.le),
    ← integral_Ico_eq_integral_Ioc]
  simp only [leftKnot]
  field_simp

theorem occupied_sum (X : Fin n → ℝ) (B : Bins) : (occupied X B : ℝ) = ∑ e ∈ B, isOcc X e := by
  classical
  simp only [occupied, isOcc, Finset.sum_boole]

theorem list_sums (f : ℝ → ℝ) (X : Fin n → ℝ) (L : List ℝ) (h : L.IsChain (· < ·)) :
    loss f n (L.map (leftKnot X)) = pairSum (fun e => binValue f X e.1 e.2) L ∧
      ((contents (L.map (leftKnot X))).length : ℝ) = pairSum (isOcc X) L := by
  induction L with
  | nil => simp [loss, contents, pairSum]
  | cons a L ih => cases L with
    | nil => simp [loss, contents, pairSum]
    | cons b L =>
      have hc := List.isChain_cons_cons.1 h
      obtain ⟨h1, h2⟩ := ih hc.2
      simp only [List.map_cons] at h1 h2 ⊢
      refine ⟨by rw [loss, h1, binLoss_left f X hc.1, pairSum], ?_⟩
      rw [contents, pairSum, ← h2, isOcc]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : ∀ t, below X t = 0 := fun t => by simp [below]
        simp [leftKnot, this, sampleMass_below X hc.1.le]
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have e : 0 < sampleMass X a b ↔ (leftKnot X a).2 < (leftKnot X b).2 := by
        rw [sampleMass_below X hc.1.le, div_pos_iff_of_pos_right hn', sub_pos, Nat.cast_lt]; rfl
      simp only [e]
      split_ifs <;> simp [add_comm]

/-! ## From lists to bins and back -/

theorem below_eq_all {t : ℝ} (h : below X t = n) (i : Fin n) : X i < t := by
  by_contra hc
  have : below X t < Fintype.card (Fin n) :=
    Finset.card_lt_univ_of_notMem (x := i) (by simpa using hc)
  simp [h] at this

theorem below_eq_none {t : ℝ} (h : below X t = 0) (i : Fin n) : t ≤ X i := by
  simp only [below, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  exact not_lt.1 (h (Finset.mem_univ i))

/-- **From knots to bins.** The knots count the observations strictly to the left. -/
theorem IsHist.exists_bins (h : IsHist D X s) (hl : ∀ p ∈ s, p.2 = below X p.1) (f : ℝ → ℝ) :
    ∃ B : Bins, LineFit X B ∧ (∀ e ∈ B, e.1 ∈ D ∧ e.2 ∈ D) ∧
      ∑ e ∈ B, binValue f X e.1 e.2 = loss f n s ∧ occupied X B = (contents s).length ∧
      ∀ p q, s.head? = some p → s.getLast? = some q → ∀ x ∈ Ico p.1 q.1, ∃ e ∈ B,
        x ∈ Ico e.1 e.2 := by
  obtain ⟨p, t, rfl, h0, h1⟩ := h.exists_cons
  have e : ((p :: t).map Prod.fst).map (leftKnot X) = p :: t := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (p :: t)]
    exact List.map_congr_left fun q hq => Prod.ext rfl (hl q hq).symm
  have hc : ((p :: t).map Prod.fst).IsChain (· < ·) :=
    (List.isChain_map _).2 (h.chain.imp fun _ _ h => h.1)
  obtain ⟨hs1, hs2⟩ := list_sums f X _ hc
  rw [e] at hs1 hs2
  obtain ⟨B, b1, b2, b3, b4⟩ := bins_of_list (t.map Prod.fst) p.1 (by simpa using hc)
  have hlast : (p.1 :: t.map Prod.fst).getLast (by simp) = ((p :: t).getLast (by simp)).1 := by
    have : p.1 :: t.map Prod.fst = (p :: t).map Prod.fst := rfl
    simp only [this, List.getLast_map]
  rw [hlast] at b3
  have hD : ∀ x ∈ p.1 :: t.map Prod.fst, x ∈ D := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (show x ∈ (p :: t).map Prod.fst from hx)
    exact h.place q hq
  refine ⟨B, ⟨fun e he => (b1 e he).1, b2, fun k => b3 _ ?_ ?_⟩,
    fun e he => ⟨hD _ (b1 e he).2.2.1, hD _ (b1 e he).2.2.2⟩, ?_, ?_, ?_⟩
  · exact below_eq_none ((hl p (by simp)).symm.trans h0) k
  · exact below_eq_all ((hl _ (List.getLast_mem _)).symm.trans h1) k
  · rw [hs1]; exact (b4 _).symm
  · have : (occupied X B : ℝ) = (contents (p :: t)).length := by
      rw [occupied_sum, hs2]; exact (b4 _).symm
    exact_mod_cast this
  · intro p' q' hp hq x hx
    rw [List.getLast?_eq_some_getLast (by simp)] at hq
    simp only [List.head?_cons, Option.some_inj] at hp hq
    subst hp
    rw [← hq] at hx
    exact b3 x hx.1 hx.2

/-- **From bins to knots.** The gaps between the bins become empty bins. -/
theorem exists_hist_of_bins (hD : D.Nonempty) (h : LineFit X B) (hB : ∀ e ∈ B, e.1 ∈ D ∧ e.2 ∈ D)
    (f : ℝ → ℝ) : ∃ s, IsHist D X s ∧ loss f n s = ∑ e ∈ B, binValue f X e.1 e.2 ∧
      (contents s).length = occupied X B := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨d, hd⟩ := hD
    obtain rfl : n = 0 := by
      by_contra hn
      obtain ⟨e, he, -⟩ := h.covers ⟨0, Nat.pos_of_ne_zero hn⟩
      simp at he
    exact ⟨[(d, 0)], ⟨by simp, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp [hd], by simp [below, upto]⟩,
      by simp [loss], by simp [contents, occupied]⟩
  obtain ⟨a, L, h1, h2, h3, h4⟩ := list_of_bins B h.proper h.sep hne
  obtain ⟨hs1, hs2⟩ := list_sums f X _ h1
  have hgap (u v : ℝ) (hg : ∀ e ∈ B, e.2 ≤ u ∨ v ≤ e.1) : sampleMass X u v = 0 := by
    rw [OracleCount.sampleMass_card, Finset.filter_eq_empty_iff.2 fun k _ hk => ?_]
    · simp
    · obtain ⟨e, he, hx⟩ := h.covers k
      rcases hg e he with h' | h'
      · exact (hx.2.trans_le h').not_ge hk.1
      · exact (hk.2.trans_le h').not_ge hx.1
  refine ⟨(a :: L).map (leftKnot X), ⟨?_, ⟨leftKnot X a, rfl, ?_⟩,
    ⟨leftKnot X ((a :: L).getLast (by simp)), ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · exact (List.isChain_map _).2 (h1.imp fun x y hxy => ⟨hxy, FreeCuts.below_mono X hxy.le⟩)
  · simp only [leftKnot, below, Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_lt]
    intro k _
    obtain ⟨e, he, hx⟩ := h.covers k
    exact (h3 e he).1.trans hx.1
  · rw [List.getLast?_map, List.getLast?_eq_some_getLast (by simp)]; rfl
  · simp only [leftKnot, below]
    rw [Finset.filter_true_of_mem]
    · simp
    · intro k _
      obtain ⟨e, he, hx⟩ := h.covers k
      exact hx.2.trans_le (h3 e he).2
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    obtain ⟨e, he, h5 | h5⟩ := h2 x hx
    · exact h5 ▸ (hB e he).1
    · exact h5 ▸ (hB e he).2
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact ⟨le_rfl, FreeCuts.below_le_upto X x⟩
  · rw [hs1, h4 _ fun u v _ hg => ?_]
    simp [binValue, hgap u v hg]
  · have : ((contents ((a :: L).map (leftKnot X))).length : ℝ) = occupied X B := by
      rw [occupied_sum, hs2, h4 _ fun u v _ hg => ?_]
      simp [isOcc, hgap u v hg]
    exact_mod_cast this

end TameBins
