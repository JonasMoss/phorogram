module

public import AlmostSure.Basic
import Mathlib.Tactic

/-! # Counts in bins, partitions of an interval, and completion (package S2)

A bin that is not full can be cut at a zero of the gap. Both parts are occupied and have the height
of the bin, so the cost stays the same. After finitely many cuts all bins are full. This works for
every configuration, also with ties. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {w : Batch} {a b l m r x : ℝ} {P Q : Bins} {f : ℝ → ℝ} {n : ℕ}

/-! ### Counts -/

theorem countIn_eq (S : Set ℝ) [DecidablePred (· ∈ S)] (w : Batch) :
    countIn S w = (Finset.univ.filter fun i => w.2 i ∈ S).card := by
  classical
  rw [countIn, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl

theorem countIn_mono {S S' : Set ℝ} (h : S ⊆ S') (w : Batch) : countIn S w ≤ countIn S' w := by
  classical
  rw [countIn_eq, countIn_eq]
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ hi => h hi)

theorem countIn_le (S : Set ℝ) (w : Batch) : countIn S w ≤ w.1 := by
  classical
  rw [countIn_eq]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem countIn_union {S S' : Set ℝ} (h : Disjoint S S') (w : Batch) :
    countIn (S ∪ S') w = countIn S w + countIn S' w := by
  classical
  simp only [countIn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : w.2 i ∈ S
  · simp [h1, disjoint_left.mp h h1]
  · simp [h1]

/-- Number of observations to the left of x. -/
def below (w : Batch) (x : ℝ) : ℕ := countIn (Iio x) w

theorem below_mono (w : Batch) : Monotone (below w) :=
  fun _ _ h => countIn_mono (Iio_subset_Iio h) w

theorem below_add (h : l ≤ r) : below w r = below w l + cnt w l r := by
  rw [below, below, cnt, ← countIn_union, Iio_union_Ico_eq_Iio h]
  exact disjoint_left.mpr fun x hx hy => (mem_Iio.mp hx).not_ge hy.1

theorem cnt_add (h : l ≤ m) (h' : m ≤ r) : cnt w l r = cnt w l m + cnt w m r := by
  have h1 := below_add (w := w) h
  have h2 := below_add (w := w) h'
  have h3 := below_add (w := w) (h.trans h')
  omega

theorem cnt_mono {l' r' : ℝ} (h : l' ≤ l) (h' : r ≤ r') : cnt w l r ≤ cnt w l' r' :=
  countIn_mono (Ico_subset_Ico h h') w

theorem cnt_le (w : Batch) (l r : ℝ) : cnt w l r ≤ w.1 := countIn_le _ w

theorem cnt_draw (n : ℕ) (X : Fin n → ℝ) (l r : ℝ) :
    (cnt (draw n X) l r : ℝ) = n * sampleMass X l r := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cnt, countIn, draw]
  · rw [sampleMass_card, mul_div_cancel₀ _ (by positivity), cnt, countIn_eq]; rfl

/-! ### Disjoint bins -/

/-- Disjoint bins contain at most all observations. -/
theorem sum_cnt_le (h : ∀ e ∈ P, ∀ d ∈ P, e = d ∨ e.2 ≤ d.1 ∨ d.2 ≤ e.1) (w : Batch) :
    ∑ e ∈ P, cnt w e.1 e.2 ≤ w.1 := by
  classical
  simp only [cnt, countIn]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_eq (by simp)
  refine le_of_eq_of_le (b := (P.filter fun e => w.2 i ∈ Ico e.1 e.2).card) ?_ ?_
  · rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> rfl
  refine Finset.card_le_one.mpr fun e he d hd => ?_
  obtain ⟨he, h1⟩ := Finset.mem_filter.mp he
  obtain ⟨hd, h2⟩ := Finset.mem_filter.mp hd
  rcases h e he d hd with h3 | h3 | h3
  · exact h3
  · exact (h2.1.not_gt (h1.2.trans_le h3)).elim
  · exact (h1.1.not_gt (h2.2.trans_le h3)).elim

theorem card_occ_le (h : ∀ e ∈ P, ∀ d ∈ P, e = d ∨ e.2 ≤ d.1 ∨ d.2 ≤ e.1) (w : Batch) :
    (occ w P).card ≤ w.1 := by
  refine le_trans ?_ (sum_cnt_le h w)
  rw [occ, Finset.card_filter]
  exact Finset.sum_le_sum fun e _ => by split_ifs with h1 <;> omega

/-! ### Partitions of an interval -/

theorem PartOn.free : PartOn 0 1 P ↔ FreePartition P :=
  ⟨fun h => ⟨h.proper, fun _ _ => ⟨trivial, trivial⟩, h.sep, h.covers⟩,
    fun h => ⟨h.proper, h.sep, h.covers⟩⟩

theorem PartOn.empty (a : ℝ) : PartOn a a ∅ :=
  ⟨by simp, by simp, fun t ht => (ht.1.not_gt ht.2).elim⟩

theorem PartOn.single (h : a < b) : PartOn a b {(a,b)} := by
  refine ⟨?_, ?_, fun t ht => ⟨(a,b), by simp, ht⟩⟩
  · simp [h]
  · simp only [Finset.mem_singleton]
    rintro e rfl d rfl; exact Or.inl rfl

theorem PartOn.union (hP : PartOn a m P) (hQ : PartOn m b Q) (h1 : a ≤ m) (h2 : m ≤ b) :
    PartOn a b (P ∪ Q) := by
  constructor
  · intro e he
    rcases Finset.mem_union.mp he with h | h
    · have := hP.proper e h; exact ⟨this.1, this.2.1, this.2.2.trans h2⟩
    · have := hQ.proper e h; exact ⟨h1.trans this.1, this.2.1, this.2.2⟩
  · intro e he d hd
    rcases Finset.mem_union.mp he with h | h <;> rcases Finset.mem_union.mp hd with h' | h'
    · exact hP.sep e h d h'
    · exact Or.inr (Or.inl ((hP.proper e h).2.2.trans (hQ.proper d h').1))
    · exact Or.inr (Or.inr ((hP.proper d h').2.2.trans (hQ.proper e h).1))
    · exact hQ.sep e h d h'
  · intro t ht
    rcases lt_or_ge t m with h | h
    · obtain ⟨e, he, h3⟩ := hP.covers t ⟨ht.1, h⟩
      exact ⟨e, Finset.mem_union_left _ he, h3⟩
    · obtain ⟨e, he, h3⟩ := hQ.covers t ⟨h, ht.2⟩
      exact ⟨e, Finset.mem_union_right _ he, h3⟩

theorem PartOn.disjoint (hP : PartOn a m P) (hQ : PartOn m b Q) : Disjoint P Q := by
  refine Finset.disjoint_left.mpr fun e h h' => ?_
  have h1 := hP.proper e h
  have h2 := hQ.proper e h'
  linarith

theorem PartOn.split (h : PartOn a b P) (he : (l,r) ∈ P) (hlx : l < x) (hxr : x < r) :
    PartOn a b (splitBin P l x r) := by
  obtain ⟨hl, _, hr⟩ := h.proper _ he
  simp only at hl hr
  have old (e : ℝ × ℝ) (he' : e ∈ P.erase (l,r)) : e.2 ≤ l ∨ r ≤ e.1 := by
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp he'
    exact (h.sep _ hb _ he).resolve_left hne
  unfold splitBin
  constructor
  · intro e he'
    simp only [Finset.mem_insert] at he'
    rcases he' with rfl | rfl | hm
    · exact ⟨hl, hlx, hxr.le.trans hr⟩
    · exact ⟨hl.trans hlx.le, hxr, hr⟩
    · exact h.proper _ (Finset.mem_erase.mp hm).2
  · intro e he' d hd'
    simp only [Finset.mem_insert] at he' hd'
    rcases he' with rfl | rfl | hm <;> rcases hd' with rfl | rfl | hn
    · exact Or.inl rfl
    · exact Or.inr (Or.inl le_rfl)
    · exact Or.inr ((old _ hn).symm.imp_left (hxr.le.trans ·))
    · exact Or.inr (Or.inr le_rfl)
    · exact Or.inl rfl
    · exact Or.inr ((old _ hn).symm.imp_right (·.trans hlx.le))
    · exact Or.inr ((old _ hm).imp_right (hxr.le.trans ·))
    · exact Or.inr ((old _ hm).imp_left (·.trans hlx.le))
    · exact h.sep _ (Finset.mem_erase.mp hm).2 _ (Finset.mem_erase.mp hn).2
  · intro t ht
    obtain ⟨e, he', ht'⟩ := h.covers _ ht
    by_cases heq : e = (l,r)
    · subst e
      rcases lt_or_ge t x with htx | htx
      · exact ⟨(l,x), by simp, ht'.1, htx⟩
      · exact ⟨(x,r), by simp, htx, ht'.2⟩
    · exact ⟨e, by simp [heq, he'], ht'⟩

theorem PartOn.split_sum {M : Type*} [AddCommMonoid M] (hB : PartOn a b P) (he : (l,r) ∈ P)
    (hlx : l < x) (hxr : x < r) (φ : ℝ × ℝ → M) :
    ∑ e ∈ splitBin P l x r, φ e + φ (l,r) = ∑ e ∈ P, φ e + (φ (l,x) + φ (x,r)) := by
  have h1 : (l,x) ∉ P := fun hm => by
    rcases hB.sep _ hm _ he with h | h | h
    · simp only [Prod.mk.injEq, true_and] at h; linarith
    · simp only at h; linarith
    · simp only at h; linarith
  have h2 : (x,r) ∉ P := fun hm => by
    rcases hB.sep _ hm _ he with h | h | h
    · simp only [Prod.mk.injEq, and_true] at h; linarith
    · simp only at h; linarith
    · simp only at h; linarith
  have h3 : (l,x) ∉ insert (x,r) (P.erase (l,r)) := by simp [h1, hlx.ne]
  have h4 : (x,r) ∉ P.erase (l,r) := by simp [h2]
  rw [splitBin, Finset.sum_insert h3, Finset.sum_insert h4, ← Finset.add_sum_erase P _ he]
  abel

/-! ### Completion -/

/-- One cut at a zero of the gap. Both parts are occupied and the cost does not change. -/
theorem cut_full (hlr : l < r) (h : ¬ Full w l r) : ∃ x, l < x ∧ x < r ∧ 0 < cnt w l x ∧
    0 < cnt w x r ∧ ∀ (f : ℝ → ℝ) (n : ℕ), Continuous f →
      binCost f n w (l,x) + binCost f n w (x,r) = binCost f n w (l,r) := by
  unfold Full at h
  push Not at h
  obtain ⟨k, h1, h2, h3⟩ := h
  set N := cnt w l r with hN
  have hw := sub_pos.mpr hlr
  have hk : (0:ℝ) < k := by exact_mod_cast h1
  have hkN : (k:ℝ) < N := by exact_mod_cast h2
  have hN0 : (0:ℝ) < N := hk.trans hkN
  set x := l + k * ((r-l)/N) with hx
  have e1 : x - l = k*((r-l)/N) := by rw [hx]; ring
  have e2 : r - x = (N-k)*((r-l)/N) := by rw [hx]; field_simp; ring
  have hlx : l < x := by rw [← sub_pos, e1]; positivity
  have hxr : x < r := by rw [← sub_pos, e2]; exact mul_pos (sub_pos.mpr hkN) (by positivity)
  have h4 := cnt_add (w := w) hlx.le hxr.le
  rw [← hN, h3] at h4
  have h5 : (cnt w x r : ℝ) = N - k := by rw [h4]; push_cast; ring
  refine ⟨x, hlx, hxr, by omega, by omega, fun f n hf => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [binCost]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h6 : (cnt w l x : ℝ) / (n*(x-l)) = N/(n*(r-l)) := by
    rw [h3, e1]; field_simp
  have h7 : (cnt w x r : ℝ) / (n*(r-x)) = N/(n*(r-l)) := by
    have := sub_pos.mpr hkN
    rw [h5, e2]; field_simp
  have hc : Continuous fun y => (f y - N/(n*(r-l)))^2 := by fun_prop
  simp only [binCost]
  rw [h6, h7, ← mul_add, intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

/-- **Completion inside an interval**, for every configuration. Full bins are kept. -/
theorem complete (hP : PartOn a b P) (w : Batch) :
    ∃ Q, PartOn a b Q ∧ (∀ e ∈ Q, Full w e.1 e.2) ∧
      (∀ e ∈ Q, ∃ d ∈ P, d.1 ≤ e.1 ∧ e.2 ≤ d.2) ∧ (∀ e ∈ P, Full w e.1 e.2 → e ∈ Q) ∧
      ∀ (f : ℝ → ℝ) (n : ℕ), Continuous f →
        ∑ e ∈ Q, binCost f n w e = ∑ e ∈ P, binCost f n w e := by
  obtain ⟨m, hm⟩ : ∃ m, w.1 - (occ w P).card = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing P with
  | _ m ih =>
    by_cases hF : ∀ e ∈ P, Full w e.1 e.2
    · exact ⟨P, hP, hF, fun e he => ⟨e, he, le_rfl, le_rfl⟩, fun e he _ => he, fun _ _ _ => rfl⟩
    push Not at hF
    obtain ⟨⟨l, r⟩, he, hF⟩ := hF
    have hlr : l < r := (hP.proper _ he).2.1
    obtain ⟨x, h1, h2, h3, h4, h5⟩ := cut_full hlr hF
    have hS := hP.split he h1 h2
    have h6 : (occ w (splitBin P l x r)).card = (occ w P).card + 1 := by
      have h7 := hP.split_sum he h1 h2 fun e => if 0 < cnt w e.1 e.2 then 1 else 0
      have h8 : 0 < cnt w l r := h3.trans_le (cnt_mono le_rfl h2.le)
      simp only [h3, h4, h8, ite_true] at h7
      simp only [occ, Finset.card_filter]
      omega
    have h7 := card_occ_le hS.sep w
    obtain ⟨Q, q1, q2, q3, q4, q5⟩ := ih _ (by omega) hS rfl
    refine ⟨Q, q1, q2, fun e hq => ?_, fun e hp hf => ?_, fun f n hf => ?_⟩
    · obtain ⟨d, hd, d1, d2⟩ := q3 e hq
      simp only [splitBin, Finset.mem_insert] at hd
      rcases hd with rfl | rfl | hd
      · exact ⟨_, he, d1, d2.trans h2.le⟩
      · exact ⟨_, he, h1.le.trans d1, d2⟩
      · exact ⟨d, (Finset.mem_erase.mp hd).2, d1, d2⟩
    · refine q4 e ?_ hf
      have : e ≠ (l,r) := by rintro rfl; exact hF hf
      simp [splitBin, this, hp]
    · have h8 := hP.split_sum he h1 h2 fun e => binCost f n w e
      rw [q5 f n hf]
      have h9 := h5 f n hf
      linarith

end OracleCount.AlmostSure
