module

public import CountClt.LimitDefs
public import AlmostSure.Regular
public import SharpRisk.Interior
import Mathlib.Tactic

/-! # Partitions with two given knots

Line 2a of `oracle/notes/variance-limit-lean.md`. The bins between two knots u and v of a partition
of [0,1) are a partition of [u,v), and every partition of [u,v) can be continued to [0,1). So the
extreme counts of an interval belong to partitions of [0,1) that are nearly optimal on it. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot SharpRisk SharpCount OracleCount.AlmostSure

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B P : Bins} {u v e : ℝ}
  {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-- The bins between u and v. -/
def winPart (u v : ℝ) (B : Bins) : Bins := B.filter fun e => u ≤ e.1 ∧ e.2 ≤ v

/-- A knot cuts no bin. -/
theorem knot_side (hB : FreePartition B) {x : ℝ} (hx : SharpRisk.IsKnot B x) {d : ℝ × ℝ}
    (hd : d ∈ B) : d.2 ≤ x ∨ x ≤ d.1 := by
  obtain ⟨e, he, h⟩ := hx
  have h1 := (hB.proper e he).2.1
  have h2 := (hB.proper d hd).2.1
  rcases hB.sep d hd e he with rfl | h3 | h3 <;> rcases h with rfl | rfl
  · exact .inr le_rfl
  · exact .inl le_rfl
  · exact .inl h3
  · exact .inl (h3.trans h1.le)
  · exact .inr (h1.le.trans h3)
  · exact .inr h3

theorem winPart_on (hB : FreePartition B) (hu : SharpRisk.IsKnot B u) (hv : SharpRisk.IsKnot B v) :
    PartOn u v (winPart u v B) := by
  refine ⟨fun d hd => ?_, fun d hd d' hd' => ?_, fun t ht => ?_⟩
  · obtain ⟨hd, h1, h2⟩ := Finset.mem_filter.mp hd
    exact ⟨h1, (hB.proper d hd).2.1, h2⟩
  · exact hB.sep d (Finset.mem_filter.mp hd).1 d' (Finset.mem_filter.mp hd').1
  · obtain ⟨d, hd, h1⟩ := hB.covers t ⟨(hu.mem hB).1.trans ht.1, ht.2.trans_le (hv.mem hB).2⟩
    refine ⟨d, Finset.mem_filter.mpr ⟨hd, ?_, ?_⟩, h1⟩
    · exact (knot_side hB hu hd).resolve_left fun h => (h1.2.trans_le h).not_ge ht.1
    · exact (knot_side hB hv hd).resolve_right fun h => (ht.2.trans_le h).not_ge h1.1

/-- The cost of the bins between two knots is the squared error there. -/
theorem winCost_part (hf : Continuous f) (hB : FreePartition B) (hu : SharpRisk.IsKnot B u)
    (hv : SharpRisk.IsKnot B v) (huv : u ≤ v) :
    winCost f n (draw n X) (winPart u v B) = n*sqErr f X B u v := by
  have hP := winPart_on hB hu hv
  rw [sqErr, ← hP.sum_integral huv (hist_err_int hf X hB (hu.mem hB).1 huv (hv.mem hB).2),
    Finset.mul_sum, winCost]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := (Finset.mem_filter.mp hd).1
  have h1 := (hB.proper d hd').2.1.le
  rw [binCost, intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h1,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
  have h2 := sampleMass_eq_cnt (draw n X) d.1 d.2
  change sampleMass X d.1 d.2 = _/(n:ℝ) at h2
  rw [hB.histogram_eq X hd' hx, sampleHeight, h2, div_div]
  ring

theorem occIn_eq (X : Fin n → ℝ) (u v : ℝ) (B : Bins) :
    occIn X u v B = (occ (draw n X) (winPart u v B)).card := by
  rw [occIn, occ, winPart, Finset.filter_filter]
  congr 1
  refine Finset.filter_congr fun d _ => ?_
  have h2 := sampleMass_eq_cnt (draw n X) d.1 d.2
  change sampleMass X d.1 d.2 = _/(n:ℝ) at h2
  rw [h2, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    by_contra h3
    rw [Nat.eq_zero_of_not_pos h3] at h
    simp at h
  · intro h
    have h3 : cnt (draw n X) d.1 d.2 ≤ n := cnt_le _ _ _
    have h4 : (0:ℝ) < cnt (draw n X) d.1 d.2 := by exact_mod_cast h
    have h5 : (0:ℝ) < n := by exact_mod_cast h.trans_le h3
    positivity

/-- Every partition of [u,v) is the part of a partition of [0,1). -/
theorem exists_extend (hP : PartOn u v P) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ B, FreePartition B ∧ SharpRisk.IsKnot B u ∧ SharpRisk.IsKnot B v ∧ winPart u v B = P := by
  have side {a b : ℝ} (h : a ≤ b) : ∃ Q, PartOn a b Q := by
    rcases h.eq_or_lt with rfl | h
    · exact ⟨∅, .empty a⟩
    · exact ⟨_, .single h⟩
  obtain ⟨Q, hQ⟩ := side hu
  obtain ⟨R, hR⟩ := side hv
  have h1 := (hQ.union hP hu huv.le).union hR (hu.trans huv.le) hv
  refine ⟨_, PartOn.free.mp h1, ?_, ?_, ?_⟩
  · obtain ⟨d, hd, h2⟩ := hP.covers u ⟨le_rfl, huv⟩
    exact ⟨d, by simp [hd], .inl (le_antisymm (hP.proper d hd).1 h2.1)⟩
  · obtain ⟨d, hd, h2⟩ : ∃ d ∈ P, d.2 = v := by
      by_contra! h
      -- the largest right end
      have hne : P.Nonempty := (hP.covers u ⟨le_rfl, huv⟩).imp fun _ h => h.1
      obtain ⟨d, hd, hmax⟩ := P.exists_max_image (fun d => d.2) hne
      have h3 := hP.proper d hd
      obtain ⟨d', hd', h4⟩ := hP.covers d.2 ⟨h3.1.trans h3.2.1.le, h3.2.2.lt_of_ne (h d hd)⟩
      exact (h4.2.trans_le (hmax d' hd')).false
    exact ⟨d, by simp [hd], .inr h2.symm⟩
  · ext d
    simp only [winPart, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨(hd | hd) | hd, h2, h3⟩
      · have := hQ.proper d hd; linarith
      · exact hd
      · have := hR.proper d hd; linarith
    · intro hd
      exact ⟨.inl (.inr hd), (hP.proper d hd).1, (hP.proper d hd).2.2⟩

theorem IsWin.mem (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) (h : u < v) (w : Batch) :
    ∃ m ∈ winCounts f n u v w, win f n u v w = m := by
  rcases hw with rfl | rfl
  · exact ⟨_, (win_mem hf hn h w).1, rfl⟩
  · exact ⟨_, (win_mem hf hn h w).2, rfl⟩

/-- **A nearly optimal partition with the extreme count.** -/
theorem exists_winFit (hf : Continuous f) (hw : IsWin win) (hn : 0 < n) (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) (he : 0 < e) (X : Fin n → ℝ) :
    ∃ B, WinFit f X u v e B ∧ (occIn X u v B : ℝ) = win f n u v (draw n X) := by
  obtain ⟨m, hm, h1⟩ := hw.mem hf hn huv (draw n X)
  obtain ⟨P, hP, h2, h3⟩ := hm e he
  obtain ⟨B, hB, k1, k2, rfl⟩ := exists_extend hP hu huv hv
  refine ⟨B, ⟨hB, k1, k2, fun Q hQ => ?_⟩, ?_⟩
  · rw [← winCost_part hf hB k1 k2 huv.le]; exact h2 Q hQ
  · rw [h1, occIn_eq, h3]

/-- The cost is at most the one of a single bin. -/
theorem WinFit.single (h : WinFit f X u v e B) (huv : u < v) :
    n*sqErr f X B u v ≤ binCost f n (draw n X) (u,v) + e := by
  simpa [winCost] using h.near _ (.single huv)

end OracleCount.CLT
