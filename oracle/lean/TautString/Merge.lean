module

public import TautString.Tube
public import StepCounts.Bound

/-! # Merging bins with equal slopes

A path that turns up only at the upper wall and down only at the lower wall may have neighbouring
bins with the same slope. Such bins can be merged, and the path does not change. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.TautString

variable {B : Bins} {v : ℝ × ℝ → ℝ} {l x r : ℝ} {up lo : ℝ → Prop}

theorem merge_stepFn (h : FreePartition B) (he : (l, x) ∈ B) (hg : (x, r) ∈ B)
    (hv : v (l, x) = v (x, r)) :
    stepFn (mergeBin B l x r) (fun e => if e = (l, r) then v (l, x) else v e) = stepFn B v := by
  have hlx : l < x := (h.proper _ he).2.1
  have hxr : x < r := (h.proper _ hg).2.1
  have hg' : (x, r) ∈ B.erase (l, x) := Finset.mem_erase.mpr ⟨by simp [hlx.ne'], hg⟩
  have hnB : (l, r) ∉ B := by
    intro hb
    rcases h.sep _ hb _ he with h' | h' | h'
    · simp only [Prod.mk.injEq, true_and] at h'; linarith
    · simp only at h'; linarith
    · simp only at h'; linarith
  have hn : (l, r) ∉ (B.erase (l, x)).erase (x, r) := fun hm =>
    hnB (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2
  funext y
  unfold stepFn mergeBin
  rw [Finset.sum_insert hn, ← Finset.add_sum_erase B _ he, ← Finset.add_sum_erase _ _ hg', ← add_assoc]
  congr 1
  · simp only [ite_true, ← hv]
    by_cases h1 : y ∈ Ico l r
    · by_cases h2 : y < x
      · simp [indicator, h1.1, h1.2, h2, h2.not_ge]
      · simp [indicator, h1.1, h1.2, h2, not_lt.mp h2]
    · have h3 : y ∉ Ico l x := fun h => h1 ⟨h.1, h.2.trans hxr⟩
      have h4 : y ∉ Ico x r := fun h => h1 ⟨hlx.le.trans h.1, h.2⟩
      simp [indicator_of_notMem, h1, h3, h4]
  · refine Finset.sum_congr rfl fun e he' => ?_
    have : e ≠ (l, r) := fun h => hn (h ▸ he')
    simp [this]

/-- Merge until neighbouring slopes differ. -/
theorem merge_all (h : FreePartition B) (hturn : ∀ e ∈ B, ∀ e' ∈ B, e.2 = e'.1 →
      (v e < v e' → up e.2) ∧ (v e' < v e → lo e.2)) :
    ∃ C u, FreePartition C ∧ stepFn C u = stepFn B v ∧ ∀ e ∈ C, ∀ e' ∈ C, e.2 = e'.1 →
      (u e < u e' ∧ up e.2) ∨ (u e' < u e ∧ lo e.2) := by
  induction hN : B.card using Nat.strong_induction_on generalizing B v with
  | _ N ih =>
  by_cases hall : ∀ e ∈ B, ∀ e' ∈ B, e.2 = e'.1 → v e ≠ v e'
  · refine ⟨B, v, h, rfl, fun e he e' he' hee => ?_⟩
    rcases lt_or_gt_of_ne (hall e he e' he' hee) with h1 | h1
    · exact .inl ⟨h1, (hturn e he e' he' hee).1 h1⟩
    · exact .inr ⟨h1, (hturn e he e' he' hee).2 h1⟩
  push Not at hall
  obtain ⟨⟨l, x⟩, he, ⟨x', r⟩, hg, hx, hv⟩ := hall
  simp only at hx
  subst hx
  have hcard := h.merge_card he hg
  suffices hnew : ∀ e ∈ mergeBin B l x r, ∀ e' ∈ mergeBin B l x r, e.2 = e'.1 →
      ((if e = (l, r) then v (l, x) else v e) < (if e' = (l, r) then v (l, x) else v e') → up e.2) ∧
      ((if e' = (l, r) then v (l, x) else v e') < (if e = (l, r) then v (l, x) else v e) → lo e.2) by
    obtain ⟨C, u, h1, h2, h3⟩ := ih (mergeBin B l x r).card (by omega) (h.merge he hg)
      (v := fun e => if e = (l, r) then v (l, x) else v e) hnew rfl
    exact ⟨C, u, h1, h2.trans (merge_stepFn h he hg hv), h3⟩
  have hlx : l < x := (h.proper _ he).2.1
  have hxr : x < r := (h.proper _ hg).2.1
  have hold {e : ℝ × ℝ} (h1 : e ∈ mergeBin B l x r) : e = (l, r) ∨ e ∈ B := by
    simp only [mergeBin, Finset.mem_insert, Finset.mem_erase] at h1
    exact h1.imp id fun h => h.2.2
  intro e h1 e' h2 hee
  by_cases h3 : e = (l, r) <;> by_cases h4 : e' = (l, r)
  · rw [h3, h4] at hee; simp only at hee; linarith
  · have := hturn _ hg e' ((hold h2).resolve_left h4) (by rw [← hee, h3])
    simp only [h3, h4, ite_true, ite_false, hv]
    exact this
  · have := hturn e ((hold h1).resolve_left h3) _ he (by rw [hee, h4])
    simp only [h3, h4, ite_true, ite_false]
    exact this
  · have := hturn e ((hold h1).resolve_left h3) e' ((hold h2).resolve_left h4) hee
    simp only [h3, h4, ite_false]
    exact this

end OracleCount.TautString
