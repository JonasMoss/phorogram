import Greedy.FewCubes

/-!
# Changing a histogram between two places

`split_left` and `split_right` cut a histogram at a place α or β. The bins between the last knot before
α and the first knot after β can then be exchanged for others.
-/

open MeasureTheory Set OracleCount GreedyStuck GreedyAffine GreedyLimits GreedyPool
noncomputable section
namespace GreedyFew

variable {n : ℕ} {b : ℝ} {X : Fin n → ℝ} {l r : Cut (List.ofFn X)}

theorem split_left (hn : 0 < n) {α : ℝ} (cs : List (Cut (List.ofFn X))) : ∀ {l}, Cuts l cs r → pos l < α →
    ∃ u cs2 K, pos u < α ∧ l.x ≤ u.x ∧ (u = l ∨ u ∈ cs) ∧ Cuts u cs2 r ∧ (∀ c ∈ cs2, α ≤ pos c ∧ c ∈ cs) ∧
      loss (line b) l cs r = K + loss (line b) u cs2 r ∧
      ∀ cs3, Cuts u cs3 r → ∃ cs4, Cuts l cs4 r ∧ (∀ c ∈ cs4, c ∈ cs ∨ c ∈ cs3) ∧
        loss (line b) l cs4 r = K + loss (line b) u cs3 r := by
  induction cs with
  | nil =>
    intro l h hl
    exact ⟨l, [], 0, hl, le_rfl, Or.inl rfl, h, by simp, by simp, fun cs3 h3 => ⟨cs3, h3, by simp, by simp⟩⟩
  | cons c cs ih =>
    intro l h hl
    obtain ⟨h1, h2⟩ := increasing_cons.mp h
    rcases lt_or_ge (pos c) α with hc | hc
    · obtain ⟨u, cs2, K, a1, a2, a3, a4, a5, a6, a7⟩ := ih h2 hc
      refine ⟨u, cs2, loss (line b) l [] c + K, a1, h1.le.trans a2, Or.inr ?_, a4,
        fun d hd => ⟨(a5 d hd).1, List.mem_cons_of_mem _ (a5 d hd).2⟩, by rw [cons_loss h1 h2, a6]; ring, fun cs3 h3 => ?_⟩
      · rcases a3 with rfl | a3
        · simp
        · exact List.mem_cons_of_mem _ a3
      · obtain ⟨cs4, b1, b2, b3⟩ := a7 cs3 h3
        refine ⟨c :: cs4, increasing_cons.mpr ⟨h1, b1⟩, fun d hd => ?_, by rw [cons_loss h1 b1, b3]; ring⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · simp
        · exact (b2 d hd).imp_left (List.mem_cons_of_mem _)
    · refine ⟨l, c :: cs, 0, hl, le_rfl, Or.inl rfl, h, fun d hd => ⟨?_, hd⟩, by simp,
        fun cs3 h3 => ⟨cs3, h3, fun d hd => Or.inr hd, by simp⟩⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc
      · exact hc.trans ((pos_le hn).mpr (h2.mem d hd).1.le)

theorem split_right {β : ℝ} (cs : List (Cut (List.ofFn X))) : ∀ {l}, Cuts l cs r → β < pos r →
    ∃ v cs1 K, β < pos v ∧ v.x ≤ r.x ∧ (v = r ∨ v ∈ cs) ∧ Cuts l cs1 v ∧ (∀ c ∈ cs1, pos c ≤ β ∧ c ∈ cs) ∧
      loss (line b) l cs r = loss (line b) l cs1 v + K ∧
      ∀ u cs3, Cuts u cs3 v → ∃ cs4, Cuts u cs4 r ∧ (∀ c ∈ cs4, c ∈ cs ∨ c ∈ cs3) ∧
        loss (line b) u cs4 r = loss (line b) u cs3 v + K := by
  induction cs with
  | nil =>
    intro l h hr
    exact ⟨r, [], 0, hr, le_rfl, Or.inl rfl, h, by simp, by simp, fun u cs3 h3 => ⟨cs3, h3, by simp, by simp⟩⟩
  | cons c cs ih =>
    intro l h hr
    obtain ⟨h1, h2⟩ := increasing_cons.mp h
    rcases lt_or_ge β (pos c) with hc | hc
    · refine ⟨c, [], loss (line b) c cs r, hc, h2.lt.le, by simp, increasing_nil.mpr h1, by simp,
        cons_loss h1 h2, fun u cs3 h3 => ⟨cs3 ++ c :: cs, cuts_append h3 h2, fun d hd => ?_,
          loss_append (line_cont b) h3 h2⟩⟩
      rcases List.mem_append.mp hd with hd | hd
      · exact Or.inr hd
      · exact Or.inl hd
    · obtain ⟨v, cs1, K, a1, a2, a3, a4, a5, a6, a7⟩ := ih h2 hr
      refine ⟨v, c :: cs1, K, a1, a2, a3.imp_right (List.mem_cons_of_mem _), increasing_cons.mpr ⟨h1, a4⟩,
        fun d hd => ?_, by rw [cons_loss h1 h2, cons_loss h1 a4, a6]; ring, fun u cs3 h3 => ?_⟩
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact ⟨hc, by simp⟩
        · exact ⟨(a5 d hd).1, List.mem_cons_of_mem _ (a5 d hd).2⟩
      · obtain ⟨cs4, b1, b2, b3⟩ := a7 u cs3 h3
        exact ⟨cs4, b1, fun d hd => (b2 d hd).imp_left (List.mem_cons_of_mem _), b3⟩

/-- **Exchange.** The bins of a histogram between the last knot u before α and the first knot v after β
can be replaced. -/
theorem exchange (hn : 0 < n) {α β : ℝ} {cs : List (Cut (List.ofFn X))} (h : Cuts l cs r) (hα : pos l < α)
    (hβ : β < pos r) :
    ∃ u v mid, pos u < α ∧ β < pos v ∧ l.x ≤ u.x ∧ v.x ≤ r.x ∧ (u = l ∨ u ∈ cs) ∧ (v = r ∨ v ∈ cs) ∧
      Cuts u mid v ∧ (∀ c ∈ mid, α ≤ pos c ∧ pos c ≤ β ∧ c ∈ cs) ∧
      ∀ new, Cuts u new v → ∃ cs', Cuts l cs' r ∧ (∀ c ∈ cs', c ∈ cs ∨ c ∈ new) ∧
        loss (line b) l cs' r = loss (line b) l cs r - loss (line b) u mid v + loss (line b) u new v := by
  obtain ⟨u, cs2, K, a1, a2, a3, a4, a5, a6, a7⟩ := split_left (b := b) hn cs h hα
  obtain ⟨v, mid, K', b1, b2, b3, b4, b5, b6, b7⟩ := split_right (b := b) (β := β) cs2 a4 hβ
  refine ⟨u, v, mid, a1, b1, a2, b2, a3, b3.imp_right fun h => (a5 v h).2, b4,
    fun c hc => ⟨(a5 c (b5 c hc).2).1, (b5 c hc).1, (a5 c (b5 c hc).2).2⟩, fun new h3 => ?_⟩
  obtain ⟨cs3, c1, c2, c3⟩ := b7 u new h3
  obtain ⟨cs4, d1, d2, d3⟩ := a7 cs3 c1
  refine ⟨cs4, d1, fun c hc => ?_, by rw [d3, c3, a6, b6]; ring⟩
  rcases d2 c hc with h | h
  · exact Or.inl h
  · exact (c2 c h).imp_left fun h => (a5 c h).2

end GreedyFew
