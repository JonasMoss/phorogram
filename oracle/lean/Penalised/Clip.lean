module
public import Penalised.Template
public import Penalised.Energy
import Mathlib.Tactic

/-! Insert one or two cuts without introducing any other new interior knots. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local


variable {a b c s t x : ℝ} {l : List Bin}

theorem HasCut.prepend (h : HasCut b c x l) (hab : a + 1 ≤ b) :
    HasCut a c x ((a,b)::l) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact ⟨_,_, .cons hab hu,hv,rfl⟩

theorem HasCut.of_cons (h : HasCut a c x ((a,b)::l)) : x = a ∨ HasCut b c x l := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  cases u with
  | nil => cases hu; exact Or.inl rfl
  | cons d u =>
    obtain ⟨rfl, he'⟩ := List.cons.inj he
    cases hu with
    | cons _ tail => exact Or.inr ⟨_,_,tail,hv,he'⟩

theorem HasCut.of_empty (h : HasCut a a x []) : x = a := by
  obtain ⟨_,_,hu,hv,_⟩ := h
  exact le_antisymm hv.ordered hu.ordered

theorem single_clip (h : Tiles a b l) (ha : a ≤ s) (hb : s ≤ b) (y : ℝ → ℝ) :
    ∃ t u v, |t-s| ≤ 1 ∧ Tiles a t u ∧ Tiles t b v ∧
      total (energy y) l ≤ total (energy y) u + total (energy y) v ∧
      (l.length ≤ u.length + v.length ∧ u.length + v.length ≤ l.length + 1) ∧
      ∀ x, x ≠ t → (HasCut a t x u ∨ HasCut t b x v) → HasCut a b x l := by
  induction h with
  | nil =>
    refine ⟨s, [], [], ?_⟩
    obtain rfl := le_antisymm ha hb
    exact ⟨by simp, .nil _, .nil _, by simp [total], by simp, fun _ _ h => h.elim id id⟩
  | @cons a d b l had hdb ih =>
    by_cases hleft : s ≤ a + 1
    · refine ⟨a, [], _, abs_le.mpr ⟨by linarith, by linarith⟩, .nil _, .cons had hdb,
        by simp [total], by simp, ?_⟩
      intro x hx h
      exact h.resolve_left fun hc => hx hc.of_empty
    by_cases hright : d ≤ s
    · obtain ⟨t,u,v,ht,hu,hv,he,hn,hc⟩ := ih hright hb
      refine ⟨t, (a,d)::u, v, ht, .cons had hu, hv, ?_, ?_, ?_⟩
      · simp only [total,List.map_cons,List.sum_cons] at he ⊢
        linarith
      · simp only [List.length_cons]
        omega
      · intro x hx h
        rcases h with h | h
        · rcases h.of_cons with rfl | h
          · exact ⟨[], _, .nil _, .cons had hdb, rfl⟩
          exact (hc _ hx (Or.inl h)).prepend had
        exact (hc _ hx (Or.inr h)).prepend had
    by_cases hnear : d ≤ s+1
    · refine ⟨d, [(a,d)], l, abs_le.mpr ⟨by linarith,by linarith⟩,
        .cons had (.nil _), hdb, by simp [total], by simp; omega, ?_⟩
      intro x hx h
      rcases h with h | h
      · rcases h.of_cons with rfl | h
        · exact ⟨[], _, .nil _, .cons had hdb, rfl⟩
        exact (hx h.of_empty).elim
      exact h.prepend had
    refine ⟨s, [(a,s)], (s,d)::l, by simp,
      .cons (by linarith) (.nil _), .cons (by linarith) hdb, ?_, ?_, ?_⟩
    · simp only [total,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
      linarith [energy_split (x := s) (a := a) (b := d) y (by linarith) (by linarith)]
    · simp only [List.length_cons, List.length_nil]
      omega
    · intro x hx h
      rcases h with h | h
      · rcases h.of_cons with rfl | h
        · exact ⟨[], _, .nil _, .cons had hdb, rfl⟩
        exact (hx h.of_empty).elim
      exact (h.of_cons.resolve_left hx).prepend had

theorem double_clip (h : Tiles a b l) (ha : a ≤ c-4) (hb : c+4 ≤ b) (y : ℝ → ℝ) :
    ∃ d e u v z, |d-(c-4)| ≤ 1 ∧ |e-(c+4)| ≤ 1 ∧ Tiles a d u ∧ Tiles d e v ∧
      Tiles e b z ∧ total (energy y) l ≤ total (energy y) u + total (energy y) v +
      total (energy y) z ∧
      (l.length ≤ u.length + v.length + z.length ∧ u.length + v.length + z.length ≤ l.length + 2) ∧
      ∀ x, d < x → x < e → HasCut d e x v → HasCut a b x l := by
  obtain ⟨d,u,k,hd,hu,hk,h₁,h₂,hleft⟩ := single_clip h ha (by linarith) y
  have hd' := (abs_le.mp hd).2
  obtain ⟨e,v,z,he,hv,hz,h₃,h₄,hright⟩ := single_clip hk (by linarith) hb y
  refine ⟨d,e,u,v,z,hd,he,hu,hv,hz,by linarith,by omega,?_⟩
  intro x hx hxe hc
  exact hleft x hx.ne' (Or.inr (hright x hxe.ne (Or.inl hc)))

end OracleCount.Penalised.Local
