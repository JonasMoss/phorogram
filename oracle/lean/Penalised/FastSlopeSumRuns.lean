module
public import Penalised.FastSlopeSumSandwich
import Mathlib.Tactic

/-! Isolation of small bins on an entire tile, including both edges.
See oracle/notes/response-profile.md, Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumRuns
open ShapeReplace
open scoped Classical

variable {B : Bins} {x y a b c d l r R h t : ℝ}

/-- Three forbidden patterns. An anchor has width at least the threshold t. -/
structure Excluded (B : Bins) (t : ℝ) : Prop where
  four : ∀ {a b c d e : ℝ}, (a,b) ∈ B → (b,c) ∈ B → (c,d) ∈ B → (d,e) ∈ B →
    b-a < t → c-b < t → d-c < t → e-d < t → False
  left : ∀ {a b c d : ℝ}, (a,b) ∈ B → (b,c) ∈ B → (c,d) ∈ B →
    t ≤ b-a → c-b < t → d-c < t → False
  right : ∀ {a b c d : ℝ}, (a,b) ∈ B → (b,c) ∈ B → (c,d) ∈ B →
    b-a < t → c-b < t → t ≤ d-c → False

theorem before (hB : Piece x y B) (he : (l,r) ∈ B) (hx : x < l) :
    ∃ a, (a,l) ∈ B := by
  have hy : l < y := (hB.proper _ he).2.1.trans_le (hB.proper _ he).2.2
  let F := fun t : ℝ => if t = l then (1:ℝ) else 0
  have hs := ShapePatch.sum_sub hB (hx.trans hy) F
  rw [Finset.sum_sub_distrib,show F y = 0 by simp [F,hy.ne'],
    show F x = 0 by simp [F,hx.ne],sub_zero] at hs
  have hu : 1 ≤ ∑ e ∈ B, F e.1 :=
    (show 1 = F (l,r).1 by simp [F]).trans_le
      (Finset.single_le_sum (f := fun e : ℝ × ℝ => F e.1)
        (fun _ _ => by unfold F; split <;> norm_num) he)
  by_contra hn
  have hz : ∑ e ∈ B, F e.2 = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ ha
    exact ite_eq_right (fun h : b = l => hn ⟨a,h ▸ ha⟩)
  linarith only [hu,hs,hz]

theorem after (hB : Piece x y B) (he : (l,r) ∈ B) (hy : r < y) :
    ∃ b, (r,b) ∈ B := by
  obtain ⟨hl,hr,_⟩ := hB.proper _ he
  obtain ⟨⟨a,b⟩,ha,hz⟩ := hB.covers r ⟨hl.trans hr.le,hy⟩
  change a ≤ r ∧ r < b at hz
  have heq : r = a := by
    rcases hB.sep (l,r) he (a,b) ha with h|h|h
    · exact (hz.2.ne (congrArg Prod.snd h)).elim
    · exact h.antisymm hz.1
    exact ((hr.trans hz.2).not_ge h).elim
  exact ⟨b,heq.symm ▸ ha⟩

variable (hB : Piece x y B) (hR : 0 < R) (hh : 0 < h) (hlen : 4*(R*h) ≤ y-x)
    (hw : ∀ e ∈ B, e.2-e.1 < R*h) (H : Excluded B t)
include hB hR hh hlen hw H

/-- Extend a triple at an available end. At an edge the width bound
guarantees space at the opposite end. -/
theorem triple (hab : (a,b) ∈ B) (hbc : (b,c) ∈ B) (hcd : (c,d) ∈ B)
    (ha : b-a < t) (hb : c-b < t) (hc : d-c < t) : False := by
  by_cases hx : x < a
  · obtain ⟨u,hu⟩ := before hB hab hx
    rcases lt_or_ge (a-u) t with hs|hs
    · exact H.four hu hab hbc hcd hs ha hb hc
    exact H.left hu hab hbc hs ha hb
  have hy : d < y := by
    linarith only [hx,hlen,mul_pos hR hh,show b-a < R*h from hw _ hab,
      show c-b < R*h from hw _ hbc,show d-c < R*h from hw _ hcd]
  obtain ⟨u,hu⟩ := after hB hcd hy
  rcases lt_or_ge (u-d) t with hs|hs
  · exact H.four hab hbc hcd hu ha hb hc hs
  exact H.right hbc hcd hu hb hc hs

theorem isolated (hab : (a,b) ∈ B) (hbc : (b,c) ∈ B)
    (ha : b-a < t) (hb : c-b < t) : False := by
  by_cases hx : x < a
  · obtain ⟨u,hu⟩ := before hB hab hx
    rcases lt_or_ge (a-u) t with hs|hs
    · exact triple hB hR hh hlen hw H hu hab hbc hs ha hb
    exact H.left hu hab hbc hs ha hb
  have hy : c < y := by
    linarith only [hx,hlen,mul_pos hR hh,show b-a < R*h from hw _ hab,
      show c-b < R*h from hw _ hbc]
  obtain ⟨u,hu⟩ := after hB hbc hy
  rcases lt_or_ge (u-c) t with hs|hs
  · exact triple hB hR hh hlen hw H hab hbc hu ha hb hs
  exact H.right hab hbc hu ha hb hs

theorem sides (he : (l,r) ∈ B) (hs : r-l < t) :
    (x < l → ∃ a, (a,l) ∈ B ∧ t ≤ l-a) ∧ (r < y → ∃ b, (r,b) ∈ B ∧ t ≤ b-r) := by
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := before hB he hx
    exact ⟨a,ha,le_of_not_gt fun h => isolated hB hR hh hlen hw H ha he h hs⟩
  intro hy
  obtain ⟨b,hb⟩ := after hB he hy
  exact ⟨b,hb,le_of_not_gt (isolated hB hR hh hlen hw H he hb hs)⟩

theorem anchor (he : (l,r) ∈ B) (hs : r-l < t) :
    (∃ a, (a,l) ∈ B ∧ t ≤ l-a) ∨ ∃ b, (r,b) ∈ B ∧ t ≤ b-r := by
  obtain ⟨hl,hr⟩ := sides hB hR hh hlen hw H he hs
  by_cases hx : x < l
  · exact .inl (hl hx)
  exact .inr (hr (by linarith only [hx,hlen,mul_pos hR hh,show r-l < R*h from hw _ he]))

end OracleCount.Penalised.Extreme.Fast.SlopeSumRuns
