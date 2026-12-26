module

public import TwoNormal.DecideEnds
public import TameBins.FlatFew
public import TameBins.FlatDev
import Mathlib.Tactic

/-!
# The two knots near the ends of a flat interval

`frame`: a best core with knots near both ends `α`, `β` splits as `u ++ P :: (m ++ Q :: v)`, where
`P` is the last knot before `α + g`, `Q` the first after `β - g`, and all knots of `m` lie in
`[α + g, β - g]`. If `P` lies to the left of `α`, its bin reaches far over `α`, so `end_left` bounds
the change of `flow` from `P` to `α`. The same holds at `β`.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TwoNormal.Decide
open FreeCuts (Knot below upto)
open FreeCuts.Notch (Rel)
open TameBins.Gap (IsCore IsBest knots)
open TameBins.FlatPiece (core_iff dv at' at_mem Err three_parts snoc_cases)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {c α β g δ F₀ Bm S e₀ : ℝ}
  {s : List Knot}

/-- Two bounds that hold each with a small part of the other. -/
theorem pair_alg {x y A r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    (h1 : x ≤ A + r * y) (h2 : y ≤ A + r * x) : x ≤ 2 * A := by
  nlinarith [mul_le_mul_of_nonneg_left h2 hr]

/-- The knots near the ends, and the change of `flow` there. -/
structure Frame (f : ℝ → ℝ) (n : ℕ) (c α β g δ F₀ E : ℝ) (s u : List Knot) (P : Knot)
    (m : List Knot) (Q : Knot) (v : List Knot) : Prop where
  eq : s = u ++ P :: (m ++ Q :: v)
  P_lo : α - δ ≤ P.1
  P_hi : P.1 < α + g
  mid : ∀ z ∈ m, α + g ≤ z.1 ∧ z.1 ≤ β - g
  Q_lo : β - g < Q.1
  Q_hi : Q.1 ≤ β + δ
  P_flow : |flow f n c P.1 - F₀| ≤ E
  P_out : flow f n c P.1 ≠ F₀ → P.1 < α
  Q_flow : |flow f n c Q.1 - F₀| ≤ E
  Q_out : flow f n c Q.1 ≠ F₀ → β < Q.1

theorem frame (hf : Integrable f) (hn : 0 < n) (hs : IsBest f D X s) (hα : α ∈ D) (hβ : β ∈ D)
    (hg : 0 < g) (hδ : 0 < δ) (hδg : δ ≤ g / 2) (hαβ : α + 4 * g ≤ β)
    (hp : ∃ p ∈ s, |p.1 - α| ≤ δ) (hq : ∃ q ∈ s, |q.1 - β| ≤ δ)
    (hc1 : ∀ t ∈ Icc α (α + g), flow f n c t = F₀) (hc2 : ∀ t ∈ Icc (β - g) β, flow f n c t = F₀)
    (hB : ∀ t ∈ Icc α β, |flow f n c t - F₀| ≤ Bm) (hBm : 0 ≤ Bm)
    (hS : ∀ z ∈ knots D X, ∀ z' ∈ knots D X, z.1 < z'.1 → |dv f n z z'| ≤ S)
    (he0 : 0 ≤ e₀) (he1 : Err f n D X (α - δ) (α + δ) e₀) (he2 : Err f n D X (β - δ) (β + δ) e₀) :
    ∃ u P m Q v, Frame f n c α β g δ F₀ (2 * (e₀ + δ / g * (S + Bm))) s u P m Q v := by
  obtain ⟨-, hR, hK, -, -⟩ := core_iff.1 hs.1
  obtain ⟨u₀, m, v₀, e, hu₀, hm, hv₀⟩ := three_parts (α + g) (β - g) hR
  obtain ⟨p, hp, hpα⟩ := hp
  obtain ⟨q, hq, hqβ⟩ := hq
  have hpα' := abs_le.1 hpα
  have hqβ' := abs_le.1 hqβ
  have pu : p ∈ u₀ := by
    rw [e] at hp
    rcases List.mem_append.1 hp with h | h
    · exact h
    rcases List.mem_append.1 h with h | h
    · linarith [(hm p h).1]
    · linarith [hv₀ p h]
  have qv : q ∈ v₀ := by
    rw [e] at hq
    rcases List.mem_append.1 hq with h | h
    · linarith [hu₀ q h]
    rcases List.mem_append.1 h with h | h
    · linarith [(hm q h).2]
    · exact h
  obtain ⟨u, P, rfl⟩ := (snoc_cases u₀).resolve_left (List.ne_nil_of_mem pu)
  obtain ⟨Q, v, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem qv)
  have es : s = u ++ P :: (m ++ Q :: v) := by rw [e]; simp
  rw [es] at hR hK hs
  have hRu := (List.pairwise_append.1 hR).2.2
  have hR' := (List.pairwise_cons.1 (List.pairwise_append.1 hR).2.1)
  have hRm := (List.pairwise_append.1 hR'.2).2.2
  have PQ : Rel P Q := hR'.1 Q (by simp)
  have Pk : P ∈ knots D X := hK P (by simp)
  have Qk : Q ∈ knots D X := hK Q (by simp)
  have P_lo : α - δ ≤ P.1 := by
    rcases List.mem_append.1 pu with h | h
    · linarith [(hRu p h P (by simp)).1]
    · have := List.mem_singleton.1 h; subst this; linarith
  have Q_hi : Q.1 ≤ β + δ := by
    rcases List.mem_cons.1 qv with h | h
    · subst h; linarith
    · have := (List.pairwise_cons.1 (List.pairwise_append.1 hR'.2).2.1).1 q h
      linarith [this.1]
  have P_hi : P.1 < α + g := hu₀ P (by simp)
  have Q_lo : β - g < Q.1 := hv₀ Q (by simp)
  set r := δ / g
  have r0 : 0 ≤ r := by positivity
  have r1 : r ≤ 1 / 2 := by rw [div_le_iff₀ hg]; linarith
  have hBm' : ∀ z ∈ m, |flow f n c z.1 - F₀| ≤ Bm := fun z hz =>
    hB _ ⟨by linarith [(hm z hz).1], by linarith [(hm z hz).2]⟩
  have Aα : at' X α ∈ knots D X := at_mem hα
  have Aβ : at' X β ∈ knots D X := at_mem hβ
  -- the left end
  have L : |flow f n c P.1 - F₀| ≤ e₀ + r * (S + Bm + |flow f n c Q.1 - F₀|) := by
    by_cases hP : α ≤ P.1
    · rw [hc1 _ ⟨hP, P_hi.le⟩, sub_self, abs_zero]
      have := abs_nonneg (flow f n c Q.1 - F₀)
      have : 0 ≤ S := (abs_nonneg _).trans (hS _ Pk _ Qk PQ.1)
      positivity
    push_neg at hP
    obtain ⟨z, w, hz, hzw, hzB⟩ : ∃ z w, m ++ Q :: v = z :: w ∧ α + g ≤ z.1 ∧
        |flow f n c z.1 - F₀| ≤ Bm + |flow f n c Q.1 - F₀| := by
      cases m with
      | nil => exact ⟨Q, v, rfl, by linarith, by linarith⟩
      | cons z m' =>
        exact ⟨z, m' ++ Q :: v, rfl, (hm z (by simp)).1, by
          linarith [hBm' z (by simp), abs_nonneg (flow f n c Q.1 - F₀)]⟩
    rw [hz] at hs hK
    have k := end_left (c := c) hf hn hs hα hP (by linarith)
    rw [hc1 α ⟨le_rfl, by linarith⟩] at k
    rw [abs_sub_comm] at k
    have d1 : |dv f n P (at' X α)| ≤ e₀ := he1 _ Pk _ Aα P_lo hP (by show α ≤ α + δ; linarith)
    have d2 : |dv f n (at' X α) z| ≤ S := hS _ Aα _ (hK z (by simp)) (by show α < z.1; linarith)
    have q1 : (α - P.1) / (z.1 - α) ≤ r := by
      rw [div_le_div_iff₀ (by linarith) hg]
      nlinarith
    have q0 : 0 ≤ (α - P.1) / (z.1 - α) := div_nonneg (by linarith) (by linarith)
    calc |flow f n c P.1 - F₀| ≤ _ := k
      _ ≤ e₀ + (α - P.1) / (z.1 - α) * (S + Bm + |flow f n c Q.1 - F₀|) :=
          add_le_add d1 (mul_le_mul_of_nonneg_left (by linarith) q0)
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right q1 (show 0 ≤ S + Bm + |flow f n c Q.1 - F₀| by
            linarith [abs_nonneg (flow f n c Q.1 - F₀), (abs_nonneg _).trans d2])
          linarith
  -- the right end
  have R : |flow f n c Q.1 - F₀| ≤ e₀ + r * (S + Bm + |flow f n c P.1 - F₀|) := by
    by_cases hQ : Q.1 ≤ β
    · rw [hc2 _ ⟨Q_lo.le, hQ⟩, sub_self, abs_zero]
      have := abs_nonneg (flow f n c P.1 - F₀)
      have : 0 ≤ S := (abs_nonneg _).trans (hS _ Pk _ Qk PQ.1)
      positivity
    push_neg at hQ
    obtain ⟨w, z, hz, hzw, hzB⟩ : ∃ w z, u ++ P :: m = w ++ [z] ∧ z.1 ≤ β - g ∧
        |flow f n c z.1 - F₀| ≤ Bm + |flow f n c P.1 - F₀| := by
      rcases snoc_cases m with rfl | ⟨m', z, rfl⟩
      · exact ⟨u, P, by simp, by linarith, by linarith⟩
      · exact ⟨u ++ P :: m', z, by simp, (hm z (by simp)).2, by
          linarith [hBm' z (by simp), abs_nonneg (flow f n c P.1 - F₀)]⟩
    have es' : u ++ P :: (m ++ Q :: v) = w ++ z :: Q :: v := by
      rw [show u ++ P :: (m ++ Q :: v) = (u ++ P :: m) ++ Q :: v by simp, hz]; simp
    rw [es'] at hs hK
    have k := end_right (c := c) hf hn hs hβ (by linarith) hQ
    rw [hc2 β ⟨by linarith, le_rfl⟩] at k
    have d1 : |dv f n (at' X β) Q| ≤ e₀ := he2 _ Aβ _ Qk (by show β - δ ≤ β; linarith) hQ Q_hi
    have d2 : |dv f n z (at' X β)| ≤ S := hS _ (hK z (by simp)) _ Aβ (by show z.1 < β; linarith)
    have q1 : (Q.1 - β) / (β - z.1) ≤ r := by
      rw [div_le_div_iff₀ (by linarith) hg]
      nlinarith
    have q0 : 0 ≤ (Q.1 - β) / (β - z.1) := div_nonneg (by linarith) (by linarith)
    have : |F₀ - flow f n c z.1| ≤ Bm + |flow f n c P.1 - F₀| := by rwa [abs_sub_comm]
    calc |flow f n c Q.1 - F₀| ≤ _ := k
      _ ≤ e₀ + (Q.1 - β) / (β - z.1) * (S + Bm + |flow f n c P.1 - F₀|) :=
          add_le_add d1 (mul_le_mul_of_nonneg_left (by linarith) q0)
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right q1 (show 0 ≤ S + Bm + |flow f n c P.1 - F₀| by
            linarith [abs_nonneg (flow f n c P.1 - F₀), (abs_nonneg _).trans d2])
          linarith
  have S0 : 0 ≤ S := (abs_nonneg _).trans (hS _ Pk _ Qk PQ.1)
  have A0 : 0 ≤ e₀ + r * (S + Bm) := by positivity
  have x0 := abs_nonneg (flow f n c P.1 - F₀)
  have y0 := abs_nonneg (flow f n c Q.1 - F₀)
  refine ⟨u, P, m, Q, v, es, P_lo, P_hi, hm, Q_lo, Q_hi,
    pair_alg x0 y0 A0 r0 r1 (by linarith) (by linarith), fun h => ?_,
    pair_alg y0 x0 A0 r0 r1 (by linarith) (by linarith), fun h => ?_⟩
  · by_contra h'
    exact h (hc1 _ ⟨not_lt.1 h', P_hi.le⟩)
  · by_contra h'
    exact h (hc2 _ ⟨Q_lo.le, not_lt.1 h'⟩)

end TwoNormal.Decide
