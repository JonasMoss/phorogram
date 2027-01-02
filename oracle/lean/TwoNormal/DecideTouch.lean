module

public import TwoNormal.DecideFrame
public import TwoNormal.DecideFlow
import Mathlib.Tactic

/-!
# A best core with a knot in the zone

The knots of a best core between `P` and `Q` split into those left of the zone, those in the zone
and those right of it. With `z₀`, `z₁` the first and last knot in the zone, Cauchy-Schwarz bounds
the two outer parts from below, the zone part is at least `-Rl`, and the single bin from `P` to `Q`
costs no less than the chain (`touch_chain`).
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TwoNormal.Decide
open FreeCuts (Knot below upto)
open FreeCuts.Notch (Rel)
open TameBins.Gap (IsCore IsBest knots)
open TameBins.FlatPiece (core_iff dv three_parts snoc_cases)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {c α β g δ F₀ E Bm S w zL zR Rl : ℝ}
  {s u m v : List Knot} {P Q : Knot}

theorem lev_sub (hf : Integrable f) (z z' : Knot) :
    lev n c z' - lev n c z = dv f n z z' + (flow f n c z'.1 - flow f n c z.1) := by
  rw [flow_sub hf]; unfold lev dv; ring

/-- The rise between two knots with `flow` close to `F₀`. -/
theorem lev_le (hf : Integrable f)
    (hS : ∀ z ∈ knots D X, ∀ z' ∈ knots D X, z.1 < z'.1 → |dv f n z z'| ≤ S) {z z' : Knot}
    (hz : z ∈ knots D X) (hz' : z' ∈ knots D X) (h : z.1 < z'.1) {A : ℝ}
    (h1 : |flow f n c z.1 - F₀| ≤ A) (h2 : |flow f n c z'.1 - F₀| ≤ A) :
    |lev n c z' - lev n c z| ≤ S + 2 * A := by
  rw [lev_sub hf]
  have := hS z hz z' hz' h
  have := abs_add_le (dv f n z z') (flow f n c z'.1 - flow f n c z.1)
  have := abs_sub_le (flow f n c z'.1) F₀ (flow f n c z.1)
  rw [abs_sub_comm F₀] at this
  linarith

/-- One bin, from above. -/
theorem tau_le {p q : Knot} (h : p.1 < q.1) {W G d : ℝ} (hd : 0 < d) (hpq : d ≤ q.1 - p.1)
    (h1 : |lev n c q - lev n c p| ≤ W) (h2 : |flow f n c q.1 - flow f n c p.1| ≤ G) :
    tau f n c p q ≤ (lev n c q - lev n c p) ^ 2 / (q.1 - p.1) + 2 * W * (G / d) := by
  have d0 := sub_pos.2 h
  have W0 : 0 ≤ W := (abs_nonneg _).trans h1
  have G0 : 0 ≤ G := (abs_nonneg _).trans h2
  unfold tau
  rw [sub_div]
  have k : -(2 * W * (G / d)) ≤
      2 * (lev n c q - lev n c p) * (flow f n c q.1 - flow f n c p.1) / (q.1 - p.1) := by
    rw [le_div_iff₀ d0]
    have a1 := neg_abs_le (2 * (lev n c q - lev n c p) * (flow f n c q.1 - flow f n c p.1))
    rw [abs_mul, abs_mul, abs_two] at a1
    have a2 := mul_le_mul h1 h2 (abs_nonneg _) W0
    have a3 : 2 * W * (G / d) * (q.1 - p.1) ≥ 2 * W * G := by
      rw [mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
      have : 1 ≤ (q.1 - p.1) / d := (one_le_div hd).2 hpq
      nlinarith [mul_nonneg W0 G0]
    nlinarith
  linarith

/-- The sum of `φ / d` over a list where only the two ends count. -/
theorem sum_ends {g' : Knot → ℝ} {a b : Knot} {l : List Knot} (h : ∀ z ∈ l, g' z = 0) :
    ((a :: (l ++ [b])).map g').sum = g' a + g' b := by
  simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_nil,
    List.sum_singleton]
  rw [List.sum_eq_zero fun x hx => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact h z hz]
  simp

/-- **A best core with a knot in the zone.** -/
theorem touch_chain (hf : Integrable f) (hn : 0 < n) (hs : IsBest f D X s)
    (hF : Frame f n c α β g δ F₀ E s u P m Q v) (hg : 0 < g) (hE : 0 ≤ E) (hBm : 0 ≤ Bm)
    (hw : 0 < w) (hzL : α + 2 * g ≤ zL) (hzR : zR + 2 * g ≤ β) (hLR : zL ≤ zR)
    (hconst : ∀ t ∈ Icc α β, t ≤ zL + w ∨ zR - w ≤ t → flow f n c t = F₀)
    (hB : ∀ t ∈ Icc α β, |flow f n c t - F₀| ≤ Bm)
    (hS : ∀ z ∈ knots D X, ∀ z' ∈ knots D X, z.1 < z'.1 → |dv f n z z'| ≤ S)
    (hZ : ∀ l : List Knot, l.Pairwise Rel → (∀ z ∈ l, z ∈ knots D X ∧ z.1 ∈ Icc zL zR) →
      -Rl ≤ bins (tau f n c) l)
    (hT : ∃ z ∈ s, z.1 ∈ Icc zL zR) :
    ∃ z₀ z₁ : Knot, z₀ ∈ knots D X ∧ z₁ ∈ knots D X ∧ z₀.1 ∈ Icc zL zR ∧ z₁.1 ∈ Icc zL zR ∧
      z₀.1 ≤ z₁.1 ∧
      (lev n c z₀ - lev n c P) ^ 2 / (z₀.1 - P.1) + (lev n c Q - lev n c z₁) ^ 2 / (Q.1 - z₁.1) -
        Rl - 8 * (S + 2 * (E + Bm)) * (E / g + Bm / w) ≤
      (lev n c Q - lev n c P) ^ 2 / (Q.1 - P.1) + 4 * (S + 2 * (E + Bm)) * (E / g) := by
  set W := S + 2 * (E + Bm)
  have es := hF.eq
  obtain ⟨-, hR, hK, -, -⟩ := core_iff.1 hs.1
  rw [es] at hR hK
  have hR1 := (List.pairwise_append.1 hR).2.1
  have hR2 := List.pairwise_cons.1 hR1
  have hRm := (List.pairwise_append.1 hR2.2).1
  have hPQl : (P :: (m ++ [Q])).Pairwise Rel := by
    have : P :: (m ++ Q :: v) = (P :: (m ++ [Q])) ++ v := by simp
    rw [this] at hR1
    exact (List.pairwise_append.1 hR1).1
  have Pk : P ∈ knots D X := hK P (by simp)
  have Qk : Q ∈ knots D X := hK Q (by simp)
  have mk : ∀ z ∈ m, z ∈ knots D X := fun z hz => hK z (by simp [hz])
  have Pf := hF.P_flow
  have Qf := hF.Q_flow
  have hm := hF.mid
  have flow_m : ∀ z ∈ m, |flow f n c z.1 - F₀| ≤ Bm := fun z hz =>
    hB _ ⟨by linarith [(hm z hz).1], by linarith [(hm z hz).2]⟩
  -- split `m` at the zone
  obtain ⟨mL, mZ, mR, em, hL, hZm, hRr⟩ := three_parts zL zR hRm
  obtain ⟨z, hz, hzZ⟩ := hT
  have zm : z ∈ mZ := by
    rw [es] at hz
    simp only [List.mem_append, List.mem_cons] at hz
    have hPz : ∀ a ∈ u, a.1 < P.1 := fun a ha =>
      ((List.pairwise_append.1 hR).2.2 a ha P (by simp)).1
    have hQz : ∀ b ∈ v, Q.1 < b.1 := fun b hb =>
      ((List.pairwise_cons.1 (List.pairwise_append.1 hR2.2).2.1).1 b hb).1
    have := hF.P_hi; have := hF.Q_lo
    rcases hz with hz | rfl | hz | rfl | hz
    · linarith [hPz z hz, hzZ.1]
    · linarith [hzZ.1]
    · rw [em] at hz
      simp only [List.mem_append] at hz
      rcases hz with hz | hz | hz
      · linarith [hL z hz, hzZ.1]
      · exact hz
      · linarith [hRr z hz, hzZ.2]
    · linarith [hzZ.2]
    · linarith [hQz z hz, hzZ.2]
  obtain ⟨z₀, t, ht⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem zm)
  obtain ⟨t', z₁, ht'⟩ := (snoc_cases mZ).resolve_left (List.ne_nil_of_mem zm)
  have z0Z := hZm z₀ (by simp [ht])
  have z1Z := hZm z₁ (by simp [ht'])
  have z0k := mk z₀ (by simp [em, ht])
  have z1k := mk z₁ (by simp [em, ht'])
  have mZm : ∀ a ∈ mZ, a ∈ m := fun a ha => by simp [em, ha]
  have mLm : ∀ a ∈ mL, a ∈ m := fun a ha => by simp [em, ha]
  have mRm : ∀ a ∈ mR, a ∈ m := fun a ha => by simp [em, ha]
  -- the decomposition of the chain
  have e1 : P :: (m ++ [Q]) = (P :: mL) ++ z₀ :: (t ++ mR ++ [Q]) := by
    rw [em, ht]; simp
  have e2 : z₀ :: (t ++ mR ++ [Q]) = t' ++ z₁ :: (mR ++ [Q]) := by
    rw [← List.cons_append, ← List.cons_append, ← ht, ht']; simp
  have hsplit : bins (tau f n c) (P :: (m ++ [Q])) = bins (tau f n c) (P :: (mL ++ [z₀])) +
      bins (tau f n c) mZ + bins (tau f n c) (z₁ :: (mR ++ [Q])) := by
    have b1 := bins_append (tau f n c) (P :: mL) z₀ (t ++ mR ++ [Q])
    have b2 := bins_append (tau f n c) t' z₁ (mR ++ [Q])
    rw [e1, b1, e2, b2, ← ht']
    simp only [List.cons_append]
    ring
  have sub_l' : List.Sublist (P :: (mL ++ [z₀])) (P :: (m ++ [Q])) := by
    rw [e1]
    exact ((List.singleton_sublist.2 (List.mem_cons_self ..)).append_left mL).cons_cons P
  have sub_l : (P :: (mL ++ [z₀])).Pairwise Rel := hPQl.sublist sub_l'
  have sub_r' : List.Sublist (z₁ :: (mR ++ [Q])) (P :: (m ++ [Q])) := by
    rw [show P :: (m ++ [Q]) = (P :: mL ++ t') ++ z₁ :: (mR ++ [Q]) by
      rw [em, ht']; simp]
    exact List.sublist_append_right _ _
  have sub_r : (z₁ :: (mR ++ [Q])).Pairwise Rel := hPQl.sublist sub_r'
  have sub_z' : List.Sublist mZ (P :: (m ++ [Q])) := by
    rw [em, List.append_assoc, List.append_assoc]
    exact ((List.sublist_append_left mZ _).trans (List.sublist_append_right mL _)).trans
      (List.sublist_cons_self P _)
  have sub_z : mZ.Pairwise Rel := hPQl.sublist sub_z'
  have z0I : z₀.1 ∈ Icc α β := ⟨by linarith [z0Z.1], by linarith [z0Z.2]⟩
  have z1I : z₁.1 ∈ Icc α β := ⟨by linarith [z1Z.1], by linarith [z1Z.2]⟩
  -- flow bounds for all knots
  have fP : |flow f n c P.1 - F₀| ≤ E + Bm := by linarith
  have fQ : |flow f n c Q.1 - F₀| ≤ E + Bm := by linarith
  have fm : ∀ a ∈ m, |flow f n c a.1 - F₀| ≤ E + Bm := fun a ha => by linarith [flow_m a ha]
  have Wl : ∀ a ∈ P :: (m ++ [Q]), ∀ b ∈ P :: (m ++ [Q]), a.1 < b.1 →
      |lev n c b - lev n c a| ≤ W := by
    have key : ∀ a ∈ P :: (m ++ [Q]), a ∈ knots D X ∧ |flow f n c a.1 - F₀| ≤ E + Bm := by
      intro a ha
      simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
        or_false] at ha
      rcases ha with rfl | ha | rfl
      · exact ⟨Pk, fP⟩
      · exact ⟨mk a ha, fm a ha⟩
      · exact ⟨Qk, fQ⟩
    intro a ha b hb hab
    exact lev_le hf hS (key a ha).1 (key b hb).1 hab (key a ha).2 (key b hb).2
  have fconst : ∀ a ∈ m, a.1 ∉ Icc (zL + w) (zR - w) → flow f n c a.1 = F₀ := by
    intro a ha h'
    refine hconst _ ⟨by linarith [(hm a ha).1], by linarith [(hm a ha).2]⟩ ?_
    by_contra h''
    push_neg at h''
    exact h' ⟨h''.1.le, h''.2.le⟩
  -- the left part
  have Lb := tau_chain (f := f) (F₀ := F₀) (W := W) (φ := fun z => |flow f n c z.1 - F₀|)
    (d := fun z => if z.1 < α then g else w) sub_l (fun z => abs_nonneg _)
    (fun z => by by_cases h : z.1 < α <;> simp [h, hg, hw])
    (fun a ha => ⟨le_rfl, fun hne b hb hab => by
      simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
        or_false] at ha hb
      rcases ha with rfl | ha | rfl
      · have hP := hF.P_out hne
        simp only [hP, if_true]
        rcases hb with rfl | hb | rfl
        · exact absurd rfl hab
        · rw [abs_of_pos (by linarith [(hm b (mLm b hb)).1])]; linarith [(hm b (mLm b hb)).1]
        · rw [abs_of_pos (by linarith [z0Z.1])]; linarith [z0Z.1]
      · exact absurd (fconst a (mLm a ha) fun h' => by linarith [hL a ha, h'.1]) hne
      · have h1 : zL + w < a.1 := by
          by_contra h'
          exact hne (hconst _ z0I (.inl (not_lt.1 h')))
        simp only [show ¬ a.1 < α by linarith [z0Z.1], if_false]
        rcases hb with rfl | hb | rfl
        · rw [abs_of_neg (by linarith [hF.P_hi])]; linarith [hF.P_hi]
        · rw [abs_of_neg (by linarith [hL b hb])]; linarith [hL b hb]
        · exact absurd rfl hab⟩)
    (fun a ha b hb hab => Wl a (sub_l'.subset ha) b (sub_l'.subset hb) hab)
  have PQ : P.1 < Q.1 := ((List.pairwise_cons.1 hPQl).1 Q (by simp)).1
  have W0 : 0 ≤ W := by
    have := hS P Pk Q Qk PQ
    have := abs_nonneg (dv f n P Q)
    simp only [W]; linarith
  have sumL : ((P :: (mL ++ [z₀])).map fun z => |flow f n c z.1 - F₀| /
      (if z.1 < α then g else w)).sum ≤ E / g + Bm / w := by
    rw [sum_ends fun z hz => by
      rw [fconst z (mLm z hz) fun h' => by linarith [hL z hz, h'.1], sub_self, abs_zero,
        zero_div]]
    have k1 : |flow f n c P.1 - F₀| / (if P.1 < α then g else w) ≤ E / g := by
      by_cases hP : P.1 < α
      · simp only [hP, if_true]; gcongr
      · rw [show flow f n c P.1 = F₀ by by_contra h'; exact hP (hF.P_out h'), sub_self,
          abs_zero, zero_div]; positivity
    have k2 : |flow f n c z₀.1 - F₀| / (if z₀.1 < α then g else w) ≤ Bm / w := by
      simp only [show ¬ z₀.1 < α by linarith [z0Z.1], if_false]; gcongr; exact hB _ z0I
    linarith
  -- the right part
  have Rb := tau_chain (f := f) (F₀ := F₀) (W := W) (φ := fun z => |flow f n c z.1 - F₀|)
    (d := fun z => if β < z.1 then g else w) sub_r (fun z => abs_nonneg _)
    (fun z => by by_cases h : β < z.1 <;> simp [h, hg, hw])
    (fun a ha => ⟨le_rfl, fun hne b hb hab => by
      simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
        or_false] at ha hb
      rcases ha with rfl | ha | rfl
      · have h1 : a.1 < zR - w := by
          by_contra h'
          exact hne (hconst _ z1I (.inr (not_lt.1 h')))
        simp only [show ¬ β < a.1 by linarith [z1Z.2], if_false]
        rcases hb with rfl | hb | rfl
        · exact absurd rfl hab
        · rw [abs_of_pos (by linarith [hRr b hb])]; linarith [hRr b hb]
        · rw [abs_of_pos (by linarith [hF.Q_lo])]; linarith [hF.Q_lo]
      · exact absurd (fconst a (mRm a ha) fun h' => by linarith [hRr a ha, h'.2]) hne
      · have hQ := hF.Q_out hne
        simp only [hQ, if_true]
        rcases hb with rfl | hb | rfl
        · rw [abs_of_neg (by linarith [z1Z.2])]; linarith [z1Z.2]
        · rw [abs_of_neg (by linarith [(hm b (mRm b hb)).2])]; linarith [(hm b (mRm b hb)).2]
        · exact absurd rfl hab⟩)
    (fun a ha b hb hab => Wl a (sub_r'.subset ha) b (sub_r'.subset hb) hab)
  have sumR : ((z₁ :: (mR ++ [Q])).map fun z => |flow f n c z.1 - F₀| /
      (if β < z.1 then g else w)).sum ≤ E / g + Bm / w := by
    rw [sum_ends fun z hz => by
      rw [fconst z (mRm z hz) fun h' => by linarith [hRr z hz, h'.2], sub_self, abs_zero,
        zero_div]]
    have k1 : |flow f n c Q.1 - F₀| / (if β < Q.1 then g else w) ≤ E / g := by
      by_cases hQ : β < Q.1
      · simp only [hQ, if_true]; gcongr
      · rw [show flow f n c Q.1 = F₀ by by_contra h'; exact hQ (hF.Q_out h'), sub_self,
          abs_zero, zero_div]; positivity
    have k2 : |flow f n c z₁.1 - F₀| / (if β < z₁.1 then g else w) ≤ Bm / w := by
      simp only [show ¬ β < z₁.1 by linarith [z1Z.2], if_false]; gcongr; exact hB _ z1I
    linarith
  -- the zone and the single bin
  have Zb := hZ mZ sub_z fun a ha => ⟨mk a (mZm a ha), hZm a ha⟩
  have hb := best_tau (c := c) (m' := []) hf hn (es ▸ hs)
    (by simpa using (List.pairwise_cons.1 hPQl).1 Q (by simp)) (by simp)
  simp only [List.nil_append, bins_cons₂, bins_one, add_zero] at hb
  have hPQt := tau_le (f := f) (c := c) PQ hg (by linarith [hF.P_hi, hF.Q_lo])
    (Wl P (by simp) Q (by simp) PQ) (G := 2 * E) (by
      have := abs_sub_le (flow f n c Q.1) F₀ (flow f n c P.1)
      rw [abs_sub_comm F₀] at this; linarith)
  refine ⟨z₀, z₁, mk z₀ (mZm z₀ (by simp [ht])), mk z₁ (mZm z₁ (by simp [ht'])), z0Z, z1Z,
    ?_, ?_⟩
  · rcases eq_or_ne z₁ z₀ with e | e
    · rw [e]
    · have h1 : z₁ ∈ z₀ :: t := by rw [← ht, ht']; simp
      have h2 : z₁ ∈ t := (List.mem_cons.1 h1).resolve_left e
      have h3 := sub_z
      rw [ht] at h3
      exact ((List.pairwise_cons.1 h3).1 z₁ h2).1.le
  · have k1 : 4 * W * (E / g + Bm / w) ≥ 4 * W * ((P :: (mL ++ [z₀])).map fun z =>
        |flow f n c z.1 - F₀| / (if z.1 < α then g else w)).sum := by gcongr
    have k2 : 4 * W * (E / g + Bm / w) ≥ 4 * W * ((z₁ :: (mR ++ [Q])).map fun z =>
        |flow f n c z.1 - F₀| / (if β < z.1 then g else w)).sum := by gcongr
    have e3 : 2 * W * (2 * E / g) = 4 * W * (E / g) := by ring
    rw [hsplit] at hb
    linarith

end TwoNormal.Decide
