module

public import TameBins.GapKnots
public import Rigid.AgreePart

/-!
# Best cores agree between two shared knots

Let `p` and `q` be two knots that two best cores share. If `f` is monotone between them, varies little
in comparison to its size, and there are enough observations, then all bins between `p` and `q` are
high (`highBins`). Cut at the knots with a force. If `Rigidity` applies on each part, the two cores
have the same knots between `p` and `q` (`middle_eq`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Gap
open FreeCuts (Knot below upto loss binLoss height mean)
open Rigid (edge force IsSeg Stationary HighBins allowed mean_mem first_bin count_le)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {A : Set Knot}
  {s s' u v m u' v' m' : List Knot} {p q a b z : Knot}

/-! ## Parts of a list of knots -/

/-- The knots of the middle part lie strictly between `p` and `q`, all others outside. -/
theorem places (h : Steps (u ++ p :: (m ++ q :: v))) :
    p.1 < q.1 ∧ (∀ x ∈ u, x.1 < p.1) ∧ (∀ x ∈ m, p.1 < x.1 ∧ x.1 < q.1) ∧ ∀ x ∈ v, q.1 < x.1 := by
  have h0 := FreeCuts.Notch.chain_iff.1 h
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons] at h0
  obtain ⟨-, ⟨h1, -, ⟨h2, -⟩, h3⟩, h4⟩ := h0
  exact ⟨(h1 q (by simp)).1, fun x hx => (h4 x hx p (by simp)).1,
    fun x hx => ⟨(h1 x (by simp [hx])).1, (h3 x hx q (by simp)).1⟩, fun x hx => (h2 x hx).1⟩

theorem exists_split (h : Steps s) (hp : p ∈ s) (hq : q ∈ s) (hpq : p.1 < q.1) :
    ∃ u m v, s = u ++ p :: (m ++ q :: v) := by
  obtain ⟨u, w, rfl⟩ := List.append_of_mem hp
  have hw := List.pairwise_append.1 (FreeCuts.Notch.chain_iff.1 h)
  simp only [List.mem_append, List.mem_cons] at hq
  rcases hq with hq | rfl | hq
  · exact absurd (hw.2.2 q hq p (by simp)).1 (not_lt.2 hpq.le)
  · exact absurd hpq (lt_irrefl _)
  · obtain ⟨m, v, rfl⟩ := List.append_of_mem hq
    exact ⟨u, m, v, rfl⟩

theorem middle_steps (h : Steps (u ++ p :: (m ++ q :: v))) : Steps (p :: (m ++ [q])) := by
  have h1 := (List.isChain_split.1 h).2
  rw [← List.cons_append] at h1
  exact (List.isChain_split.1 h1).1

theorem inside (h : Steps (p :: (m ++ [q]))) : ∀ x ∈ p :: (m ++ [q]), p.1 ≤ x.1 ∧ x.1 ≤ q.1 := by
  obtain ⟨hpq, -, hm, -⟩ := places (u := []) (v := []) h
  intro x hx
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | hx | rfl
  · exact ⟨le_rfl, hpq.le⟩
  · exact ⟨(hm x hx).1.le, (hm x hx).2.le⟩
  · exact ⟨hpq.le, le_rfl⟩

/-- The knots that the sample allows, with places in `D`. -/
def knots (D : Set ℝ) (X : Fin n → ℝ) : Set Knot := {z | z.1 ∈ D} ∩ allowed X

theorem knots_mono (D : Set ℝ) (X : Fin n → ℝ) :
    ∀ y ∈ knots D X, ∀ z ∈ knots D X, y.1 < z.1 → y.2 ≤ z.2 :=
  fun _ hy _ hz h => hy.2.2.trans ((FreeCuts.upto_le_below X h).trans hz.2.1)

/-- **The part of a best core between two of its knots** is best among all such parts. -/
theorem isBest_part (h : IsBest f D X (u ++ p :: (m ++ q :: v))) :
    Rigid.IsBest f n (knots D X) p q (p :: (m ++ [q])) := by
  have hpq := (places h.1.chain).1
  refine ⟨⟨middle_steps h.1.chain, rfl,
    by rw [← List.cons_append]; exact List.getLast?_concat .., fun z hz => ?_⟩, fun s' hs' => ?_⟩
  · have : z ∈ u ++ p :: (m ++ q :: v) := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢; tauto
    exact ⟨h.1.place z this, h.1.count z this⟩
  · obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hs'.first
    obtain ⟨w, hw⟩ := List.getLast?_eq_some_iff.1 hs'.last
    cases w with
    | nil => simp at hw; rw [hw.1] at hpq; exact (lt_irrefl _ hpq).elim
    | cons c w =>
      rw [List.cons_append, List.cons.injEq] at hw
      obtain ⟨-, rfl⟩ := hw
      have := h.2 _ (h.1.replace hs'.chain (fun x hx => (hs'.mem x (by simp [hx])).1) fun x hx => by
        by_cases hw : x ∈ w
        · exact (hs'.mem x (by simp [hw])).2
        · refine h.1.count x ?_
          simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
      rw [FreeCuts.Notch.loss_middle, FreeCuts.Notch.loss_middle] at this
      linarith

/-! ## All bins are high -/

/-- Two neighbouring heights are ordered as the means, and their distance is at most twice the
distance of the means. -/
theorem neighbours (hf : Integrable f) (hn : 0 < n)
    (h : Rigid.IsBest f n A p q (u ++ a :: z :: b :: v)) :
    0 ≤ (height n z b - height n a z) *
      (2 * (mean f z b - mean f a z) - (height n z b - height n a z)) := by
  have hc := h.1.chain
  rw [List.isChain_append] at hc
  simp only [List.isChain_cons_cons] at hc
  have h1 := hc.2.1.1.1
  have h2 := hc.2.1.2.1.1
  have h3 := h.2 (u ++ a :: b :: v) ⟨?_, ?_, ?_, fun x hx => h.1.mem x ?_⟩
  · rw [FreeCuts.loss_insert] at h3
    have h4 := FreeCuts.split_identity (f := f) hn h1 h2 hf.intervalIntegrable
    have a0 := sub_pos.2 h1
    have b0 := sub_pos.2 h2
    have c0 := sub_pos.2 (h1.trans h2)
    have h5 : 0 < (z.1 - a.1) * (b.1 - z.1) / (b.1 - a.1) := by positivity
    have h6 : 0 ≤ binLoss f n a b - (binLoss f n a z + binLoss f n z b) := by linarith
    rw [h4, mul_nonneg_iff_of_pos_left h5] at h6
    unfold mean
    linarith
  · rw [List.isChain_append]
    simp only [List.isChain_cons_cons]
    exact ⟨hc.1, ⟨⟨h1.trans h2, hc.2.1.1.2.trans hc.2.1.2.1.2⟩, hc.2.1.2.2⟩, by simpa using hc.2.2⟩
  · have := h.1.first; cases u <;> simpa using this
  · have := h.1.last; simpa using this
  · simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto

/-- **All bins are high** between two knots of a best core, if `f` is monotone and nearly constant
there and there are enough observations. -/
theorem highBins (hf : Integrable f) (hn : 0 < n) (h : Rigid.IsBest f n A p q (p :: (m ++ [q])))
    {l : ℝ} (hl : 0 < l) (hm : MonotoneOn f (Icc p.1 q.1) ∨ AntitoneOn f (Icc p.1 q.1))
    (hfl : ∀ x ∈ Icc p.1 q.1, l ≤ f x) (ho : ∀ x ∈ Icc p.1 q.1, |f x - f p.1| ≤ l / 32)
    (hc : 3 / 4 * (n * ∫ x in p.1..q.1, f x) ≤ (q.2 : ℝ) - p.2) :
    HighBins n (l / 2) (p :: (m ++ [q])) := by
  have chain := h.1.chain
  have hpq := (places (u := []) (v := []) chain).1
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have pw := FreeCuts.Notch.chain_iff.1 chain
  have bin : ∀ u' a b v', p :: (m ++ [q]) = u' ++ a :: b :: v' →
      a.1 < b.1 ∧ Icc a.1 b.1 ⊆ Icc p.1 q.1 := by
    intro u' a b v' e
    rw [e] at pw
    have h1 := (List.pairwise_cons.1 (List.pairwise_append.1 pw).2.1).1 b (by simp)
    exact ⟨h1.1, Icc_subset_Icc (inside chain a (by rw [e]; simp)).1
      (inside chain b (by rw [e]; simp)).2⟩
  have bmean : ∀ u' a b v', p :: (m ++ [q]) = u' ++ a :: b :: v' →
      |mean f a b - f p.1| ≤ l / 32 := by
    intro u' a b v' e
    obtain ⟨h1, h2⟩ := bin u' a b v' e
    have := mean_mem (l := f p.1 - l / 32) (r := f p.1 + l / 32) hf h1 fun x hx => by
      have := abs_le.1 (ho x (h2 hx)); constructor <;> linarith
    rw [abs_le]; constructor <;> linarith
  have nb : ∀ u' a z b v', p :: (m ++ [q]) = u' ++ a :: z :: b :: v' →
      0 ≤ (height n z b - height n a z) *
        (2 * (mean f z b - mean f a z) - (height n z b - height n a z)) := by
    intro u' a z b v' e
    rw [e] at h
    exact neighbours hf hn h
  obtain ⟨r, t, hrt⟩ : ∃ r t, m ++ [q] = r :: t := by cases m <;> simp
  -- each height is close to the first one
  have key : ∀ u' a b v', p :: (m ++ [q]) = u' ++ a :: b :: v' →
      |height n a b - height n p r| ≤ l / 8 := by
    intro u' a b v' e
    have b1 := abs_le.1 (bmean [] p r t (by rw [hrt]; rfl))
    have b2 := abs_le.1 (bmean u' a b v' e)
    rcases hm with hm | hm
    · have := first_bin (R := fun x y => height n x.1 x.2 ≤ height n y.1 y.2 ∧
          height n y.1 y.2 - 2 * mean f y.1 y.2 ≤ height n x.1 x.2 - 2 * mean f x.1 x.2)
        (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩) t p r
        (fun u' a z b v' e' => by
          rw [← hrt] at e'
          have k := nb u' a z b v' e'
          obtain ⟨k1, k2⟩ := bin u' a z (b :: v') e'
          obtain ⟨k3, k4⟩ := bin (u' ++ [a]) z b v' (by simpa using e')
          have j1 := (mean_mem hf k1 fun x hx => ⟨hfl x (k2 hx),
            hm (k2 hx) (k2 ⟨k1.le, le_rfl⟩) hx.2⟩).2
          have j2 := (mean_mem hf k3 fun x hx => ⟨hm (k4 ⟨le_rfl, k3.le⟩) (k4 hx) hx.1,
            (sub_le_iff_le_add'.1 (abs_le.1 (ho x (k4 hx))).2)⟩).1
          dsimp only
          constructor <;> nlinarith) u' a b v' (by rw [← hrt]; exact e)
      dsimp only at this
      rw [abs_le]; constructor <;> linarith
    · have := first_bin (R := fun x y => height n y.1 y.2 ≤ height n x.1 x.2 ∧
          height n x.1 x.2 - 2 * mean f x.1 x.2 ≤ height n y.1 y.2 - 2 * mean f y.1 y.2)
        (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ h h' => ⟨h'.1.trans h.1, h.2.trans h'.2⟩) t p r
        (fun u' a z b v' e' => by
          rw [← hrt] at e'
          have k := nb u' a z b v' e'
          obtain ⟨k1, k2⟩ := bin u' a z (b :: v') e'
          obtain ⟨k3, k4⟩ := bin (u' ++ [a]) z b v' (by simpa using e')
          have j1 := (mean_mem hf k1 fun x hx => ⟨hm (k2 hx) (k2 ⟨k1.le, le_rfl⟩) hx.2,
            (sub_le_iff_le_add'.1 (abs_le.1 (ho x (k2 hx))).2)⟩).1
          have j2 := (mean_mem hf k3 fun x hx => ⟨hfl x (k4 hx),
            hm (k4 ⟨le_rfl, k3.le⟩) (k4 hx) hx.1⟩).2
          dsimp only
          constructor <;> nlinarith) u' a b v' (by rw [← hrt]; exact e)
      dsimp only at this
      rw [abs_le]; constructor <;> linarith
  -- the mean height
  have h1 := count_le (C := height n p r + l / 8) hn m p chain fun u' a b v' e => by
    linarith [(abs_le.1 (key u' a b v' e)).2]
  have h2 := (mean_mem hf hpq fun x hx => ⟨hfl x hx,
    (sub_le_iff_le_add'.1 (abs_le.1 (ho x hx)).2)⟩).1
  have h0 := sub_pos.2 hpq
  rw [mean, le_div_iff₀ h0] at h2
  have h3 : (3 / 4 * l) * (n * (q.1 - p.1)) ≤ (height n p r + l / 8) * (n * (q.1 - p.1)) := by
    have : n * (l * (q.1 - p.1)) ≤ n * ∫ x in p.1..q.1, f x := by gcongr
    linarith
  have h4 := le_of_mul_le_mul_right h3 (by positivity)
  intro u' a b v' e
  linarith [(abs_le.1 (key u' a b v' e)).1]

theorem high_left {l : ℝ} {w : List Knot} (h : HighBins n l (p :: ((m ++ z :: w) ++ [q]))) :
    HighBins n l (p :: (m ++ [z])) := fun u a b v e => h u a b (v ++ (w ++ [q])) (by
  have : p :: ((m ++ z :: w) ++ [q]) = (p :: (m ++ [z])) ++ (w ++ [q]) := by simp
  rw [this, e]; simp)

theorem high_right {l : ℝ} {w : List Knot} (h : HighBins n l (p :: ((m ++ z :: w) ++ [q]))) :
    HighBins n l (z :: (w ++ [q])) := fun u a b v e => h (p :: m ++ u) a b v (by
  have : p :: ((m ++ z :: w) ++ [q]) = (p :: m) ++ (z :: (w ++ [q])) := by simp
  rw [this, e]; simp)

/-! ## Agreement -/

/-- If a part is not stationary, it has an inner knot that all best cores share. -/
theorem exists_common (hC : Common f D X) (h : IsBest f D X (u ++ p :: (m ++ q :: v)))
    (h' : IsBest f D X (u' ++ p :: (m' ++ q :: v'))) (hc : ∀ x ∈ Ioo p.1 q.1, ContinuousAt f x)
    (hs : ¬ Stationary f n (p :: (m ++ [q]))) : ∃ z, z ∈ m ∧ z ∈ m' := by
  unfold Stationary at hs
  push Not at hs
  obtain ⟨u₁, a, z, b, v₁, e, hz⟩ := hs
  have e' : u ++ p :: (m ++ q :: v) = (u ++ u₁) ++ a :: z :: b :: (v₁ ++ v) := by
    have : u ++ p :: (m ++ q :: v) = u ++ (p :: (m ++ [q])) ++ v := by simp
    rw [this, e]; simp
  have hst := middle_steps h.1.chain
  have hc' := FreeCuts.Notch.chain_iff.1 hst
  rw [e] at hc'
  have h1 := (List.pairwise_append.1 hc').2.1
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h1
  have ha := (inside hst a (by rw [e]; simp)).1.trans_lt h1.1.1.1
  have hb := h1.2.1.1.1.trans_le (inside hst b (by rw [e]; simp)).2
  have key {m' : List Knot} (hz : z ∈ p :: (m' ++ [q])) : z ∈ m' := by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hz | rfl
    · exact (lt_irrefl _ ha).elim
    · exact hz
    · exact (lt_irrefl _ hb).elim
  refine ⟨z, key (by rw [e]; simp), key ?_⟩
  have h2 := hC _ _ h h' _ a z b _ e' (hc z.1 ⟨ha, hb⟩) hz
  obtain ⟨-, k1, -, k2⟩ := places h'.1.chain
  simp only [List.mem_append, List.mem_cons] at h2
  rcases h2 with h2 | rfl | h2 | rfl | h2
  · exact absurd (k1 z h2) ha.not_gt
  · simp
  · simp [h2]
  · simp
  · exact absurd (k2 z h2) hb.not_gt

/-- **Agreement of two best cores between two of their common knots**, by induction on the number of
knots. `Rig` is `Rigidity` between `P` and `Q`. -/
theorem middle_eq {l P Q : ℝ} (hC : Common f D X) (hc : ∀ x ∈ Ioo P Q, ContinuousAt f x)
    (Rig : ∀ (p q : Knot) (s s' : List Knot), P ≤ p.1 → p.1 < q.1 → q.1 ≤ Q →
      Rigid.IsBest f n (knots D X) p q s → Rigid.IsBest f n (knots D X) p q s' →
      Stationary f n s → Stationary f n s' → HighBins n l s → HighBins n l s' → s = s') :
    ∀ (N : ℕ) (p q : Knot) (u m v u' m' v' : List Knot), m.length + m'.length ≤ N →
      P ≤ p.1 → q.1 ≤ Q → IsBest f D X (u ++ p :: (m ++ q :: v)) →
      IsBest f D X (u' ++ p :: (m' ++ q :: v')) →
      HighBins n l (p :: (m ++ [q])) → HighBins n l (p :: (m' ++ [q])) → m = m' := by
  intro N
  induction N with
  | zero =>
    intro p q u m v u' m' v' hN _ _ _ _ _ _
    rw [List.length_eq_zero_iff.1 (by omega : m.length = 0),
      List.length_eq_zero_iff.1 (by omega : m'.length = 0)]
  | succ N ih =>
    intro p q u m v u' m' v' hN h0 h1 h h' hb hb'
    have hpq := (places h.1.chain).1
    have hc' : ∀ x ∈ Ioo p.1 q.1, ContinuousAt f x := fun x hx =>
      hc x ⟨h0.trans_lt hx.1, hx.2.trans_le h1⟩
    by_cases hs : Stationary f n (p :: (m ++ [q])) ∧ Stationary f n (p :: (m' ++ [q]))
    · have := Rig p q _ _ h0 hpq h1 (isBest_part h) (isBest_part h') hs.1 hs.2 hb hb'
      simpa using this
    · have : ∃ z, z ∈ m ∧ z ∈ m' := by
        rcases not_and_or.1 hs with hs | hs
        · exact exists_common hC h h' hc' hs
        · obtain ⟨z, hz, hz'⟩ := exists_common hC h' h hc' hs
          exact ⟨z, hz', hz⟩
      obtain ⟨z, hz, hz'⟩ := this
      obtain ⟨z1, z2⟩ := (places h.1.chain).2.2.1 z hz
      obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hz
      obtain ⟨m₁', m₂', rfl⟩ := List.append_of_mem hz'
      simp only [List.length_append, List.length_cons] at hN
      have e1 := ih p z u m₁ (m₂ ++ q :: v) u' m₁' (m₂' ++ q :: v') (by omega) h0
        (z2.le.trans h1) (by simpa using h) (by simpa using h') (high_left hb) (high_left hb')
      have e2 := ih z q (u ++ p :: m₁) m₂ v (u' ++ p :: m₁') m₂' v' (by omega) (h0.trans z1.le) h1
        (by simpa using h) (by simpa using h') (high_right hb) (high_right hb')
      rw [e1, e2]

end TameBins.Gap
