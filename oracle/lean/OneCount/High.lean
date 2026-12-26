module

public import OneCount.Pieces
public import OneCount.Bin
public import UniqueKnots.CutSwap

/-!
# High bins

Let `P` and `Q` be two knots of a best core, and let `w` control the variation of `f` between them,
with `w Q - w P ≤ ω`. If there are at least `l n (Q - P)` observations between `P` and `Q`, then
each bin between them has at least the height `l - 4 ω` (`bin_high`). For the heights of two
neighbouring bins differ by at most twice as much as the means of `f`, so by at most twice as much
as the means of `w`. As `w` increases, these differences add up to at most `2 ω`.
-/

open MeasureTheory Set TameBins
noncomputable section
@[expose] public section
namespace OneCount
open FreeCuts (Knot below upto loss binLoss height mean)
open Rigid (edge mean_mem first_bin count_le)
open Gap (IsBest IsCore knots)
open UniqueKnots (High)

variable {n : ℕ} {X : Fin n → ℝ} {f w : ℝ → ℝ} {D : Set ℝ} {p z P Q : Knot} {s u v m : List Knot}
  {l ω A B : ℝ}

/-- The heights between two knots differ by at most `2 ω`. -/
theorem heights_close (hf : Integrable f) (hn : 0 < n) {S : Set Knot}
    (h : Rigid.IsBest f n S P Q (P :: (m ++ [Q]))) (hw : Var f w P.1 Q.1) (hω : w Q.1 - w P.1 ≤ ω)
    (hc : l * (n * (Q.1 - P.1)) ≤ (Q.2 : ℝ) - P.2) :
    ∀ u p z v, P :: (m ++ [Q]) = u ++ p :: z :: v → l - 4 * ω ≤ height n p z := by
  have chain := h.1.chain
  have hPQ := (Gap.places (u := []) (v := []) chain).1
  -- an integrable copy of `w`
  set W : ℝ → ℝ := indicator (Icc P.1 Q.1) w with hW
  have eW {x : ℝ} (hx : x ∈ Icc P.1 Q.1) : W x = w x := indicator_of_mem hx w
  have iW : Integrable W := (integrable_indicator_iff measurableSet_Icc).2
    hw.cont.integrableOn_Icc
  have bin : ∀ u a b v, P :: (m ++ [Q]) = u ++ a :: b :: v →
      a.1 < b.1 ∧ Icc a.1 b.1 ⊆ Icc P.1 Q.1 := by
    intro u a b v e
    have pw := FreeCuts.Notch.chain_iff.1 chain
    rw [e] at pw
    have h1 := (List.pairwise_cons.1 (List.pairwise_append.1 pw).2.1).1 b (by simp)
    exact ⟨h1.1, Icc_subset_Icc (Gap.inside chain a (by rw [e]; simp)).1
      (Gap.inside chain b (by rw [e]; simp)).2⟩
  have add (a b : Knot) (σ : ℝ) :
      mean (fun x => W x + σ * f x) a b = mean W a b + σ * mean f a b := by
    unfold mean
    rw [intervalIntegral.integral_add iW.intervalIntegrable (hf.const_mul σ).intervalIntegrable,
      intervalIntegral.integral_const_mul]
    ring
  -- the means of `w + σ f` increase
  have incr {a b c : Knot} (ha : a.1 < b.1) (hb : b.1 < c.1) (sa : Icc a.1 b.1 ⊆ Icc P.1 Q.1)
      (sb : Icc b.1 c.1 ⊆ Icc P.1 Q.1) {σ : ℝ}
      (hm : MonotoneOn (fun x => W x + σ * f x) (Icc P.1 Q.1)) :
      mean W a b + σ * mean f a b ≤ mean W b c + σ * mean f b c := by
    rw [← add, ← add]
    have hi : Integrable fun x => W x + σ * f x := iW.add (hf.const_mul σ)
    have hbI := sa ⟨ha.le, le_rfl⟩
    have i1 := (mean_mem (a := a) (b := b) (l := W a.1 + σ * f a.1) hi ha fun x hx =>
      ⟨hm (sa ⟨le_rfl, ha.le⟩) (sa hx) hx.1, hm (sa hx) hbI hx.2⟩).2
    have i2 := (mean_mem (a := b) (b := c) (r := W c.1 + σ * f c.1) hi hb fun x hx =>
      ⟨hm hbI (sb hx) hx.1, hm (sb hx) (sb ⟨hb.le, le_rfl⟩) hx.2⟩).1
    exact i1.trans i2
  have m1 : MonotoneOn (fun x => W x + 1 * f x) (Icc P.1 Q.1) :=
    hw.add.congr fun x hx => by simp [eW hx]
  have m2 : MonotoneOn (fun x => W x + -1 * f x) (Icc P.1 Q.1) :=
    hw.sub.congr fun x hx => by simp [eW hx, sub_eq_add_neg]
  obtain ⟨r, t, hrt⟩ : ∃ r t, m ++ [Q] = r :: t := by cases m <;> simp
  have key : ∀ u a b v, P :: (m ++ [Q]) = u ++ a :: b :: v →
      |height n a b - height n P r| ≤ 2 * (mean W a b - mean W P r) := by
    intro u a b v e
    refine first_bin (R := fun x y => |height n y.1 y.2 - height n x.1 x.2| ≤
      2 * (mean W y.1 y.2 - mean W x.1 x.2)) (fun _ => by simp) (fun x y z h h' => ?_) t P r
      (fun u a z b v e => ?_) u a b v (by rw [← hrt]; exact e)
    · have := abs_sub_le (height n z.1 z.2) (height n y.1 y.2) (height n x.1 x.2)
      linarith
    · rw [← hrt] at e
      obtain ⟨k1, k2⟩ := bin u a z (b :: v) e
      obtain ⟨k3, k4⟩ := bin (u ++ [a]) z b v (by simpa using e)
      have nb := Gap.neighbours (u := u) (a := a) (z := z) (b := b) (v := v) hf hn (e ▸ h)
      have j1 := incr k1 k3 k2 k4 m1
      have j2 := incr k1 k3 k2 k4 m2
      dsimp only
      rw [abs_le]
      constructor <;> nlinarith
  have bound {u a b v} (e : P :: (m ++ [Q]) = u ++ a :: b :: v) :
      w P.1 ≤ mean W a b ∧ mean W a b ≤ w Q.1 := by
    obtain ⟨k1, k2⟩ := bin u a b v e
    refine mean_mem iW k1 fun x hx => ?_
    rw [eW (k2 hx)]
    exact ⟨hw.mono ⟨le_rfl, hPQ.le⟩ (k2 hx) (k2 hx).1, hw.mono (k2 hx) ⟨hPQ.le, le_rfl⟩ (k2 hx).2⟩
  have b0 := bound (u := []) (a := P) (b := r) (v := t) (by rw [hrt]; rfl)
  have near {u a b v} (e : P :: (m ++ [Q]) = u ++ a :: b :: v) :
      |height n a b - height n P r| ≤ 2 * ω := by
    have := key u a b v e
    have := bound e
    linarith
  have h1 := count_le (C := height n P r + 2 * ω) hn m P chain fun u a b v e => by
    linarith [(abs_le.1 (near e)).2]
  have n0 : (0 : ℝ) < n * (Q.1 - P.1) := mul_pos (by exact_mod_cast hn) (sub_pos.2 hPQ)
  have h2 := le_of_mul_le_mul_right (hc.trans h1) n0
  intro u p z v e
  linarith [(abs_le.1 (near e)).1]

/-- The part of a list between a knot `P` in front of `p`, and a knot `Q` behind `z`. -/
theorem enclose {r : List Knot} (pw : (u ++ p :: (r ++ z :: v)).Pairwise FreeCuts.Notch.Rel)
    (hP : P ∈ u ++ p :: (r ++ z :: v)) (hQ : Q ∈ u ++ p :: (r ++ z :: v)) (h1 : P.1 ≤ p.1)
    (h2 : z.1 ≤ Q.1) : ∃ u₀ m v₀ u₁ v₁, u ++ p :: (r ++ z :: v) = u₀ ++ P :: (m ++ Q :: v₀) ∧
      P :: (m ++ [Q]) = u₁ ++ p :: (r ++ z :: v₁) := by
  have p1 := List.pairwise_append.1 pw
  have p2 := List.pairwise_cons.1 p1.2.1
  have p3 := List.pairwise_append.1 p2.2
  have hpz : p.1 < z.1 := (p2.1 z (by simp)).1
  -- `P` lies on the left, and `Q` on the right
  have hP' : P ∈ u ++ [p] := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hP ⊢
    rcases hP with hP | hP | hP
    · exact .inl hP
    · exact .inr hP
    · exact absurd h1 (p2.1 P (by simpa using hP)).1.not_ge
  have hQ' : Q ∈ z :: v := by
    simp only [List.mem_append, List.mem_cons] at hQ ⊢
    rcases hQ with hQ | rfl | hQ | hQ
    · exact absurd h2 (p1.2.2 Q hQ z (by simp)).1.not_ge
    · exact absurd h2 hpz.not_ge
    · exact absurd h2 (p3.2.2 Q hQ z (by simp)).1.not_ge
    · exact hQ
  obtain ⟨u₀, m₁, e1⟩ := List.append_of_mem hP'
  obtain ⟨m₂, v₀, e2⟩ := List.append_of_mem hQ'
  obtain ⟨u₁, e3⟩ : ∃ u₁, P :: m₁ = u₁ ++ [p] := by
    rcases List.eq_nil_or_concat (P :: m₁) with h | ⟨u₁, a, h⟩
    · simp at h
    · rw [List.concat_eq_append] at h
      rw [h, ← List.append_assoc] at e1
      have := (List.append_inj_right' e1 rfl)
      simp only [List.cons.injEq, and_true] at this
      exact ⟨u₁, by rw [h, this]⟩
  obtain ⟨v₁, e4⟩ : ∃ v₁, m₂ ++ [Q] = z :: v₁ := by
    cases m₂ with
    | nil => simp only [List.nil_append, List.cons.injEq] at e2; exact ⟨[], by simp [e2.1]⟩
    | cons a m₂ => simp only [List.cons_append, List.cons.injEq] at e2; exact ⟨_, by rw [e2.1]; rfl⟩
  refine ⟨u₀, m₁ ++ (r ++ m₂), v₀, u₁, v₁, ?_, ?_⟩
  · have : u ++ p :: (r ++ z :: v) = (u ++ [p]) ++ (r ++ (z :: v)) := by simp
    rw [this, e1, e2]; simp
  · have : P :: ((m₁ ++ (r ++ m₂)) ++ [Q]) = (P :: m₁) ++ (r ++ (m₂ ++ [Q])) := by simp
    rw [this, e3, e4]; simp

/-- **High bins** between two knots of a best core. -/
theorem bin_high (hf : Integrable f) (hn : 0 < n) (h : IsBest f D X (u ++ p :: z :: v))
    (hP : P ∈ u ++ p :: z :: v) (hQ : Q ∈ u ++ p :: z :: v) (h1 : P.1 ≤ p.1) (h2 : z.1 ≤ Q.1)
    (hw : Var f w A B) (hA : A ≤ P.1) (hB : Q.1 ≤ B) (hω : w Q.1 - w P.1 ≤ ω) (hl : 8 * ω < l)
    (hc : l * (n * (Q.1 - P.1)) ≤ (Q.2 : ℝ) - P.2) : High f n ω p z := by
  have hpz := (step h.1).1
  obtain ⟨u₀, m, v₀, u₁, v₁, e, e5⟩ :=
    enclose (r := []) (FlatPiece.core_iff.1 h.1).2.1 hP hQ h1 h2
  simp only [List.nil_append] at e e5
  have hv : Var f w P.1 Q.1 :=
    ⟨hw.cont.mono (Icc_subset_Icc hA hB), hw.add.mono (Icc_subset_Icc hA hB),
      hw.sub.mono (Icc_subset_Icc hA hB)⟩
  have hH := heights_close hf hn (Gap.isBest_part (e ▸ h)) hv hω hc _ _ _ _ e5
  have osc {x y : ℝ} (hx : p.1 ≤ x) (hxy : x ≤ y) (hy : y ≤ z.1) : |f y - f x| ≤ ω := by
    have i1 := hv.osc (h1.trans hx) hxy (hy.trans h2)
    have i2 := hv.mono ⟨le_rfl, by linarith⟩ ⟨h1.trans hx, by linarith⟩ (h1.trans hx)
    have i3 := hv.mono ⟨by linarith, hy.trans h2⟩ ⟨by linarith, le_rfl⟩ (hy.trans h2)
    linarith
  refine ⟨fun x hx y hy => ?_, by linarith⟩
  rcases le_total x y with hxy | hxy
  · rw [abs_sub_comm]; exact osc hx.1 hxy hy.2
  · exact osc hy.1 hxy hx.2

/-- In a high bin `edge` is positive. -/
theorem high_edge (hf : Integrable f) (h : High f n ω p z) (hpz : p.1 < z.1) {x : ℝ}
    (hx : x ∈ Icc p.1 z.1) : 0 < edge f n p z x := by
  have h0 := h.nonneg hpz
  have h1 := h.high
  have h2 := (mean_mem (a := p) (b := z) (l := f x - ω) (r := f x + ω) hf hpz fun y hy => by
    have := abs_le.1 (h.osc y hy x hx); constructor <;> linarith).2
  have : edge f n p z x = height n p z * (height n p z - 2 * mean f p z + 2 * f x) := by
    rw [edge]; ring
  rw [this]
  exact mul_pos (by linarith) (by linarith)

end OneCount
