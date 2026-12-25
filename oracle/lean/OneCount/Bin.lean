module

public import OneCount.Force

/-!
# The two bins next to a shared knot

Let two best cores have the same knot `z` with the same count, and let the values of `edge` on the
left of `z` be the same and positive. Then the bins on the left of `z` have the same height, because
otherwise the start of the shorter bin, added to the other core, would lower the loss. So also the
means of `f` are the same. If the bins are different, the start of the shorter bin cuts the longer
bin free of charge. `NoFree` excludes this, so the two bins are equal (`same_bin`).
-/

open MeasureTheory Set TameBins
noncomputable section
@[expose] public section
namespace OneCount
open FreeCuts (Knot below upto loss binLoss height mean)
open FreeCuts.Notch (Rel)
open Rigid (edge)
open Gap (IsBest IsCore knots)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {p q z : Knot} {s u v u' v' : List Knot}

/-- **No free cuts.** No best core has two neighbouring occupied bins with the same height and the
same mean of `f`. -/
def NoFree (f : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) : Prop := ∀ u p z q v,
  IsBest f D X (u ++ p :: z :: q :: v) → p.2 < z.2 → height n p z = height n z q →
    mean f p z ≠ mean f z q

/-! ## Heights -/

/-- Height times length is the share of the observations. -/
theorem height_mul (hn : 0 < n) (h : p.1 < q.1) :
    height n p q * (q.1 - p.1) = (q.2 : ℝ) / n - (p.2 : ℝ) / n := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have := (sub_pos.2 h).ne'
  unfold height; field_simp

theorem height_pos (hn : 0 < n) (h : p.1 < q.1) (hc : p.2 < q.2) : 0 < height n p q := by
  have := sub_pos.2 h
  have hc : (0 : ℝ) < q.2 - p.2 := sub_pos.2 (by exact_mod_cast hc)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold height; positivity

theorem lt_of_height (hn : 0 < n) (h : p.1 < q.1) (hh : 0 < height n p q) : p.2 < q.2 := by
  by_contra! hc
  have := height_mul hn h
  have h1 := mul_pos hh (sub_pos.2 h)
  have h2 : (q.2 : ℝ) / n ≤ (p.2 : ℝ) / n := by gcongr
  linarith

theorem edge_empty (h : p.2 = q.2) (x : ℝ) : edge f n p q x = 0 := by simp [edge, height, h]

/-! ## Cores -/

theorem step (h : IsCore D X (u ++ p :: q :: v)) : p.1 < q.1 ∧ p.2 ≤ q.2 := by
  have := (List.pairwise_append.1 (FlatPiece.core_iff.1 h).2.1).2.1
  exact (List.pairwise_cons.1 this).1 q (by simp)

/-- A knot can be added between two knots. -/
theorem IsCore.insert (h : IsCore D X (u ++ p :: q :: v)) (hz : z ∈ knots D X) (h1 : p.1 < z.1)
    (h2 : z.1 < q.1) : IsCore D X (u ++ p :: z :: q :: v) := by
  have hp : p ∈ knots D X := (FlatPiece.core_iff.1 h).2.2.1 p (by simp)
  have hq : q ∈ knots D X := (FlatPiece.core_iff.1 h).2.2.1 q (by simp)
  have a := Gap.knots_mono D X p hp z hz h1
  have b := Gap.knots_mono D X z hz q hq h2
  refine Gap.IsCore.replace (m := []) (m' := [z]) h (by simp [h1, h2, a, b])
    (by simpa using hz.1) fun x hx => ?_
  by_cases e : x = z
  · exact e ▸ hz.2
  · refine h.count x ?_
    simp only [List.mem_append, List.mem_cons, List.cons_append, List.nil_append] at hx ⊢
    tauto

/-- **The two bins next to a shared knot are equal.** -/
theorem same_bin (hf : Integrable f) (hn : 0 < n) (hN : NoFree f D X)
    (h : IsBest f D X (u ++ p :: z :: v)) (h' : IsBest f D X (u' ++ q :: z :: v'))
    (e : edge f n p z z.1 = edge f n q z z.1) (h0 : 0 < edge f n p z z.1) : p = q := by
  have key : ∀ {u v u' v' : List Knot} {p q : Knot}, IsBest f D X (u ++ p :: z :: v) →
      IsBest f D X (u' ++ q :: z :: v') → edge f n p z z.1 = edge f n q z z.1 →
      0 < edge f n p z z.1 → ¬ p.1 < q.1 := by
    intro u v u' v' p q h h' e h0 hpq
    obtain ⟨p1, p2⟩ := step h.1
    obtain ⟨q1, q2⟩ := step h'.1
    have pos {a : Knot} (h1 : a.1 < z.1) (h2 : a.2 ≤ z.2) (h : 0 < edge f n a z z.1) :
        0 < height n a z := height_pos hn h1 (lt_of_le_of_ne h2 fun e => by
      rw [edge_empty e] at h; exact lt_irrefl _ h)
    have P0 := pos p1 p2 h0
    have Q0 := pos q1 q2 (e ▸ h0)
    have hq : q ∈ knots D X := (FlatPiece.core_iff.1 h'.1).2.2.1 q (by simp)
    have hi := IsCore.insert h.1 hq hpq q1
    have hl := h.2 _ hi
    rw [FreeCuts.loss_insert] at hl
    have hs := FreeCuts.split_identity (f := f) hn hpq q1 hf.intervalIntegrable
    have a0 := sub_pos.2 hpq
    have b0 := sub_pos.2 q1
    have c0 := sub_pos.2 p1
    -- the bin of `p` is a mean of its two parts
    have m1 : height n p q * (q.1 - p.1) + height n q z * (z.1 - q.1) =
        height n p z * (z.1 - p.1) := by
      rw [height_mul hn hpq, height_mul hn q1, height_mul hn p1]; ring
    have m2 : mean f p q * (q.1 - p.1) + mean f q z * (z.1 - q.1) =
        mean f p z * (z.1 - p.1) := by
      unfold mean
      rw [div_mul_cancel₀ _ a0.ne', div_mul_cancel₀ _ b0.ne', div_mul_cancel₀ _ c0.ne']
      exact intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable
        hf.intervalIntegrable
    rw [show (∫ x in p.1..q.1, f x) / (q.1 - p.1) = mean f p q from rfl,
      show (∫ x in q.1..z.1, f x) / (z.1 - q.1) = mean f q z from rfl] at hs
    have hw : 0 < (q.1 - p.1) * (z.1 - q.1) / (z.1 - p.1) := by positivity
    have h1 : (height n p q - height n q z) * (2 * (mean f p q - mean f q z) -
        (height n p q - height n q z)) ≤ 0 := by
      by_contra! hc
      have := mul_pos hw hc
      linarith
    set H := height n p z with eH
    set K := height n q z with eK
    set d := height n p q - K with ed
    set g := mean f p q - mean f q z with eg
    have j1 : (H - K) * (z.1 - p.1) = d * (q.1 - p.1) := by rw [ed]; linear_combination -m1
    have j2 : (mean f p z - mean f q z) * (z.1 - p.1) = g * (q.1 - p.1) := by
      rw [eg]; linear_combination -m2
    set κ := edge f n p z z.1 with eκ
    have k1 : κ = H * (H - 2 * mean f p z + 2 * f z.1) := by rw [eκ, edge]; ring
    have k2 : κ = K * (K - 2 * mean f q z + 2 * f z.1) := by rw [e, edge]; ring
    -- the heights are equal
    have j3 : H * K * (d - 2 * g) = -(κ * d) := by
      have : (H * K * (d - 2 * g) + κ * d) * (q.1 - p.1) = 0 := by
        linear_combination (-(H * K) - κ) * j1 + 2 * H * K * j2 - (K * (z.1 - p.1)) * k1 +
          (H * (z.1 - p.1)) * k2
      have := (mul_eq_zero.1 this).resolve_right a0.ne'
      linarith
    have hd : d = 0 := by
      by_contra hd
      have d2 : 0 < d ^ 2 := by positivity
      have : 0 < κ * d ^ 2 := mul_pos h0 d2
      have HK := mul_pos P0 Q0
      have : H * K * (d * (2 * g - d)) = κ * d ^ 2 := by linear_combination -d * j3
      have := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 HK.le) h1
      linarith
    have hg : g = 0 := by
      rw [hd] at j3
      have : H * K * g = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (mul_pos P0 Q0).ne'
    rw [hd, zero_mul, mul_zero] at hs
    have hpq' : height n p q = K := by rw [ed] at hd; linarith
    refine hN u p q z v ⟨hi, fun s hc => ?_⟩ (lt_of_height hn hpq (hpq' ▸ Q0)) hpq'
      (by rw [eg] at hg; linarith)
    rw [FreeCuts.loss_insert]
    linarith [h.2 _ hc]
  have e1 : p.1 = q.1 := le_antisymm (not_lt.1 (key h' h e.symm (e ▸ h0)))
    (not_lt.1 (key h h' e h0))
  obtain ⟨p1, p2⟩ := step h.1
  obtain ⟨q1, q2⟩ := step h'.1
  have em : mean f p z = mean f q z := by unfold mean; rw [e1]
  have H0 : 0 ≤ height n p z := by
    rcases p2.eq_or_lt with h | h
    · simp [height, h]
    · exact (height_pos hn p1 h).le
  have K0 : 0 ≤ height n q z := by
    rcases q2.eq_or_lt with h | h
    · simp [height, h]
    · exact (height_pos hn q1 h).le
  have e2 : height n p z = height n q z := by
    set κ := edge f n p z z.1 with eκ
    have k1 : κ = height n p z * (height n p z - 2 * mean f p z + 2 * f z.1) := by
      rw [eκ, edge]; ring
    have k2 : κ = height n q z * (height n q z - 2 * mean f p z + 2 * f z.1) := by
      rw [e, edge, em]; ring
    set c := 2 * f z.1 - 2 * mean f p z with ec
    have k : (height n p z - height n q z) * (height n p z + height n q z + c) = 0 := by
      rw [ec]; linear_combination k2 - k1
    rcases mul_eq_zero.1 k with k | k
    · linarith
    · exfalso
      have : κ = -(height n p z * height n q z) := by
        rw [k1]; linear_combination height n p z * k
      nlinarith [mul_nonneg H0 K0]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e3 := height_mul hn p1
  rw [e2, e1, height_mul hn q1] at e3
  have : (p.2 : ℝ) / n = (q.2 : ℝ) / n := by linarith
  exact Prod.ext e1 (by exact_mod_cast (div_left_inj₀ n0.ne').1 this)

end OneCount
