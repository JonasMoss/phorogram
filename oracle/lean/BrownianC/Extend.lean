module

public import BrownianC.Defs
import AlmostSure.Shift
import Mathlib.Tactic

/-! # Free ends cost little: the comparison on one path

Take a partition of [0,T) with free ends, for the path t ↦ w(S+t). Move it into [0,T+2S) and let
the first and the last bin grow by S. These two bins now have length at least S, so their noise is
at most (2M)²/S if |w - w(0)| ≤ M. The cube grows by a factor near one, plus a constant. No bound on
the length of the first and the last bin is needed. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.BrownianC
open AlmostSure SharpRisk PseudoRegular

variable {T S M θ : ℝ} {w : ℝ → ℝ}

/-- Either the growth is small compared with a, or a is small compared with the growth. -/
theorem cube_grow {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hθ : 0 < θ) :
    (a + h)^3 ≤ (1+θ)^3 * a^3 + (1+1/θ)^3 * h^3 := by
  rcases le_total h (θ*a) with h1 | h1
  · have h2 : (a+h)^3 ≤ ((1+θ)*a)^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h3 : 0 ≤ (1+1/θ)^3 * h^3 := by positivity
    rw [mul_pow] at h2; linarith
  · have h4 : a ≤ 1/θ*h := by rw [one_div, inv_mul_eq_div, le_div_iff₀ hθ]; linarith
    have h2 : (a+h)^3 ≤ ((1+1/θ)*h)^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h3 : 0 ≤ (1+θ)^3 * a^3 := by positivity
    rw [mul_pow] at h2; linarith

/-- The new place of a knot. -/
def spread (T S x : ℝ) : ℝ := if x = 0 then 0 else if x = T then T + 2*S else x + S

theorem spread_mono (hT : 0 < T) (hS : 0 < S) : StrictMonoOn (spread T S) (Icc 0 T) := by
  intro x hx y hy hxy
  have h1 : y ≠ 0 := (hx.1.trans_lt hxy).ne'
  have h2 : x ≠ T := (hxy.trans_le hy.2).ne
  simp only [spread, h1, h2, ite_false]
  split_ifs <;> linarith [hx.1, hy.2]

/-- What an end may cost in addition. -/
def endCost (S M θ : ℝ) : ℝ := (1+1/θ)^3 * (2*S)^3 / 12 + (2*M)^2 / S

theorem endCost_nonneg (hS : 0 < S) (hθ : 0 < θ) : 0 ≤ endCost S M θ := by
  unfold endCost; positivity

/-- At most one bin has a given left end, and at most one a given right end. -/
theorem sum_end {B : Bins} {a b c : ℝ} (hB : PartOn a b B) (hc : 0 ≤ c) (p : ℝ × ℝ → Prop)
    [DecidablePred p] (hp : ∀ e ∈ B, ∀ d ∈ B, p e → p d → e.1 = d.1 ∨ e.2 = d.2) :
    ∑ e ∈ B, (if p e then c else 0) ≤ c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h2 : ((B.filter p).card : ℝ) ≤ 1 := by
    refine mod_cast Finset.card_le_one.mpr fun e he d hd => ?_
    obtain ⟨he, h3⟩ := Finset.mem_filter.mp he
    obtain ⟨hd, h4⟩ := Finset.mem_filter.mp hd
    have h5 := (hB.proper e he).2.1
    have h6 := (hB.proper d hd).2.1
    rcases hB.sep e he d hd with h | h | h
    · exact h
    · rcases hp e he d hd h3 h4 with h7 | h7 <;> linarith
    · rcases hp e he d hd h3 h4 with h7 | h7 <;> linarith
  exact mul_le_of_le_one_left hc h2

theorem spread_cost (hT : 0 < T) (hS : 0 < S) (hθ : 0 < θ)
    (hM : ∀ t ∈ Icc 0 (T+2*S), |w t - w 0| ≤ M) {e : ℝ × ℝ}
    (h0 : 0 ≤ e.1) (h : e.1 < e.2) (h1 : e.2 ≤ T) :
    pinCost w (spread T S e.1, spread T S e.2) ≤
      (1+θ)^3 * openCost T (fun t => w (S+t)) e + (if e.1 = 0 then endCost S M θ else 0) +
        (if e.2 = T then endCost S M θ else 0) := by
  have hc := endCost_nonneg (M := M) hS hθ
  have hl : 0 < e.2 - e.1 := sub_pos.2 h
  have hk : 1 ≤ (1+θ)^3 := one_le_pow₀ (by linarith)
  have h2 : e.2 ≠ 0 := (h0.trans_lt h).ne'
  have h3 : e.1 ≠ T := (h.trans_le h1).ne
  by_cases hi : e.1 = 0 ∨ e.2 = T
  · have hm := (spread_mono hT hS) ⟨h0, h.le.trans h1⟩ ⟨h0.trans h.le, h1⟩ h
    have hs0 : 0 ≤ spread T S e.1 := by unfold spread; split_ifs <;> linarith
    have hs1 : spread T S e.2 ≤ T + 2*S := by unfold spread; split_ifs <;> linarith
    have hlen : spread T S e.2 - spread T S e.1 ≤ (e.2 - e.1) + 2*S := by
      simp only [spread, h2, h3, ite_false]
      split_ifs <;> linarith
    have hlen' : S ≤ spread T S e.2 - spread T S e.1 := by
      rcases hi with hi | hi
      · simp only [spread, h2, hi, ite_false, ite_true]
        split_ifs <;> linarith [h0.trans_lt h]
      · simp only [spread, h3, hi, hT.ne', ite_false, ite_true]
        split_ifs <;> linarith
    have hw : |w (spread T S e.2) - w (spread T S e.1)| ≤ 2*M := by
      have h4 := hM _ ⟨hs0.trans hm.le, hs1⟩
      have h5 := hM _ ⟨hs0, hm.le.trans hs1⟩
      rw [abs_le] at h4 h5 ⊢
      constructor <;> linarith
    have hw2 : (w (spread T S e.2) - w (spread T S e.1))^2 ≤ (2*M)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
    have hn : (w (spread T S e.2) - w (spread T S e.1))^2 / (spread T S e.2 - spread T S e.1) ≤
        (2*M)^2 / S := by gcongr
    have hb : (spread T S e.2 - spread T S e.1)^3 ≤
        (1+θ)^3 * (e.2 - e.1)^3 + (1+1/θ)^3 * (2*S)^3 :=
      (pow_le_pow_left₀ (hS.le.trans hlen') hlen 3).trans
        (cube_grow hl.le (by positivity) hθ)
    have hends : endCost S M θ ≤ (if e.1 = 0 then endCost S M θ else 0) +
        (if e.2 = T then endCost S M θ else 0) := by
      rcases hi with hi | hi
      · rw [ite_eq_left hi]; split_ifs <;> linarith
      · rw [ite_eq_left hi]; split_ifs <;> linarith
    have ho : openCost T (fun t => w (S+t)) e = (e.2-e.1)^3/12 := by
      simp [openCost, hi]
    rw [ho]
    unfold pinCost
    unfold endCost at hends ⊢
    linarith
  · have hi' := not_or.mp hi
    have hp : pinCost w (spread T S e.1, spread T S e.2) = openCost T (fun t => w (S+t)) e := by
      simp only [pinCost, openCost, spread, h2, h3, hi'.1, hi'.2, ite_false, or_self,
        add_sub_add_right_eq_sub, add_comm S]
    rw [hp, ite_eq_right hi'.1, ite_eq_right hi'.2, add_zero, add_zero]
    exact le_mul_of_one_le_left (openCost_nonneg _ _ hl) hk

/-- **The two optima on one path.** -/
theorem pin_le_open (hT : 0 < T) (hS : 0 < S) (hθ : 0 < θ)
    (hM : ∀ t ∈ Icc 0 (T+2*S), |w t - w 0| ≤ M) :
    pinOpt (T+2*S) w ≤ (1+θ)^3 * openOpt T (fun t => w (S+t)) + 2 * endCost S M θ := by
  have hc := endCost_nonneg (M := M) hS hθ
  have hk : 0 < (1+θ)^3 := by positivity
  have := pathPart_nonempty hT.le
  rw [← sub_le_iff_le_add, ← div_le_iff₀' hk]
  refine le_ciInf fun ⟨B, hB⟩ => ?_
  rw [div_le_iff₀' hk, sub_le_iff_le_add]
  have hmono := spread_mono hT hS
  have hknot : ∀ x ∈ knotSet B, x ∈ Icc 0 T := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h <;>
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h <;> have hp := hB.proper e he
    · exact ⟨hp.1, hp.2.1.le.trans hp.2.2⟩
    · exact ⟨hp.1.trans hp.2.1.le, hp.2.2⟩
  have hB' := hB.move hT.le hmono ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hknot
  have e0 : spread T S 0 = 0 := by simp [spread]
  have e1 : spread T S T = T + 2*S := by simp [spread, hT.ne']
  rw [e0, e1] at hB'
  refine (pinOpt_le w hB').trans ?_
  rw [move, Finset.sum_image (move_inj (hmono.mono hknot))]
  refine (Finset.sum_le_sum fun e he => spread_cost hT hS hθ hM (hB.proper e he).1
    (hB.proper e he).2.1 (hB.proper e he).2.2).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have s1 := sum_end hB hc (fun e => e.1 = 0) fun e _ d _ h h' => Or.inl (h.trans h'.symm)
  have s2 := sum_end hB hc (fun e => e.2 = T) fun e _ d _ h h' => Or.inr (h.trans h'.symm)
  simp only at s1 s2 ⊢
  linarith

end OracleCount.BrownianC
