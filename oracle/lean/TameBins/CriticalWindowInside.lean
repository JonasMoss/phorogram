module

public import TameBins.CriticalWindowEvents
import Mathlib.Tactic

/-!
# Block D: from the unit scale to the bins inside the window, with a relative error

`unit_to_inside_rel` is `unit_to_inside` with an error relative to the rate integral of the window.
It needs a lower bound `c₀` for the rate integral of the scaled density.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.CritD
open OracleCount OracleCount.LineCount
open SharpCount (countC countC_pos borelMass_le_one)

variable {f : ℝ → ℝ} {u w q : ℝ} {n : ℕ} {X : Fin n → ℝ} {B P : Bins}

/-- The rate integral of the window is `q^(2/3)` times that of the scaled density. -/
theorem win_rate_eq (h : Win f u w q) : (∫ x in u..u+w, TameBins.rate f x) =
    q^(2/3:ℝ) * ∫ x in (0:ℝ)..1, LineCount.rate (unitFun f u w q) x := by
  have hq := h.hq
  rw [h.rate, ← mul_assoc, ← Real.rpow_add hq]
  norm_num
  rfl

/-- **From the unit scale to the window**, with a relative error. -/
theorem unit_to_inside_rel (h : Win f u w q)
    (hS : SubSample X (sub u w (inside X (Ico u (u+w))) X) u w) {ε₁ ε η c₀ : ℝ} {K : ℕ}
    (hn : 0 < n) (hN : 0 < tally X (Ico u (u+w))) (hP : FreePartition P)
    (hN2 : (tally X (Ico u (u+w)) : ℝ) ≤ 2*(n*q))
    (hη : |(tally X (Ico u (u+w)) : ℝ)/(n*q) - 1| ≤ η) (hηε : countC*η ≤ ε/4)
    (hc₀ : 0 < c₀) (hJ : c₀ ≤ ∫ x in (0:ℝ)..1, LineCount.rate (unitFun f u w q) x)
    (hε₁ : 0 ≤ ε₁) (hε₁c : 16*ε₁ ≤ ε*c₀) (hε : 0 ≤ ε)
    (h4 : 4 ≤ ε/4*c₀*((n:ℝ)*q)^(2/3:ℝ))
    (hnum : ∀ p : ℝ × ℝ → Prop, (∀ e, p e → 0 < sampleMass X e.1 e.2) →
        |(number p (insideBins B u (u+w)) : ℝ) - number p (onLine u w P)| ≤ 4)
    (hU : UnitLaw (unitFun f u w q) ε₁ K (sub u w (inside X (Ico u (u+w))) X) P) :
    InsideLaw f u w (ε * ∫ x in u..u+w, TameBins.rate f x) K X B := by
  have hq := h.hq
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set N := tally X (Ico u (u+w)) with hNdef
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨o1, o2⟩ := counts_onLine h.hw hS hn hN hP
  set J := ∫ x in (0:ℝ)..1, LineCount.rate (unitFun f u w q) x
  set I := ∫ x in u..u+w, TameBins.rate f x
  have hIJ : I = q^(2/3:ℝ)*J := win_rate_eq h
  set R := (n:ℝ)^(2/3:ℝ)
  set Q := q^(2/3:ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos hn' _
  have hQ : 0 < Q := Real.rpow_pos_of_pos hq _
  have hnq : ((n:ℝ)*q)^(2/3:ℝ) = R*Q := Real.mul_rpow hn'.le hq.le
  have hJ0 : 0 ≤ J := hc₀.le.trans hJ
  have hI0 : 0 ≤ I := by rw [hIJ]; positivity
  have hcI : c₀*Q*R ≤ I*R := by
    rw [hIJ]; exact mul_le_mul_of_nonneg_right (by nlinarith) hR.le
  -- the three errors
  set x := (N:ℝ)/(n*q)
  have hx : 0 ≤ x := by positivity
  have hNx : (N:ℝ)^(2/3:ℝ) = x^(2/3:ℝ)*(R*Q) := by
    rw [← hnq, ← Real.mul_rpow hx (by positivity)]
    congr 1; simp only [x]; field_simp
  have hN23 : (N:ℝ)^(2/3:ℝ) ≤ 2*(R*Q) := by
    have t1 : x ≤ 2 := by simp only [x]; rw [div_le_iff₀ (by positivity)]; linarith
    have t2 : x^(2/3:ℝ) ≤ 2 := by
      calc x^(2/3:ℝ) ≤ 2^(2/3:ℝ) := Real.rpow_le_rpow hx t1 (by norm_num)
        _ ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [hNx]; exact mul_le_mul_of_nonneg_right t2 (by positivity)
  have eA : ε₁*(N:ℝ)^(2/3:ℝ) ≤ ε/8*(I*R) := by
    have t1 := mul_le_mul_of_nonneg_left hN23 hε₁
    have t2 : 16*ε₁*(Q*R) ≤ ε*c₀*(Q*R) := mul_le_mul_of_nonneg_right hε₁c (by positivity)
    have t3 : ε*(c₀*Q*R) ≤ ε*(I*R) := mul_le_mul_of_nonneg_left hcI hε
    nlinarith
  have eB : |countC*J*(N:ℝ)^(2/3:ℝ) - countC*I*R| ≤ ε/4*(I*R) := by
    rw [hNx, hIJ, show countC*J*(x^(2/3:ℝ)*(R*Q)) - countC*(Q*J)*R =
      countC*(J*Q*R)*(x^(2/3:ℝ) - 1) by ring, abs_mul, abs_of_nonneg (by
        have := countC_pos; positivity)]
    have t1 : |x^(2/3:ℝ) - 1| ≤ η := (rpow_near_one hx).trans hη
    have t2 : countC*(J*Q*R)*|x^(2/3:ℝ) - 1| ≤ countC*(J*Q*R)*η :=
      mul_le_mul_of_nonneg_left t1 (by have := countC_pos; positivity)
    calc _ ≤ countC*(J*Q*R)*η := t2
      _ = (countC*η)*(Q*J*R) := by ring
      _ ≤ ε/4*(Q*J*R) := mul_le_mul_of_nonneg_right hηε (by positivity)
  have eC : 4 ≤ ε/4*(I*R) := by
    rw [hnq] at h4
    have := mul_le_mul_of_nonneg_left hcI (show 0 ≤ ε/4 by positivity)
    nlinarith
  unfold InsideLaw
  obtain ⟨u1, u2⟩ := hU
  have n1 := hnum (fun e => 0 < sampleMass X e.1 e.2) fun _ h => h
  rw [← occupied_number, ← occupied_number, o1] at n1
  change |(occupied (sub u w (inside X (Ico u (u+w))) X) P : ℝ) - countC*J*(N:ℝ)^(2/3:ℝ)| ≤
    ε₁*(N:ℝ)^(2/3:ℝ) at u1
  change ∀ k < K, _ ≤ ε₁*(N:ℝ)^(2/3:ℝ) at u2
  set L := countC*I*R
  have e3 : |(occupied (sub u w (inside X (Ico u (u+w))) X) P : ℝ) - L| ≤ 3*ε/8*(I*R) := by
    rw [abs_le] at *
    constructor <;> linarith [u1.1, u1.2, eB.1, eB.2]
  constructor
  · rw [show ε*I*R = ε*(I*R) by ring]
    rw [abs_le] at *
    constructor <;> linarith [n1.1, n1.2, e3.1, e3.2]
  · intro k hk
    have n2 := hnum (fun e => (n:ℝ)*sampleMass X e.1 e.2 = (k+1:ℕ)) fun e he => by
      have h1 : (0:ℝ) < n*sampleMass X e.1 e.2 := by rw [he]; positivity
      exact pos_of_mul_pos_right h1 hn'.le
    rw [← size_number, ← size_number, o2] at n2
    have n3 := u2 k hk
    have b1 := borelMass_le_one (k := k+1) (by omega)
    have b0 := borelMass_nonneg (k+1)
    have n4 : |borelMass (k+1)*(occupied (sub u w (inside X (Ico u (u+w))) X) P : ℝ) -
        borelMass (k+1)*L| ≤ 3*ε/8*(I*R) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg b0]
      exact (mul_le_of_le_one_left (abs_nonneg _) b1).trans e3
    rw [show ε*I*R = ε*(I*R) by ring]
    rw [abs_le] at *
    constructor <;> linarith [n2.1, n2.2, n3.1, n3.2, n4.1, n4.2]

end TameBins.Profile.Tails.CritD
