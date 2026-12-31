import OneFraction.CutUp
import Mathlib.Tactic

/-! # One cut pays more than a truncated square of a normal variable

This holds for many observations, even if every large deviation costs a fixed amount L. -/
open MeasureTheory ProbabilityTheory Set Filter Real
noncomputable section
namespace OracleCount.OneFraction
open TwoNormal PricedTree PricedTree.Grid

local notation "γ" => gaussianReal 0 1

theorem cut_low {η δ κ K L : ℝ} (hη : 0 < η) (h0 : 0 < δ) (h1 : δ < 1) (hκ : 0 < κ) (hK : 0 < K) (hL : 0 ≤ L) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ q, η ≤ q → q ≤ 1-η → ∀ ψ, Grid.Convex ψ →
      ∫ z, ψ ((1-δ)*min (z^2) K) ∂γ ≤
        binMean q N fun a => ψ (if |(a:ℝ) - N*q| ≤ κ*N then st q N a^2 else -L) := by
  set A := (1-δ)*K
  have hA : 0 < A := mul_pos (by linarith) hK
  have iC : Integrable (fun z : ℝ => min (max (z^2) A - A) 1) γ :=
    ((sq_int.sup (integrable_const A)).sub (integrable_const A)).inf (integrable_const 1)
  set c := ∫ z : ℝ, min (max (z^2) A - A) 1 ∂γ
  have hc : 0 < c := by
    rw [integral_pos_iff_support_of_nonneg (fun z => le_min (sub_nonneg.2 (le_max_right _ _)) zero_le_one) iC]
    have a := over_pos A hA.le
    rw [integral_pos_iff_support_of_nonneg (fun z => sub_nonneg.2 (le_max_right _ _))
      ((sq_int.sup (integrable_const A)).sub (integrable_const A))] at a
    refine a.trans_le (measure_mono fun z hz => ?_)
    have h2 : 0 < max (z^2) A - A := lt_of_le_of_ne (sub_nonneg.2 (le_max_right _ _)) (Ne.symm hz)
    exact (lt_min h2 zero_lt_one).ne'
  obtain ⟨N₁, hN₁, hcouple⟩ := couple_exists hη (show 0 < c/4 by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (2*(A+L+1)/(κ^2*c))
  refine ⟨max N₁ N₂, hN₁.trans_le (le_max_left _ _), fun N hN q q1 q2 ψ hψ => ?_⟩
  have q0 : 0 ≤ q := by linarith
  have q3 : q ≤ 1 := by linarith
  obtain ⟨Q, hQ, hclose⟩ := hcouple N ((le_max_left _ _).trans hN) q q1 q2
  have vl := var_low hη q1 q2
  have n0 : (0:ℝ) < N := by exact_mod_cast hN₁.trans_le ((le_max_left _ _).trans hN)
  set V := N*(q*(1-q))
  have hV : 0 < V := mul_pos n0 (by nlinarith)
  have hVN : V ≤ N := by
    have : q*(1-q) ≤ 1 := by nlinarith
    exact mul_le_of_le_one_right n0.le this
  have dev (a : ℕ) : |st q N a| * √V = |(a:ℝ) - N*q| := by
    unfold st
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have := (sqrt_pos.2 hV).ne'
    change (√V)⁻¹*_*√V = _
    field_simp
  let u : ℝ → ℝ := fun s => if |s| * √V ≤ κ*N then s^2 else -L
  let bad : ℝ → ℝ := fun s => if |s| * √V ≤ κ*N then 0 else 1
  have hms : MeasurableSet {s : ℝ | |s| * √V ≤ κ*N} := measurableSet_le (by fun_prop) measurable_const
  have hu : Measurable u := Measurable.ite hms (by fun_prop) measurable_const
  have hb : Measurable bad := Measurable.ite hms measurable_const measurable_const
  obtain ⟨m, m0, m1, m2, -⟩ := support hψ A
  have iY : Integrable (fun z : ℝ => ψ ((1-δ)*min (z^2) K)) γ :=
    lip_int hψ.2.1 ((sq_int.inf (integrable_const K)).const_mul (1-δ))
  have iX : Integrable (fun z => ψ (u (Q z))) γ := hQ.int (fun s => ψ (u s)) (hψ.1.measurable.comp hu)
  have iB : Integrable (fun z => bad (Q z)) γ := hQ.int bad hb
  have iQ2 : Integrable (fun z => Q z^2) γ := hQ.int (fun x => x^2) (by fun_prop)
  have iQ : Integrable (fun z => |Q z^2 - z^2|) γ := (iQ2.sub sq_int).abs
  have mB : ∫ z, bad (Q z) ∂γ ≤ 1/(κ^2*N) := by
    have h := integral_mono iB (iQ2.const_mul (1/(κ^2*N))) fun z => by
      simp only [bad]
      split_ifs with h
      · positivity
      · have h2 := not_le.1 h
        have h3 : (κ*N)^2 ≤ (|Q z| * √V)^2 := pow_le_pow_left₀ (by positivity) h2.le 2
        rw [mul_pow, mul_pow, sq_abs, sq_sqrt hV.le] at h3
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        have h4 := h3.trans (mul_le_mul_of_nonneg_left hVN (sq_nonneg (Q z)))
        have : κ^2*N*N ≤ Q z^2*N := by nlinarith
        simpa using le_of_mul_le_mul_right this n0
    refine h.trans (le_of_eq ?_)
    rw [integral_const_mul, hQ.mean (fun x => x^2) (by fun_prop)]
    simp only [st_sq hV, div_eq_inv_mul]
    have := binMean_smul q N (N*(q*(1-q)))⁻¹ fun a => ((a:ℝ)-N*q)^2
    simp only [smul_eq_mul] at this
    rw [this, bin_var, mul_assoc (N:ℝ), inv_mul_cancel₀ hV.ne', mul_one]
  have small : (A+L+1)*(1/(κ^2*N)) ≤ c/2 := by
    have h2 : (N₂:ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
    have h3 := hN₂.trans h2
    rw [div_le_iff₀ (by positivity)] at h3
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have pt (z : ℝ) : ψ ((1-δ)*min (z^2) K) + m*min (max (z^2) A - A) 1 ≤
      ψ (u (Q z)) + (2*m*|Q z^2 - z^2| + m*(A+L+1)*bad (Q z)) := by
    set D := |Q z^2 - z^2|
    have D0 : 0 ≤ D := abs_nonneg _
    have hD : z^2 ≤ Q z^2 + D := by linarith [neg_abs_le (Q z^2 - z^2)]
    set Y := (1-δ)*min (z^2) K
    have Y1 : Y ≤ A := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    have Y2 : Y ≤ z^2 := by
      have : 0 ≤ min (z^2) K := le_min (sq_nonneg z) hK.le
      calc Y ≤ min (z^2) K := by simp only [Y]; nlinarith
        _ ≤ _ := min_le_left _ _
    have c1 := min_le_right (max (z^2) A - A) 1
    have c2 := min_le_left (max (z^2) A - A) 1
    by_cases hg : |Q z| * √V ≤ κ*N
    · have e1 : u (Q z) = Q z^2 := by simp only [u, hg, ite_true]
      have e2 : bad (Q z) = 0 := by simp only [bad, hg, ite_true]
      rw [e1, e2, mul_zero, add_zero]
      have b3 : max (z^2) A - A ≤ (max (Q z^2) A - A) + D := by
        have k := le_max_left (Q z^2) A
        have k' := le_max_right (Q z^2) A
        rw [sub_le_iff_le_add, max_le_iff]; constructor <;> linarith
      have b4 : ψ Y + m*(max (Q z^2) A - A) ≤ ψ (Q z^2) + m*D := by
        rcases le_total (Q z^2) A with h | h
        · rw [max_eq_right h, sub_self, mul_zero, add_zero]
          rcases le_total Y (Q z^2) with h' | h'
          · linarith [hψ.1 h', mul_nonneg m0 D0]
          · have := m2 _ _ h' Y1
            nlinarith [mul_le_mul_of_nonneg_left (show Y - Q z^2 ≤ D by linarith) m0]
        · rw [max_eq_left h]
          linarith [hψ.1 Y1, m1 (Q z^2), mul_nonneg m0 D0]
      nlinarith [mul_le_mul_of_nonneg_left (c2.trans b3) m0]
    · have e1 : u (Q z) = -L := by simp only [u, hg, ite_false]
      have e2 : bad (Q z) = 1 := by simp only [bad, hg, ite_false]
      rw [e1, e2, mul_one]
      have b := m2 (-L) A (by linarith) le_rfl
      nlinarith [hψ.1 Y1, mul_le_mul_of_nonneg_left c1 m0, mul_nonneg m0 D0]
  have e : (fun a : ℕ => ψ (if |(a:ℝ) - N*q| ≤ κ*N then st q N a^2 else -L)) = fun a => ψ (u (st q N a)) := by
    funext a; simp only [u, dev]
  rw [e, ← hQ.mean (fun s => ψ (u s)) (hψ.1.measurable.comp hu)]
  have i1 := (iQ.const_mul (2*m)).add (iB.const_mul (m*(A+L+1)))
  have h := integral_mono (iY.add (iC.const_mul m)) (iX.add i1) pt
  rw [integral_add' iY (iC.const_mul m), integral_add' iX i1, integral_add' (iQ.const_mul (2*m)) (iB.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at h
  change _ + m*c ≤ _ at h
  have k1 := mul_le_mul_of_nonneg_left hclose m0
  have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mB (show 0 ≤ A+L+1 by positivity)) m0
  have k3 := mul_le_mul_of_nonneg_left small m0
  nlinarith
end OracleCount.OneFraction
