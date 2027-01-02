module
public import GridCounts.StableBlockSum
public import GridCounts.StableBlockMass
import Mathlib.Tactic

/-! # Eliminating the wide strip

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The number of admissible reverse moves grows linearly in the number
of shifts. Its prefactor in the recurrence stays bounded independently
of both the shift count and the look-ahead.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


namespace BlockSpec

variable {P : BlockSpec} {k i j r : ℕ} {z h d : ℝ} {W V : ℝ → ℝ} {x : ℕ → ℝ}

def factor (K C : ℝ) (B : ℕ) := exp 1*C + 4*exp 1*(1+K)*B + 1

theorem mass_recurrence {A t C K : ℝ} (ht : 1 ≤ t) (hut : P.u*t^5 = 1)
    (hH : 0 < P.H) (hn : 0 < P.n) (hA : 0 < A) (hsz : P.n*(3*P.H) ≤ A/t^4)
    (ha : 40*A^2 ≤ t) (htail : 64*(20*A)^4/t^2 ≤ 1/(P.n:ℝ)) (hk : 0 < k)
    (hmean : (∫ p, (lineBins k P.u 0 p : ℝ) ∂lineLaw) + 1 ≤ C*((k:ℝ)*P.u)*t)
    (hC : 0 < C) (hK : 0 < K) (hd : 0 < P.d) (hdK : (P.d:ℝ) ≤ K)
    (hcap : P.cap = K*t) (hJ : 0 < P.J) (r : ℕ) :
    P.mass k (r+1) P.H ≤ factor K C P.B *
      (K*t/P.J + K + P.mass k r P.H + ((k:ℝ)*P.u)*t/P.n) := by
  have ht' := zero_lt_one.trans_le ht
  have hu := P.hu
  have hn' : (1:ℝ) ≤ P.n := by exact_mod_cast hn
  let L := (k:ℝ)*P.u
  let f := P.mass k r P.H
  let Y := K*t/P.J + K + f + L*t/P.n
  have hf : 0 ≤ f := sum_nonneg fun _ _ => measureReal_nonneg
  have hl : 0 ≤ L*t/P.n := by unfold L; positivity
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hly : L*t/P.n ≤ Y := le_add_of_nonneg_left (by positivity)
  have hw := P.mass_wide_le hk hd hJ (by rw [hcap]; positivity) r
  rw [hcap] at hw
  have hb : K*t/P.J + P.d + P.d*f ≤ (1+K)*Y := by
    rw [add_mul,one_mul]
    refine add_le_add ?_ (mul_le_mul hdK ?_ hf hK.le)
    · exact (add_le_add le_rfl hdK).trans ((le_add_of_nonneg_right hf).trans
        (le_add_of_nonneg_right hl))
    · exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right hl)
  have hm : P.mass k r P.wide ≤ (1+K)*Y*(4*P.n*P.B) :=
    hw.trans (mul_le_mul hb (mul_le_mul_of_nonneg_right (by linarith only [hn']) (by positivity))
      (by positivity) (by positivity))
  refine (mass_step ht hut hH hn hA hsz ha htail hk hmean r).trans ?_
  calc
    _ ≤ exp 1 / P.n * (C*L*t + (1+K)*Y*(4*P.n*P.B)) + L*t/P.n :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) (by positivity)) le_rfl
    _ = exp 1*C*(L*t/P.n) + 4*exp 1*(1+K)*P.B*Y + L*t/P.n := by field_simp
    _ ≤ exp 1*C*Y + 4*exp 1*(1+K)*P.B*Y + Y :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hly (by positivity)) le_rfl) hly
    _ = factor K C P.B * Y := by unfold factor; ring

end BlockSpec
end OracleCount.GridCone
