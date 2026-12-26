module
public import Penalised.SumMoment
public import Penalised.BlockCompare
import Mathlib.Tactic

/-! The tilt-independent baseline of each block cancels in a difference of tilts.
The approximation error may vary from one block to another. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {k n : ℕ} {Ω : Type*}

def rawSum (F θ : Fin k → ℝ) (w p q : ℝ) (J : ℕ) (P : Fin k → Ω → Path) (ω : Ω) :=
  w * ∑ i, F i * (value (θ i) p q J (P i ω) - baseline (P i ω) (θ i) 0 J)

theorem rawSum_sub (F θ : Fin k → ℝ) (w p q q' : ℝ) (J : ℕ)
    (P : Fin k → Ω → Path) (ω : Ω) :
    rawSum F θ w p q J P ω - rawSum F θ w p q' J P ω =
      sumCost F θ w p q J P ω - sumCost F θ w p q' J P ω := by
  simp only [rawSum,sumCost,mul_sub,Finset.sum_sub_distrib,sub_sub_sub_cancel_right]

def empiricalBlockSum (f : ℝ → ℝ) (X : Fin n → ℝ) (x₀ F : Fin k → ℝ)
    (w p q : ℝ) (J : ℕ) :=
  w * ∑ i, empiricalBlockValue f X (x₀ i) w (F i) p q J

def sumError (F A δ : Fin k → ℝ) (w p : ℝ) (n J : ℕ) :=
  w * ∑ i, J * (penaltyError n w (F i) p (A i+δ i) + 18*F i*δ i*(A i+δ i))

variable {f : ℝ → ℝ} {X : Fin n → ℝ} {x₀ F θ A δ : Fin k → ℝ}
  {w p q q' : ℝ} {J : ℕ} {P : Fin k → Ω → Path} {ω : Ω}
  (hn : 0 < n) (hw : 0 < w) (hF : ∀ i, 0 < F i)
  (hA : ∀ i, 0 ≤ A i) (hd : ∀ i, 0 ≤ δ i)
  (ha : ∀ i, ContinuousOn (truePath f n (x₀ i) w (F i)) (Icc (0:ℝ) J))
  (hY : ∀ i, ∀ x ∈ Icc (0:ℝ) J, |empiricalPath X (x₀ i) w (F i) x -
    observation (P i ω) (θ i) x| ≤ δ i)
  (ha' : ∀ i, ∀ x ∈ Icc (0:ℝ) J, |truePath f n (x₀ i) w (F i) x - θ i*x| ≤ δ i)
  (hZ : ∀ i, ∀ x ∈ Icc (0:ℝ) J, |observation (P i ω) (θ i) x| ≤ A i)
  (hb : ∀ i, ∀ x ∈ Icc (0:ℝ) J, |θ i*x| ≤ A i)

include hn hw hF hA hd ha hY ha' hZ hb

theorem empiricalBlockSum_bound (hq : |q| ≤ 1/2) :
    |empiricalBlockSum f X x₀ F w p q J - rawSum F θ w p q J P ω| ≤
      sumError F A δ w p n J := by
  unfold empiricalBlockSum rawSum sumError
  rw [← mul_sub,abs_mul,abs_of_pos hw,← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ hw.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact empiricalBlockValue_bound hn hw (hF i) (hA i) (hd i) hq
    (ha i) (hY i) (ha' i) (hZ i) (hb i)

theorem empiricalBlockSum_sub_bound (hq : |q| ≤ 1/2) (hq' : |q'| ≤ 1/2) :
    |(empiricalBlockSum f X x₀ F w p q J - empiricalBlockSum f X x₀ F w p q' J) -
      (sumCost F θ w p q J P ω - sumCost F θ w p q' J P ω)| ≤
      2 * sumError F A δ w p n J := by
  rw [← rawSum_sub, sub_sub_sub_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add
    (empiricalBlockSum_bound hn hw hF hA hd ha hY ha' hZ hb hq)
    (empiricalBlockSum_bound hn hw hF hA hd ha hY ha' hZ hb hq'))

end OracleCount.Penalised.Local
