module
public import Penalised.SumSecant
public import Penalised.SumBaseline
public import Penalised.ClockCoupling
import Mathlib.Tactic

/-! A common comparison event for every tilt, without selecting any
optimizing partition. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {n k J : ℕ} {f : ℝ → ℝ} {x A S : Fin k → ℝ}
    {X : Fin n → ℝ} {Ω : Type} {P : Fin k → Ω → Path} {ω : Ω} {w p d K ε : ℝ}

def CloseCosts (f : ℝ → ℝ) (x : Fin k → ℝ) (w p : ℝ) (J : ℕ)
    (X : Fin n → ℝ) (P : Fin k → Ω → Path) (ω : Ω) (ε : ℝ) : Prop :=
  ∃ A δ : Fin k → ℝ, (∀ i, 0 ≤ A i) ∧ (∀ i, 0 ≤ δ i) ∧
    sumError (f ∘ x) A δ w p n J ≤ ε ∧
    ∀ q : ℝ, |q| ≤ 1/2 →
      |empiricalBlockSum f X x (f ∘ x) w p q J -
        rawSum (f ∘ x) (fun i => blockSlope f n (x i) w J) w p q J P ω| ≤
        sumError (f ∘ x) A δ w p n J

theorem closeCosts_of_paths (hf : H1Density f) (hn : 0 < n) (hw : 0 < w)
    (hl : ∀ i, 0 ≤ x i) (hr : ∀ i, x i+w*J ≤ 1) (hF : ∀ i, 0 < f (x i))
    (hgood : goodApprox f x w J X (fun i => P i ω) (d/2))
    (hS : w * (∑ i, S i ^ 2) ≤ d/2)
    (hsig : ∀ i, ∀ t ∈ Icc (0:ℝ) J,
      |truePath f n (x i) w (f (x i)) t - blockSlope f n (x i) w J*t| ≤ S i)
    (hA : ∀ i, 0 ≤ A i)
    (hZ : ∀ i, ∀ t ∈ Icc (0:ℝ) J,
      |observation (P i ω) (blockSlope f n (x i) w J) t| ≤ A i)
    (hb : ∀ i, ∀ t ∈ Icc (0:ℝ) J, |blockSlope f n (x i) w J*t| ≤ A i)
    (hbound : ∀ δ : Fin k → ℝ, (∀ i, 0 ≤ δ i) → w*(∑ i, δ i ^ 2) ≤ d →
      sumError (f ∘ x) A δ w p n J ≤ ε) :
    CloseCosts f x w p J X P ω ε := by
  obtain ⟨R,hR,hY⟩ := hgood
  have hpos (i) : 0 ≤ R i := (sq_nonneg _).trans (hY i 0 ⟨le_rfl,by positivity⟩)
  let δ := fun i => √(R i + S i ^ 2)
  have hd (i) : 0 ≤ δ i := Real.sqrt_nonneg _
  have hsum : w*(∑ i, δ i ^ 2) ≤ d := by
    have he (i) : δ i ^ 2 = R i + S i ^ 2 := Real.sq_sqrt (add_nonneg (hpos i) (sq_nonneg _))
    simp only [he,Finset.sum_add_distrib,mul_add]
    linarith
  refine ⟨A,δ,hA,hd,hbound δ hd hsum,fun q hq =>
    empiricalBlockSum_bound hn hw hF hA hd ?_ ?_ ?_ hZ hb hq⟩
  · intro i
    apply continuousOn_const.mul
    apply ContinuousOn.sub _ continuousOn_const
    apply hf.ac.continuousOn.comp (show ContinuousOn (fun t => x i+w*t) _ by fun_prop)
    intro t ht
    rw [uIcc_of_le zero_le_one]
    exact ⟨by have := hl i; have := ht.1; dsimp; positivity,
      le_trans (by have := ht.2; dsimp; gcongr) (hr i)⟩
  · intro i t ht
    exact Real.le_sqrt_of_sq_le ((hY i t ht).trans (le_add_of_nonneg_right (sq_nonneg _)))
  · intro i t ht
    exact (hsig i t ht).trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (hpos i)))

def empiricalSecant (f : ℝ → ℝ) (x : Fin k → ℝ) (w c p q : ℝ)
    (J : ℕ) (X : Fin n → ℝ) :=
  let E := fun t => empiricalBlockSum f X x (f ∘ x) w p t J
  (E q - E 0)/(q*c)

theorem CloseCosts.secant {q c : ℝ} (h : CloseCosts f x w p J X P ω ε)
    (hq : |q| ≤ 1/2) :
    |empiricalSecant f x w c p q J X - rawSecant f n x w c p q J P ω| ≤
      2*ε/|q*c| := by
  obtain ⟨A,δ,_,_,he,hu⟩ := h
  unfold empiricalSecant rawSecant
  dsimp only
  rw [← sub_div,abs_div,sub_sub_sub_comm,two_mul]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add ((hu q hq).trans he) ((hu 0 (by norm_num)).trans he))) (abs_nonneg _)

end OracleCount.Penalised.Local
