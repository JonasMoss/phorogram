module
public import HaarRisk.OraclePerturb
import Mathlib.Tactic

/-! A drift with square-integrable derivative can be removed before or after
tree optimization. No minimum width or balance restriction is needed. -/
open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open SharpRisk
variable {D : ℝ → ℝ → Finset ℝ} {f B C : ℝ → ℝ} {m K : ℝ}

theorem oracle_of_tree_bound
    (h : ∀ T : Tree, T.Valid 0 0 1 → T.Allowed D 0 1 →
      |√(objective f B m T) - √(objective f C m T)| ≤ K) :
    |√(oracleValue D f B m) - √(oracleValue D f C m)| ≤ K := by
  have : Nonempty {T : Tree // T.Valid 0 0 1 ∧ T.Allowed D 0 1} :=
    ⟨⟨.leaf,zero_lt_one,trivial⟩⟩
  have one (P Q : ℝ → ℝ) (hh : ∀ T : Tree, T.Valid 0 0 1 → T.Allowed D 0 1 →
      √(objective f P m T) - √(objective f Q m T) ≤ K) :
      √(oracleValue D f P m) - √(oracleValue D f Q m) ≤ K := by
    rw [sub_le_comm]
    by_cases ht : √(oracleValue D f P m) - K ≤ 0
    · exact ht.trans (Real.sqrt_nonneg _)
    have hb : (√(oracleValue D f P m) - K)^2 ≤ oracleValue D f Q m := by
      unfold oracleValue
      apply le_ciInf
      rintro ⟨T,hv,ha⟩
      have hw := Real.sqrt_le_sqrt (oracle_le f P m hv ha)
      have hq := hh T hv ha
      exact (pow_le_pow_left₀ (not_le.mp ht).le
        (show √(oracleValue D f P m) - K ≤ √(objective f Q m T) by linarith) 2).trans_eq
          (Real.sq_sqrt (objective_nonneg f Q m hv))
    exact (Real.sqrt_sq (not_le.mp ht).le).symm.le.trans (Real.sqrt_le_sqrt hb)
  exact abs_sub_le_iff.mpr ⟨one B C fun T hv ha => (abs_sub_le_iff.mp (h T hv ha)).1,
    one C B fun T hv ha => (abs_sub_le_iff.mp (h T hv ha)).2⟩

/-- Pathwise bridge-to-motion correction, with arbitrary scalar z. -/
theorem oracle_bridge_shift (D : ℝ → ℝ → Finset ℝ) (f B : ℝ → ℝ) (m z : ℝ)
    {v : ℝ → ℝ} (hv : Continuous v) :
    |√(oracleValue D f (fun x => B x + z * prim v x) m) - √(oracleValue D f B m)| ≤
      |z| * √(∫ x in (0:ℝ)..1, v x ^ 2) := by
  apply oracle_of_tree_bound
  intro T ht _
  let E := fun l r : ℝ => z^2 * ∫ x in l..r, v x ^ 2
  have hadd (l t r : ℝ) : E l t + E t r = E l r := by
    unfold E
    have hsq : Continuous (fun x => v x ^ 2) := hv.pow 2
    rw [← mul_add,intervalIntegral.integral_add_adjacent_intervals
      (hsq.intervalIntegrable l t) (hsq.intervalIntegrable t r)]
  refine (tree_energy_perturb (B := fun x => B x + z * prim v x) (C := B)
    f m ht E hadd ?_).trans ?_
  · rintro ⟨l,r⟩ he
    have hw : l < r := (ht.bins_free.proper _ he).2.1
    have h := int_sq_split hw (hv.intervalIntegrable l r) ((hv.pow 2).intervalIntegrable l r)
    have ha : (∫ x in l..r, v x)^2/(r-l) ≤ ∫ x in l..r, v x ^ 2 :=
      h.symm ▸ le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg_of_forall hw.le fun _ => sq_nonneg _)
    dsimp only [E]
    rw [show B r + z * prim v r - (B l + z * prim v l) - (B r - B l) =
      z * (prim v r - prim v l) by ring, prim_sub hv, mul_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
  · unfold E
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

end OracleCount.HaarRisk
