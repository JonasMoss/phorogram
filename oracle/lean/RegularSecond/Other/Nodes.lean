module
public import RegularSecond.Other.Bias

/-! # Projected empirical error at the spline nodes -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Other

open Spline

variable {f f' : ℝ → ℝ} {m J n : ℕ} {F C α : ℝ}

/-- Center the empirical spline discrepancy by its expectation. -/
def fluct (f : ℝ → ℝ) (J m : ℕ) (X : Fin n → ℝ) (x : ℝ) :=
  splinePilot J X x - hatProj J (hist (1 / m) 0 X) x - hatProj J (dev m f) x

/-- At one point x the centered discrepancy is the mean-zero empirical
average of the kernel residual in its second argument. -/
theorem fluct_eq (hf : UnitH1 f f') (hm : 0 < m) {X : Fin n → ℝ} (hX : Inside X) (x : ℝ) :
    fluct f J m X x = (∑ i, dk J m x (X i)) / n - ∫ y, f y * dk J m x y ∂unitVol := by
  have hK : MemLp (hatKernel J x) 2 unitVol := by rw [kernel_row]; exact hatSum_memLp J _
  have h1 : hatProj J (hist (1 / m) 0 X) x = (∑ i, av m (hatKernel J x) (X i)) / n := by
    rw [hatProj,kerOp,ii_eq,← hist_pair hm hX hK]
    congr 1;ext;ring
  have h2 : hatProj J (dev m f) x = ∫ y, f y * dk J m x y ∂unitVol := by
    have hL : MemLp f 2 unitVol := hf.memLp.restrict _
    rw [hatProj,kerOp,ii_eq,dk,← cross_eq hm hL hK,← dev_pair hm hL hK]
    congr 1;ext;ring
  rw [fluct,h1,h2,splinePilot,linPilot,← sub_div,← Finset.sum_sub_distrib]
  rfl

private theorem fluct_spline (hf : UnitH1 f f') (J : ℕ) (hm : 0 < m) (X : Fin n → ℝ) :
    ∃ a, fluct f J m X = hatSum J a := by
  refine ⟨fun i => (gc J X i - hatCoef J (hist (1 / m) 0 X) i) - hatCoef J (dev m f) i,?_⟩
  ext x
  rw [fluct,pilot_eq,hatProj_eq (hist_memLp hm X),hatProj_eq (dev_memLp hm (hf.memLp.restrict _)),
    hatSum_sub,hatSum_sub]

private theorem bounded_by_nodes {a : ℕ → ℝ} {y : ℝ} (hJ : 0 < J) (hy : y ∈ Ioc (0:ℝ) 1)
    (ht : ∀ i : ℕ, i ≤ J → |hatSum J a (i / J)| ≤ C) :
    |hatSum J a y| ≤ C := by
  obtain ⟨hi,hyi⟩ := mem_tag hJ hy
  let i := meshTag J y
  have h1 := ht i (Nat.le_of_lt hi)
  have h2 := ht (i+1) hi
  rw [hatSum_node hJ (Nat.le_of_lt hi)] at h1
  rw [hatSum_node hJ hi] at h2
  obtain ⟨hy1,hy2⟩ := (mem_ucell J i y).mp hyi
  have hJ' : (0:ℝ) < J := by positivity
  rw [div_lt_iff₀ hJ',mul_comm] at hy1
  rw [le_div_iff₀ hJ',mul_comm] at hy2
  rw [hatSum_cell hi a hy1.le hy2,abs_le]
  have h3 : 0 ≤ J*y - i := by linarith
  have h4 : 0 ≤ 1-(J*y - i) := by linarith
  obtain ⟨a1,a2⟩ := abs_le.mp h1
  obtain ⟨b1,b2⟩ := abs_le.mp h2
  change -C ≤ a i + (a (i+1) - a i) * (J*y-i) ∧ a i + (a (i+1) - a i) * (J*y-i) ≤ C
  constructor
  · linarith [mul_le_mul_of_nonneg_right a1 h4,mul_le_mul_of_nonneg_right b1 h3]
  · linarith [mul_le_mul_of_nonneg_right a2 h4,mul_le_mul_of_nonneg_right b2 h3]

theorem by_nodes (hf : UnitH1 f f') (hJ : 0 < J) (hm : 0 < m) {X : Fin n → ℝ}
    (ht : ∀ i : ℕ, i ≤ J → |fluct f J m X (i / J)| ≤ C) :
    |crit J m X - splineCrit J m X| ≤
      2 * C^2 + 24 * slopeEnergy f' * J ^ 2 / m ^ 4 := by
  rw [correction_eq hJ hm]
  have := unitVol_isProb
  have hp := hatProj_memLp (J := J) (dev_memLp hm (hf.memLp.restrict _))
  have hi := hp.integrable_sq
  let b := hatProj J (dev m f)
  calc _ ≤ ∫ x, (2*C^2 + 2*b x ^ 2) ∂unitVol := by
          refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
            ((integrable_const _).add (hi.const_mul 2)) ?_
          filter_upwards [unit_ae] with x hx
          have h : |fluct f J m X x| ≤ C := by
            obtain ⟨a,e⟩ := fluct_spline hf J hm X
            rw [e] at ht ⊢
            exact bounded_by_nodes hJ hx ht
          have h0 := pow_le_pow_left₀ (abs_nonneg _) h 2
          rw [sq_abs,fluct] at h0
          dsimp only [b]
          nlinarith [sq_nonneg (splinePilot J X x - hatProj J (hist (1 / m) 0 X) x - 2*b x)]
    _ ≤ _ := by
      rw [integral_add (integrable_const _) (hi.const_mul 2), integral_const,
        probReal_univ,one_smul,integral_const_mul]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (projected_bias hf hJ hm)
        (zero_le_two : (0:ℝ) ≤ 2)).trans_eq (by ring))

end OracleCount.RegularSecond.Other
