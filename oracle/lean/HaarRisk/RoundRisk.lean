module

public import HaarRisk.RoundPartition
import Mathlib.Tactic

/-! # Uniform rounding error on the sparse grid

After removal of short cells, one deterministic rounding works simultaneously
on every sample. The common additive error has expectation O(l⁻⁶), even when
the input partition is chosen using the same observations. -/

open MeasureTheory Set Filter
noncomputable section
namespace OracleCount.HaarRisk
open GeneralPilot SharpRisk Information Round
set_option maxHeartbeats 700000

private theorem round_loss_ext {f : ℝ → ℝ} {n : ℕ} (X : Fin n → ℝ)
    {B : Bins} (hb : FreePartition B) : lossOf (ext f) X B = lossOf f X B := by
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨hl,hlr,hr⟩ := hb.proper e he
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hlr.le]
  intro x hx
  dsimp only
  rw [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1,hx.2.trans hr⟩)]

public theorem round_risk {f : ℝ → ℝ} (hf : H1Density f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      let G := ⌈widthScale n*l^40⌉₊
      let grid := (Finset.range (G+1)).image (fun i : ℕ => (i:ℝ)/G)
      ∃ Y : (Fin n → ℝ) → ℝ, Integrable Y (sampleLaw f n) ∧
        (∫ X, Y X ∂sampleLaw f n) ≤ C/l^6 ∧
        ∀ B : Bins, FreePartition B → (B.card:ℝ) ≤ l*widthScale n →
          (∀ e ∈ B, 1/l^6 ≤ widthScale n*(e.2-e.1)) →
          ∃ Q : Bins, FreePartition Q ∧ Q.card ≤ B.card ∧
            (∀ e ∈ Q, e.1 ∈ grid ∧ e.2 ∈ grid) ∧
            ∀ X, widthScale n^2 * lossOf f X Q ≤
              (1+C/l^6)*(widthScale n^2 * lossOf f X B) + Y X := by
  obtain ⟨M,hM,hwin⟩ := window_pairs
  let g := (Ioc (0:ℝ) 1).indicator (deriv f)
  have hD : Dens (ext f) g := hf.dens
  have := hD.prob
  have hM0 : 0 < M := by linarith
  have hE := energy_nn g
  let A := 1+2*M*(3+energy g)^2
  have hA : 0 < A := by unfold A; positivity
  let C := 16 + (32*energy g + 8*A)
  have hC : 16 ≤ C := by unfold C; linarith
  refine ⟨C,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ)] with l hl
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hm : Tendsto widthScale atTop atTop := cbrt_tendsto
  filter_upwards [eventually_ge_atTop 2,hm.eventually_ge_atTop (2*(2+energy g)),
    ((tendsto_pow_atTop two_ne_zero).comp hm).eventually_ge_atTop (l^40)] with n hn hmE hml
  let m := widthScale n
  let G := ⌈m*l^40⌉₊
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by unfold m widthScale; positivity
  have he : m^3 = n := scale_cube n
  have hgrid : m*l^40 ≤ (G:ℝ) := Nat.le_ceil _
  have hG : 2*(2+energy g) ≤ (G:ℝ) :=
    hmE.trans ((le_mul_of_one_le_right hm0.le (one_le_pow₀ hl1)).trans hgrid)
  have hg : 0 < G := Nat.ceil_pos.mpr (by positivity)
  have hGn : G ≤ n := by
    apply Nat.ceil_le.mpr
    rw [← he]
    exact (mul_le_mul_of_nonneg_left hml hm0.le).trans_eq (by change m*m^2=m^3;ring)
  let τ := 1/l^6
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : τ ≤ 1/3 := one_div_le_one_div_of_le (by norm_num)
    (hl.trans (le_self_pow₀ hl1 (by decide)))
  have hgap : 1/(G:ℝ) ≤ τ*(τ/m) := by
    have h12 : m*l^12 ≤ (G:ℝ) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by decide : 12 ≤ 40)) hm0.le).trans hgrid
    refine (one_div_le_one_div_of_le (by positivity) h12).trans_eq ?_
    unfold τ
    field_simp
  obtain ⟨Z,hi,hZ,hz⟩ := sparse_windows hwin hM hD hn hg hG hGn hl1 hm0 he hgrid
  let Y := fun X => 32*τ*energy g + 8/(τ^2*n)*Z X
  rw [show sampleLaw f n = sampleLaw (ext f) n by unfold sampleLaw; rw [hf.law_ext]]
  refine ⟨Y,(integrable_const _).add (hi.const_mul _),?_,?_⟩
  · unfold Y
    rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,
      one_smul,integral_const_mul]
    refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hZ (by positivity))).trans ?_
    change 32*τ*energy g + 8/(τ^2*n)*(A*n/l^18) ≤ C/l^6
    calc
      _ = (32*energy g + 8*A)/l^6 := by unfold τ; field_simp
      _ ≤ C/l^6 := div_le_div_of_nonneg_right (by unfold C;linarith) (by positivity)
  · intro B hB hcard hw
    obtain ⟨Q,hQ,hc,hq,he'⟩ := assemble hD hn0 hg hm0 he ht ht' hgap hB hw
      (Z:=Z) (fun X => hz X B hcard)
    refine ⟨Q,hQ,hc,hq,fun X => ?_⟩
    specialize he' X
    rw [round_loss_ext X hB,round_loss_ext X hQ] at he'
    have hp : 0 ≤ lossOf f X B := Finset.sum_nonneg fun e he =>
      binLossOf_nonneg (hB.proper e he).2.1.le
    refine he'.trans (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_)
      (mul_nonneg (sq_nonneg _) hp)) le_rfl)
    rw [show 16*τ=16/l^6 by unfold τ;ring]
    exact div_le_div_of_nonneg_right hC (by positivity)

end OracleCount.HaarRisk
