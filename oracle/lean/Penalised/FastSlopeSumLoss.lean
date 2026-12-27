module
public import Penalised.FastSlopeSumUnion
import Mathlib.Tactic

/-! Uniform comparison of the realised loss with the projection error and squared standardised count at any legal width. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumLoss
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces ScanPower ShapePairRate SlopeSumEnvelope SlopeSumRefine SlopeSumWide ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumCubic MarkedBase MarkedBias PressureValue
open SlopeSumUnion
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

theorem bias (P : MarkedCell.Model f g l U T) (he : Bias.Inside e) (hg : 0 ≤ γ)
    (hm : 0 < m) (hK : 0 < K) (hk : ∀ x ∈ Icc m b, x^(γ-1) ≤ K)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ∈ Icc m b)
    (hA : Bias.avg f e ∈ Icc m b) :
    Bias.gap f (Bias.phi γ) e ≤ K*T^2*(e.2-e.1)^3 := by
  have hf := P.dens.cont
  let G := fun t => powerDev γ (f t) (Bias.avg f e)
  have hi : Continuous G := (((Bias.phi_cont hg).comp hf).sub continuous_const).sub
    (continuous_const.mul (hf.sub continuous_const))
  rw [← Bias.centered hf ((Bias.phi_cont hg).comp hf) he (Bias.psi γ)]
  have hu := intervalIntegral.integral_mono_on he.2.1.le (hi.intervalIntegrable (μ := volume) _ _)
    (intervalIntegrable_const (c := K*(T*(e.2-e.1))^2)) (by
      intro x hx
      exact (power_quadratic hg hm hk (hF x (Icc_subset_Icc he.1 he.2.2 hx)) hA).trans
        (mul_le_mul_of_nonneg_left
          (sq_le_sq.mpr ((oscillation hf P.nn P.lip he hx).trans (le_abs_self _))) hK.le))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hu
  exact hu.trans_eq (by ring)

theorem noise (P : MarkedCell.Model f g l U T) (hg : 0 ≤ γ)
    (hm : 0 < m) (h₁ : 1 ∈ Icc m b) (hK : 0 < K) (hk : ∀ x ∈ Icc m b, x^(γ-1) ≤ K)
    (he : Bias.Inside e) (hn : 2 ≤ n) (hA : Bias.avg f e ∈ Icc m b)
    (hy : sampleHeight Y e.1 e.2 ∈ Icc m b) :
    (n:ℝ)*MarkedBase.cell γ f Y e ≤ (n:ℝ)*Bias.gap f (Bias.phi γ) e +
      K*b*ShapePacking.square (densLaw f) Y e + 2*K*b*b := by
  let y := sampleHeight Y e.1 e.2
  let A := Bias.avg f e
  have hx := (abs_le.mp (smoothing hg hm h₁ hK hk hn he hA hy)).2
  have hw := sub_pos.mpr he.2.1
  have hh := mul_le_mul_of_nonneg_left (power_quadratic hg hm hk hA hy)
    (show 0 ≤ (n:ℝ)*(e.2-e.1) by positivity)
  have hz : (n:ℝ)*(e.2-e.1)*(A-y)^2 = ShapePacking.square (densLaw f) Y e*A := by
    rw [show (A-y)^2 = (y-A)^2 by ring]
    exact ShapeResidual.score_eq P.dens P.slopes P.pos hn he.1 he.2.1 he.2.2 Y
  have ht := mul_le_mul_of_nonneg_left hA.2 (show
    0 ≤ K*ShapePacking.square (densLaw f) Y e by unfold ShapePacking.square;positivity)
  unfold A y at hz
  unfold MarkedBase.cell powerDev
  rw [Bias.decomposition P.dens.cont ((Bias.phi_cont hg).comp P.dens.cont) he]
  unfold powerDev at hx hh
  linarith only [hx,hh,ht,congrArg (K*·) hz]


theorem inside (hb : Valid w B) (hd : C ⊆ B) (hw : 0 < w) :
    Isolated C := by
  simpa using (separated_image (F := id) hb hd
    (fun e he => ⟨le_rfl,le_rfl,hb.2 _ (hd he)⟩) hw).2

theorem squares (hg : Global Q w (2*L) Y R) (hb : Valid w B) (hd : C ⊆ B) (hw : 0 < w) :
    (∑ e ∈ C, ShapePacking.square Q Y e) ≤ 2*(C.card*L)+R := by
  have hu := hg C (fun e he => ⟨hb.1.proper _ (hd he),hb.2 _ (hd he)⟩) (inside hb hd hw)
  have hx := Finset.sum_le_sum (s := C) fun e _ =>
    le_max_left (ShapePacking.square Q Y e-2*L) 0
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hx
  linarith only [hu,hx]

end OracleCount.Penalised.Extreme.Fast.SlopeSumLoss
