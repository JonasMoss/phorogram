module
public import Penalised.FastSlopeSumCubic
import Mathlib.Tactic

/-! Uniform comparison of the realised loss with the projection error and squared standardised count at any legal width. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumLoss
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces ScanPower ShapePairRate SlopeSumEnvelope SlopeSumRefine SlopeSumWide ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumCubic MarkedBase MarkedBias PressureValue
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


theorem constants (P : MarkedCell.Model f g l U T) (hg : 0 ≤ γ) :
    ∃ M > (0:ℝ), ∀ {n : ℕ} {Y : Fin n → ℝ} {w K : ℝ}, 2 ≤ n →
      ShapeHeight.Heights f Y w l U K → ∀ e, Bias.Inside e → w ≤ e.2-e.1 →
      (n:ℝ)*MarkedBase.cell γ f Y e ≤
        M*((n:ℝ)*(e.2-e.1)^3 + ShapePacking.square (densLaw f) Y e + 1) := by
  obtain ⟨m,b,hm,h₁,hl,hu,hF⟩ := power_range P.dens.cont P.positive P.pos U
  obtain ⟨K,hK,hk⟩ := curvature_cap hm (h₁.1.trans h₁.2) γ
  have hb := zero_lt_one.trans_le h₁.2
  let M := K*T^2 + K*b + 2*K*b*b
  refine ⟨M,by unfold M;positivity,?_⟩
  intro n Y w K' hn h e he hw
  obtain ⟨x,hx,hx'⟩ := Bias.avg_attained P.dens.cont he
  have hA : Bias.avg f e ∈ Icc m b := by
    rw [← hx']
    exact hF x (Icc_subset_Icc he.1 he.2.2 (Ioo_subset_Icc_self hx))
  have hy := (h e.1 e.2 he.1 he.2.2 hw).2.2
  have hh := noise P hg hm h₁ hK hk he hn hA
    (show sampleHeight Y e.1 e.2 ∈ Icc m b from ⟨hl.trans hy.1,hy.2.trans hu⟩)
  have hq := bias P he hg hm hK hk hF hA
  have ha : K*T^2 ≤ M := by unfold M; linarith only [show 0 < K*b by positivity,show 0 < 2*K*b*b by positivity]
  have hc : K*b ≤ M := by unfold M; linarith only [show 0 ≤ K*T^2 by positivity,show 0 < 2*K*b*b by positivity]
  have hd : 2*K*b*b ≤ M := by unfold M; exact le_add_of_nonneg_left (by positivity)
  have hp := sub_pos.mpr he.2.1
  linarith only [hh,hd,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (n:ℝ)*(e.2-e.1)^3),
    mul_le_mul_of_nonneg_right hc
      (by unfold ShapePacking.square; positivity : 0 ≤ ShapePacking.square (densLaw f) Y e)]

def onSlope (S : Bins) (e : ℝ × ℝ) := ∃ d ∈ S, d.1 ≤ e.1 ∧ e.2 ≤ d.2

theorem inside (hb : Valid w B) (hd : C ⊆ B) (hw : 0 < w) :
    Isolated C := by
  simpa using (separated_image (F := id) hb hd
    (fun e he => ⟨le_rfl,le_rfl,hb.2 _ (hd he)⟩) hw).2

theorem cubes {c : (ℝ × ℝ) → ℝ} (h : Control f S c w L α Y R) (hv : v ∈ Icc (0:ℝ) (2*L))
    (hB : NearMax w 1 (criterion α v Y) B) (hd : C ⊆ B)
    (hx : ∀ e ∈ C, onSlope S e) :
    (∑ e ∈ C, (n:ℝ)*(e.2-e.1)^3) ≤ (∑ d ∈ S, c d)*(C.card*L+R) := by
  rw [Finset.sum_mul]
  have hx' := Finset.sum_le_sum (s := S) fun d he => h.2 _ hv _ hB d he C hd
  rw [Finset.sum_comm] at hx'
  refine le_trans ?_ hx'
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨d,h₁,h₂,h₃⟩ := hx e he
  have hnon (a : ℝ × ℝ) (_ : a ∈ S) : 0 ≤ (n:ℝ)*(portion e a.1 a.2)^3 :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_max_right ..) _)
  have hle := Finset.single_le_sum hnon h₁
  have hlen : portion e d.1 d.2 = e.2-e.1 := by
    unfold portion
    rw [min_eq_left h₃,max_eq_left h₂,
      max_eq_left (sub_nonneg.mpr (hB.valid.1.proper _ (hd he)).2.1.le)]
  rw [hlen] at hle
  exact hle

theorem squares (hg : Global Q w (2*L) Y R) (hb : Valid w B) (hd : C ⊆ B) (hw : 0 < w) :
    (∑ e ∈ C, ShapePacking.square Q Y e) ≤ 2*(C.card*L)+R := by
  have hu := hg C (fun e he => ⟨hb.1.proper _ (hd he),hb.2 _ (hd he)⟩) (inside hb hd hw)
  have hx := Finset.sum_le_sum (s := C) fun e _ =>
    le_max_left (ShapePacking.square Q Y e-2*L) 0
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hx
  linarith only [hu,hx]

end OracleCount.Penalised.Extreme.Fast.SlopeSumLoss
