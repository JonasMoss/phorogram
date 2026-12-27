module
public import Penalised.FastStationaryGeometry
public import Penalised.FastSlopeSumLoss
import Mathlib.Tactic

/-! Bound the projection error of every selected subfamily by splitting on the detected subinterval. See oracle/notes/critical-optimum.md, Positive stationary points. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryCost
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate ScanPower ShapePairRate SlopeSumEnvelope SlopeSumRefine SlopeSumWide ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumCubic MarkedBase MarkedBias PressureValue SlopeSumUnion SlopeSumLoss StationaryGeometry
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C : Bins} {e : ℝ × ℝ}
    {a b w h L U l α K M T R γ s D c v m : ℝ}
    {N : ℕ → ℕ} {V W A : ℕ → ℝ}

theorem rescale (hc : Budget α l U 1 c) (hs : s ∈ Ioc (0:ℝ) 1) :
    Budget α l U s (c/s^2) := by
  have hp := hs.1
  refine ⟨hc.small.trans (le_div_iff₀' (sq_pos_of_pos hp) |>.mpr ?_),?_,?_⟩
  · exact mul_le_of_le_one_left (by linarith [hc.small]) (pow_le_one₀ hp.le hs.2)
  · refine hc.outlier.trans_eq ?_
    field_simp
  refine hc.split.trans_eq ?_
  field_simp

theorem bias (H : MarkedCell.Model f g l U T) (he : Bias.Inside e)
    (hg : 0 ≤ γ) (hm : 0 < m) (hK : 0 < K) (hk : ∀ x ∈ Icc m b, x^(γ-1) ≤ K)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ∈ Icc m b)
    (hl : ∀ x ∈ Icc e.1 e.2, ∀ y ∈ Icc e.1 e.2, |f x-f y| ≤ s*|x-y|)
    (hs : 0 ≤ s) :
    Bias.gap f (Bias.phi γ) e ≤ K*s^2*(e.2-e.1)^3 := by
  have hf := H.dens.cont
  obtain ⟨y,hy,hy'⟩ := Bias.avg_attained hf he
  have hy'' := Ioo_subset_Icc_self hy
  let G := fun t => powerDev γ (f t) (Bias.avg f e)
  have hi : Continuous G := (((Bias.phi_cont hg).comp hf).sub continuous_const).sub
    (continuous_const.mul (hf.sub continuous_const))
  rw [← Bias.centered hf ((Bias.phi_cont hg).comp hf) he (Bias.psi γ)]
  have hu := intervalIntegral.integral_mono_on he.2.1.le (hi.intervalIntegrable (μ := volume) _ _)
    (intervalIntegrable_const (c := K*(s*(e.2-e.1))^2)) (by
      intro x hx
      unfold G
      rw [← hy']
      refine (power_quadratic hg hm hk (hF x (Icc_subset_Icc he.1 he.2.2 hx))
        (hF y (Icc_subset_Icc he.1 he.2.2 hy''))).trans
        (mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hl x hx y hy'').trans
          (le_trans (mul_le_mul_of_nonneg_left ?_ hs) (le_abs_self _)))) hK.le)
      rw [abs_le]
      constructor <;> linarith only [hy.1,hy.2,hx.1,hx.2])
  rw [intervalIntegral.integral_const,smul_eq_mul] at hu
  exact hu.trans_eq (by ring)



theorem projection (H : Sample f g l U w h L K α v Y B)
    (P : MarkedCell.Model f g l U T) (hd : Detect f D) (hD : 0 < D)
    (hc : Budget α l U 1 c) (hg : 0 ≤ γ) (hm : 0 < m)
    (hM : 0 < M) (hk : ∀ x ∈ Icc m b, x^(γ-1) ≤ M)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ∈ Icc m b) (he : e ∈ B) :
    ∃ d : ℝ × ℝ, e.1 ≤ d.1 ∧ d.2 ≤ e.2 ∧ w ≤ d.2-d.1 ∧
      (n:ℝ)*Bias.gap f (Bias.phi γ) e ≤ M*D^5*c*(L+SlopeSumContrast.excess (densLaw f) Y L d) := by
  have hi := H.fit.valid.1.proper e he
  obtain ⟨p,q,s,hp,hq,hlen,hs,hsteep,hlip⟩ := hd _ hi
  have h₀ := mul_le_mul_of_nonneg_left
    (StationaryCost.bias P hi hg hm hM hk hF hlip (mul_nonneg hD.le hs.1)) (Nat.cast_nonneg n)
  have hpos : 0 < c := by linarith [hc.small]
  rcases hs.1.eq_or_lt with hz|hz
  · refine ⟨e,le_rfl,le_rfl,H.fit.valid.2 e he,?_⟩
    rw [← hz] at h₀
    simp only [mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul] at h₀
    exact h₀.trans (mul_nonneg (by positivity)
      (add_nonneg (zero_le_one.trans H.level) (le_max_right ..)))
  obtain ⟨d,ha,hb,hw,hcount⟩ := SlopeSumContrast.witness H (rescale hc ⟨hz,hs.2⟩) hz hsteep he
  refine ⟨d,ha,hb,hw,h₀.trans ?_⟩
  have hlen' := hlen.trans (mul_le_mul_of_nonneg_left (le_max_left (q-p) 0) hD.le)
  rw [portion,min_eq_right hq,max_eq_right hp] at hcount
  calc
    _ ≤ (n:ℝ)*(M*(D*s)^2*(D*max (q-p) 0)^3) := by
      gcongr
      exact sub_nonneg.mpr hi.2.1.le
    _ = M*D^5*s^2*((n:ℝ)*(max (q-p) 0)^3) := by ring
    _ ≤ M*D^5*s^2*(c/s^2*(L+SlopeSumContrast.excess (densLaw f) Y L d)) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by field_simp

theorem aggregate (H : Sample f g l U w h L K α v Y B)
    (P : MarkedCell.Model f g l U T) (hdet : Detect f D) (hD : 0 < D)
    (hc : Budget α l U 1 c) (hg : 0 ≤ γ) (hm : 0 < m)
    (hM : 0 < M) (hk : ∀ x ∈ Icc m b, x^(γ-1) ≤ M)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ∈ Icc m b)
    (hR : Global (densLaw f) w (2*L) Y R) (hd : C ⊆ B) :
    (∑ e ∈ C, (n:ℝ)*Bias.gap f (Bias.phi γ) e) ≤ M*D^5*c*(C.card*L + R) := by
  choose! F h₁ h₂ h₃ hx using fun e he =>
    StationaryCost.projection H P hdet hD hc hg hm hM hk hF (hd (show e ∈ C from he))
  obtain ⟨hi,hdis⟩ := separated_image (F := F) H.fit.valid hd
    (fun e he => ⟨h₁ e he,h₂ e he,h₃ e he⟩) H.width
  have hu := hR (C.image F) (by
    intro e he
    obtain ⟨d,hd',rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hl,_,hr⟩ := H.fit.valid.1.proper _ (hd hd')
    exact ⟨⟨hl.trans (h₁ _ hd'),sub_pos.mp (H.width.trans_le (h₃ _ hd')),(h₂ _ hd').trans hr⟩,
      h₃ _ hd'⟩) hdis
  rw [Finset.sum_image hi] at hu
  refine (Finset.sum_le_sum hx).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  have : 0 < c := by linarith [hc.small]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) (by positivity)



/-- A single coefficient works for all samples, prices and selected subfamilies.
R is the excess of disjoint standardised counts above twice the level. -/
theorem selected (P : MarkedCell.Model f g l U T) (hdet : Detect f D) (hD : 0 < D)
    (α : ℝ) (hg : 0 ≤ γ) :
    ∃ J > (0:ℝ), ∀ {n : ℕ} {Y : Fin n → ℝ} {B : Bins} {w h L K v R : ℝ},
      Sample f g l U w h L K α v Y B → 0 ≤ R →
      Global (densLaw f) w (2*L) Y R → ∀ C ⊆ B,
      (∑ e ∈ C, (n:ℝ)*MarkedBase.cell γ f Y e) ≤ J*(C.card*L+R) := by
  obtain ⟨m,b,hm,h₁,hl,hu,hF⟩ := power_range P.dens.cont P.positive P.pos U
  obtain ⟨M,hM,hk⟩ := curvature_cap hm (h₁.1.trans h₁.2) γ
  obtain ⟨c,hc⟩ := SlopeSumContrast.budget P.pos P.ordered zero_lt_one α
  have hp : 0 < c := by linarith [hc.small]
  have hb := zero_lt_one.trans_le h₁.2
  refine ⟨M*D^5*c + 2*(M*b) + 2*M*b*b,by positivity,?_⟩
  intro n Y B w h L K v R H hr hR C hC
  have hcost (e) (he : e ∈ C) :
      (n:ℝ)*MarkedBase.cell γ f Y e ≤ (n:ℝ)*Bias.gap f (Bias.phi γ) e +
        M*b*ShapePacking.square (densLaw f) Y e + 2*M*b*b := by
    have hi := H.fit.valid.1.proper _ (hC he)
    obtain ⟨x,hx,hx'⟩ := Bias.avg_attained P.dens.cont hi
    have hA : Bias.avg f e ∈ Icc m b := by
      rw [← hx']
      exact hF x (Icc_subset_Icc hi.1 hi.2.2 (Ioo_subset_Icc_self hx))
    have hy := (H.heights e.1 e.2 hi.1 hi.2.2 (H.fit.valid.2 _ (hC he))).2.2
    exact SlopeSumLoss.noise P hg hm h₁ hM hk hi H.size hA ⟨hl.trans hy.1,hy.2.trans hu⟩
  refine (Finset.sum_le_sum hcost).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum C _ (M*b),
    Finset.sum_const,nsmul_eq_mul]
  have hsq := SlopeSumLoss.squares hR H.fit.valid hC H.width
  have ht := le_mul_of_one_le_right (Nat.cast_nonneg C.card) H.level
  have hsize : (C.card:ℝ) ≤ C.card*L + R := ht.trans (le_add_of_nonneg_right hr)
  rw [add_mul,add_mul]
  refine add_le_add (add_le_add (StationaryCost.aggregate H P hdet hD hc hg hm hM hk hF hR hC)
    ?_) ?_
  · rw [mul_comm 2 (M*b), mul_assoc (M*b) 2]
    exact mul_le_mul_of_nonneg_left (by linarith only [hsq,hr]) (by positivity)
  rw [mul_comm (C.card:ℝ)]
  exact mul_le_mul_of_nonneg_left hsize (by positivity)

end OracleCount.Penalised.Extreme.Fast.StationaryCost
