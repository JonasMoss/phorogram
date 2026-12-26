module

public import GridH1.VisitBound

/-! Visits to a deterministic set of spatial cells, uniformly over exact grid fits. -/
open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {lam : ℝ}

def sparseBudget (n N : ℕ) (T μ : ℝ) :=
  √T*√((2:ℝ)^N)*μ^(1/8:ℝ) + (1+log n)

theorem visited_sparse (hf : PosDens f g lam) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (n : ℕ) (T : ℝ), 2 ≤ T → (n:ℝ) = T^3 →
    ∀ G : ℕ, T ≤ G → ∀ N : ℕ, D ≤ n*width N →
    ∀ (S : Finset ℕ) (μ : ℝ), 0 < μ → (∀ z ∈ S, z < 2^N) → (S.card:ℝ) ≤ μ*2^N →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ C*sparseBudget n N T μ ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ P, GridFit f X G P →
        (((posKnots P).image (cellOf N) ∩ S).card:ℝ) ≤ V X := by
  have hlam := hf.pos
  obtain ⟨hi,sp⟩ := hf.spot
  have hhi := sp.hi_pos
  obtain ⟨p,hp⟩ := exists_pow_lt_of_lt_one hlam (show (1/2:ℝ) < 1 by norm_num)
  have hΓ : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨A,hA,small⟩ := visited_in
    (A₀ := (4*(∫ x in (0:ℝ)..1, g x ^ 2)+4)/lam) (by positivity)
  let F := √((2:ℝ)^p)*(hi+2)^(1/8:ℝ)
  have hF : 0 < F := by unfold F; positivity
  refine ⟨2*(A+1)*(F+1),2*2^p,by positivity,by positivity,?_⟩
  intro n T hT hn G hG N hN S μ hμ valid count
  have ht : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  obtain ⟨d,J,hd,hJ,hj⟩ := upper_scales hT hn
  have hs : Scales n T d J := ⟨hn,hd,fun j h => (hj j h).1,fun j h => (hj j h).2.1⟩
  have hTd : T ≤ 2^d := by
    have h := (hj 0 (Nat.zero_le _)).2.2
    rw [Nat.add_zero,pow_zero,sqrt_one,div_one,sqrt_le_left ht.le,hn] at h
    have h1 : T*width d ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ (show 0 < T^2 by positivity)
      linarith
    have h2 := width_mul d
    push_cast at h2
    exact le_of_mul_le_mul_right (by linarith) (width_pos d)
  have depth : N+p ≤ d+J := by
    by_contra! h
    have hw : width (N+p)*2^p = width N := by
      unfold width; rw [pow_add,mul_assoc,← mul_pow]; norm_num
    rw [← hw,← mul_assoc] at hN
    have := le_of_mul_le_mul_right hN (by positivity : (0:ℝ) < 2^p)
    exact (mul_lt_mul_of_pos_left (width_anti h) hn0).not_ge (hJ.trans this)
  let ρ := min 1 ((hi+2)*μ)
  have hc : ((timeCells f N p S).card:ℝ) ≤ ρ*2^(N+p) := by
    obtain ⟨h1,h2⟩ := le_min_iff.mp (timeCells_card hf sp N p valid)
    unfold ρ
    rw [min_mul_of_nonneg _ _ (by positivity),one_mul]
    refine le_min h1 (h2.trans ?_)
    rw [pow_add]
    exact (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ (hi+2)*2^p)).trans_eq
      (by ring)
  obtain ⟨Δ,hΔ,h0,int,mean,all⟩ := grid_cheap_all hf.toDens (by linarith) hn hG
  obtain ⟨V,hV,nn,bound,vis⟩ := small n T d J (by linarith) hTd hs hf (fun X => Δ X/lam)
    (hΔ.div_const _) (fun X => div_nonneg (h0 X) hlam.le) (int.div_const _)
    (by rw [integral_div,div_mul_eq_mul_div]; gcongr) (N+p) depth _ ρ
    (by unfold ρ; positivity) (min_le_left _ _) hc
  refine ⟨fun X => 2*V X,hV.const_mul 2,fun X => mul_nonneg (by norm_num) (nn X),?_,?_⟩
  · rw [integral_const_mul]
    have hg : 0 ≤ 1+log n := by linarith [log_natCast_nonneg n]
    have scale : √T*√((2:ℝ)^(N+p))*ρ^(1/8:ℝ) ≤ F*(√T*√((2:ℝ)^N)*μ^(1/8:ℝ)) := by
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by unfold ρ; positivity)
        (show ρ ≤ (hi+2)*μ from min_le_right _ _) (by norm_num : (0:ℝ) ≤ 1/8))
        (by positivity : 0 ≤ √T*√((2:ℝ)^(N+p)))).trans_eq ?_
      rw [pow_add,sqrt_mul (by positivity),Real.mul_rpow (by positivity) hμ.le]
      unfold F
      ring
    unfold sparseBudget
    rw [mul_assoc 2, mul_assoc 2, mul_assoc (A+1)]
    refine mul_le_mul_of_nonneg_left (bound.trans ?_) (by norm_num)
    refine mul_le_mul (by linarith) ?_ (by unfold ρ; positivity) (by positivity)
    linarith only [scale,mul_nonneg hF.le hg,
      show 0 ≤ √T*√((2:ℝ)^N)*μ^(1/8:ℝ) by positivity]
  · filter_upwards [vis,hf.reg n] with X hv reg P fit
    obtain ⟨B,hB,cheap⟩ := all X
    have loss := (mul_le_mul_of_nonneg_left (gridFit_lossOf hf.cont fit hB) hn0.le).trans cheap
    obtain ⟨v,energy,knots⟩ := pos_knots hf reg.mem ht hn fit.1 (h0 X) loss
    have h := visited_time (N := N) (p := p) hf (fun _ hx => posKnots_mem fit.1 hx) hp.le S
    refine (Nat.cast_le.mpr h).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (hv v energy _ knots) (by norm_num)

end OracleCount.GridH1
