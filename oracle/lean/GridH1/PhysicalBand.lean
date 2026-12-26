module
public import GridH1.RunDepth
public import GridH1.RunRatio

/-! A band estimate stated in physical widths alone. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridMiddle GridFine

variable {f g : ℝ → ℝ} {lam M A B a lo hi d : ℝ} {O : Set ℝ}

set_option maxHeartbeats 900000 in
theorem physical_band (hf : PosDens f g lam) (whole : Spot f lam M 0 1)
    (spot : Spot f lo hi A B) (hA : 0 < A) (hB : B < 1)
    (calm : OracleCount.Calm g a A B O) (hd : 0 < d)
    {δ ε : ℝ} (hδ : 0 < δ) (he : 0 < ε) :
    ∃ J Z τ L b : ℝ, 0 < J ∧ 2 ≤ Z ∧ 0 < τ ∧ 4 ≤ L ∧ 0 < b ∧
    ∀ᶠ n : ℕ in atTop, ∀ (G : ℕ) (T H w r v : ℝ),
      2 ≤ T → (n:ℝ) = T^3 → 2*T ≤ G → (n:ℝ)^(3/4:ℝ) ≤ G → G ≤ n^2 →
      Z ≤ H → (n:ℝ)^2 ≤ H^5*G → 16*M*((n:ℝ)/G) ≤ H →
      0 < w → w < τ → T*w ≤ b → 1+log n ≤ τ*√(T/w) →
      2*L ≤ G*(lam*w) → 2*L*H^2 ≤ n*(lam*w) →
      (∀ k R, width k ≤ J*w → 0 < R → n*(lam*w) ≤ 2*L*R^2 →
        BandGeometry n G k a (M+1) r v (d*w) w R) →
      (iidLaw (densLaw f) n).real
        {X | ¬ BandBound f A B O X G (M+1) r v w H (δ*(H*G/T))} ≤ ε := by
  obtain ⟨η,C,K,R₀,ep,cp,kp,rp,band⟩ := grid_band_two_radius hf whole spot hA hB calm hd hδ he
  let c := ⌈4*M⌉₊
  let ρ := η/(4*(2*c+1:ℝ))
  have hp : 0 < ρ := by unfold ρ; positivity
  obtain ⟨J,Z,τ,jp,zp,tp,est⟩ := band ρ hp
  obtain ⟨j,large,b,bp,budget⟩ := run_ratio ep (zero_lt_one.trans_le cp) kp c
  let L := (2:ℝ)^j
  refine ⟨J,max 2 (max Z R₀),min τ 1,L,min b 1,jp,le_max_left _ _,by positivity,
    large,by positivity,?_⟩
  filter_upwards [est] with n bound G T H w r v ht hn hg gl up hh h5 rate wp wu cap lg mesh rad geom
  obtain ⟨h2,hz,rh⟩ := (max_le_iff.mp hh).imp_right max_le_iff.mp
  obtain ⟨small,w1⟩ := lt_min_iff.mp wu
  obtain ⟨tb,t1⟩ := le_min_iff.mp cap
  have gp : 0 < G := by exact_mod_cast (show (0:ℝ) < G by linarith)
  have t : 0 < T := by linarith
  have mp := (hf.fpos 0).le.trans (whole.upper 0 ⟨le_rfl,zero_le_one⟩)
  have few : (2*(c:ℝ)+1)*(2*ρ) ≤ η/2 := by
    unfold ρ
    field_simp
    linarith
  have lg' := lg.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sqrt_nonneg _))
  rw [one_mul] at lg'
  obtain ⟨N,D,Q,R,s,span,sq⟩ := choose_run_scales hf.pos hf.lam_le_one mp
    (show 4*M ≤ c from Nat.le_ceil _) ep rp rh t gp wp w1.le t1 rfl large mesh rad lg' few
    (C := C) (K := K) (fun N low => budget T N t
      ((mul_le_mul_of_nonneg_left
        (low.trans (mul_le_of_le_one_left wp.le hf.lam_le_one)) t.le).trans tb))
  have hr := hz.trans s.le
  have nw : Z ≤ n*w := by
    have l : 4 ≤ L := large
    have sq' : H ≤ 2*L*H^2 := le_trans (by nlinarith : H ≤ H^2)
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
    exact hz.trans (sq'.trans (rad.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left wp.le hf.lam_le_one) (Nat.cast_nonneg n))))
  refine bound G N j D Q c T H R w _ L _ r v ht hn hg gl up h2 h5 rate s small
    (by positivity) ?_ ?_ nw span hr (fun k hk => geom k R hk (zp.trans_le hr) sq)
  · rw [sq_sqrt (by positivity),div_mul_cancel₀ _ wp.ne']
  · exact lg.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sqrt_nonneg _))

end OracleCount.GridH1
