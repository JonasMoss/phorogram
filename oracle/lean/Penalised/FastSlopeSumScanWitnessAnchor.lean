module
public import Penalised.FastSlopeSumRunKeep
public import Penalised.FastOuterNoise
import Mathlib.Tactic

/-! Reuse the retained long-interval bound for both exterior anchors.
See oracle/notes/rare-exterior.md, Tilted fits on an interior window. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanWitnessAnchor
open Real Set Filter Topology ScanSampleRate MarkedPieces SlopeSumBounds
  SlopeSumRunKeep ScanPower ScanObserved ShapeLinear

variable {n : ℕ} {X : Fin n → ℝ} {f g F : ℝ → ℝ}
  {b U y M T C h β L R s t p q σ : ℝ}
  {N : ℕ → ℕ} {A W V : ℕ → ℝ} {D S : Bins} {e : ℝ × ℝ} {d : ℝ}
  {I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)}

theorem residual_bound (ready : ShapeLinear.Ready n L h β)
    (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b)
    (hM : 0 ≤ M) (hβ : 0 < β) (hp : 0 ≤ p) (hq : q ≤ 1)
    (sm : ShapeSpacing.Smooth f F p q y b T M β)
    (hg : ∀ l r, p ≤ l → r ≤ q → h/L^6 ≤ r-l → score (densLaw f) (Ico l r) X ^ 2 ≤ C*log L)
    (hor : σ*F y = |F y|) (hσ : |σ| = 1)
    (h₁ : |s| ≤ R) (h₂ : |t| ≤ R) (hl : p ≤ y-R*h) (hr : y+R*h ≤ q)
    (hd : 1/L^6 ≤ t-s) :
    |deviation (observed X (f y) σ y h) (|F y|/√(f y)) L t -
      deviation (observed X (f y) σ y h) (|F y|/√(f y)) L s| ≤
      OuterTrend.coeff b U C R M β * √(log L) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) ready.size
  have hh := ready.pos
  have hL := zero_lt_one.trans_le ready.level
  have hv := hb.trans_le sm.pos
  have hlog := zero_lt_one.trans_le ready.large
  have hR := (abs_nonneg _).trans h₁
  have h₁' : |y+h*s-y| ≤ R*h := by
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hh,mul_comm]
    exact mul_le_mul_of_nonneg_right h₁ hh.le
  have h₂' : |y+h*t-y| ≤ R*h := by
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hh,mul_comm]
    exact mul_le_mul_of_nonneg_right h₂ hh.le
  have hl' : p ≤ y+h*s := by linarith only [hl,(abs_le.mp h₁').1]
  have hr' : y+h*t ≤ q := by linarith only [hr,(abs_le.mp h₂').2]
  have hd' : h/L^6 ≤ y+h*t-(y+h*s) := by
    simpa only [mul_one_div,mul_sub,add_sub_add_left_eq_sub] using mul_le_mul_of_nonneg_left hd hh.le
  have he := sub_pos.mp ((by positivity : 0 < h/L^6).trans_le hd')
  have hw : y+h*t-(y+h*s) ≤ 2*R*h := by
    linarith only [(abs_le.mp h₁').1,(abs_le.mp h₂').2]
  have ha := ShapeLinear.residual ready hf hs hb (hp.trans hl') he (hr'.trans hq) hR hw
    (ShapeLinear.taylor hf.cont.continuousOn sm.deriv sm.holder sm.base hM hβ hh
      h₁' h₂' hl' hr') (hg _ _ hl' hr' hd')
  have hu : (y+h*t-(y+h*s))/(h*f y) ≤ 2*R/b := by
    rw [div_mul_eq_div_div]
    exact div_le_div₀ (by positivity) ((div_le_iff₀ hh).mpr hw) hb sm.pos
  have hcoef : 0 ≤ errorCoeff U C R (M*R^(1+β)) :=
    nonneg_of_mul_nonneg_left ((mul_nonneg (mul_nonneg hn.le (sub_nonneg.mpr he.le))
      (sq_nonneg _)).trans ha) hlog
  apply le_of_sq_le_sq _ (by unfold OuterTrend.coeff; positivity)
  rw [sq_abs,OuterTrend.increment_sq hn hh hv ready.cube hor hσ he rfl rfl,OuterTrend.coeff,mul_pow,
    sq_sqrt (by positivity),sq_sqrt hlog.le]
  exact (mul_le_mul ha hu (div_nonneg (sub_nonneg.mpr he.le) (by positivity)) (by positivity)).trans_eq
    (by ring)

/-- Both signs of the exterior coordinate are allowed. The only width
floor used here is the empirical long-interval floor. -/
theorem exterior (ready : ShapeLinear.Ready n L h β)
    (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b)
    (hM : 0 ≤ M) (hβ : 0 < β) (hp : 0 ≤ p) (hq : q ≤ 1)
    (sm : ShapeSpacing.Smooth f F p q y b T M β)
    (hg : ∀ l r, p ≤ l → r ≤ q → h/L^6 ≤ r-l → score (densLaw f) (Ico l r) X ^ 2 ≤ C*log L)
    (hor : σ*F y = |F y|) (hσ : |σ| = 1) (hl : p ≤ y-R*h) (hr : y+R*h ≤ q)
    (hd : 1/L^6 ≤ |t|) (ht : |t| ≤ R) :
    |deviation (observed X (f y) σ y h) (|F y|/√(f y)) L t| ≤
      OuterTrend.coeff b U C R M β * √(log L) := by
  have h₀ : |(0:ℝ)| ≤ R := (abs_zero.le.trans (abs_nonneg _)).trans ht
  have he : deviation (observed X (f y) σ y h) (|F y|/√(f y)) L 0 = 0 := by
    simp [deviation,observed]
  rcases le_total 0 t with hx | hx
  · rw [abs_of_nonneg hx] at hd
    have hres := residual_bound ready hf hs hb hM hβ hp hq sm hg hor hσ
      h₀ ht hl hr (by rwa [sub_zero])
    rwa [he,sub_zero] at hres
  rw [abs_of_nonpos hx] at hd
  have hres := residual_bound ready hf hs hb hM hβ hp hq sm hg hor hσ
    ht h₀ hl hr (by rwa [zero_sub])
  rwa [he,zero_sub,abs_neg] at hres

theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S b U)
    (he : e ∈ S) (hR : 0 < R) (hd : 0 < d) (O : Observed f S b U N A W V I) :
    ∃ H > (0:ℝ), ∀ᶠ i in atTop, ∀ x, e.1 < x → x+tileWidth (W i) (V i) < e.2 →
      ∀ y, x ≤ y-R*W i → y+R*W i ≤ x+tileWidth (W i) (V i) →
      ∀ X ∈ I i x, ∀ σ, |σ| = 1 → σ*deriv f y = |deriv f y| →
      ∀ t, d ≤ |t| → |t| ≤ R →
      |deviation (observed X (ext f y) σ y (W i)) (|deriv f y|/√(ext f y)) (V i) t| ≤
        H*√(log (V i)) := by
  obtain ⟨F,s,T,M,β,_,_,hM,hβ,Q⟩ := P.slope _ he
  obtain ⟨_,mod⟩ := model hf P
  obtain ⟨C,_,B,_,hobs⟩ := O
  have htop := (tendsto_pow_atTop (α := ℝ) (by decide : 6 ≠ 0)).comp reg.level
  refine ⟨OuterTrend.coeff b U C R M β+1,by unfold OuterTrend.coeff;positivity,?_⟩
  filter_upwards [hobs,ShapeLinear.eventually_ready reg hβ,
    htop.inv_tendsto_atTop.eventually (gt_mem_nhds hd)]
    with i hobs' ready hi x hl hr y hy hy' X hX σ hσ hor t ht ht'
  have hnoise := (hobs' x ⟨e,he,hl,hr⟩ X hX).long
  have hpos := mul_pos hR ready.pos
  have hin : y ∈ Icc x (x+tileWidth (W i) (V i)) :=
    ⟨hy.trans (sub_le_self _ hpos.le),(le_add_of_nonneg_right hpos.le).trans hy'⟩
  have hsub := Icc_subset_Icc hl.le hr.le
  have hF := (Q.deriv y (Icc_subset_Ioo hl hr hin)).deriv
  have sm : ShapeSpacing.Smooth (ext f) F x (x+tileWidth (W i) (V i)) y b T M β :=
    ⟨hin,Q.lower _ (hsub hin),Q.slope _ (hsub hin),
      fun a ha z hz => Q.lip a (hsub ha) z (hsub hz),
      fun a ha => Q.ext_deriv a (Ioo_subset_Ioo hl.le hr.le ha),
      fun a ha => Q.holder a (hsub (Ioo_subset_Icc_self ha)) _ (hsub hin)⟩
  have hsmall : 1/(V i)^6 ≤ d := by rw [one_div]; exact hi.le
  rw [hF] at hor ⊢
  exact (exterior ready mod.dens mod.slopes P.pos hM hβ (Q.left.trans hl.le)
    (hr.le.trans Q.right) sm hnoise hor hσ hy hy' (hsmall.trans ht) ht').trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sqrt_nonneg _))

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanWitnessAnchor
