module
public import Penalised.FastSlopeSumRunProfile
public import Penalised.FastSlopeSumRunHalf
public import Penalised.FastSlopeSumRunCompare
import Mathlib.Tactic

/-! Uniform widths of all long bins even when the tilted trial contains shorts. See oracle/notes/response-profile.md, Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumRunSpacing
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumBounds SlopeSumMarked SlopeSumTrial SlopeSumOffer ShapeResidual SlopeSumRunScale SlopeSumRunCost SlopeSumRunMerge SlopeSumRuns SlopeSumRunIsolation SlopeSumTileBound SlopeSumLongScan SlopeSumRunEvent
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A Z : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

variable {ν : Measure (Fin n → ℝ)} {H : (ℝ × ℝ) → ℝ} {δ : ℝ}

variable {E : Set (Fin n → ℝ)} {I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)}
  {Λ : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins} {ε : ℝ}
variable {Z₀ : ℝ}

theorem close (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S l U)
    (ha : 0 ≤ α) (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop)
    (hd : d ∈ S) (hK : 0 ≤ K) (hZ : 0 ≤ Z₀) (hb : 0 ≤ b)
    (hδ : 0 < δ) (hε : 0 < ε) (R T c : ℝ) :
    ∀ᶠ i in atTop, ∀ x, d.1 < x → x+tileWidth (W i) (V i) < d.2 →
      ∀ Y : Fin (N i) → ℝ, Evidence f Y l U (A i) (W i) (V i) x Z₀ b →
      SlopeSumRunEvent.Geometry f Y α γ (A i) (W i) (V i) K x δ R T c →
      ∀ q ∈ Icc 0 (c*log (V i)), ∀ v, |v| ≤ 1 → ∀ B,
      Trial (A i) x (x+tileWidth (W i) (V i)) 1
        (marked α (Z i) Y (reward γ f (W i) (V i) K v q Y)) B →
      ∀ e ∈ B, W i/(V i)^6 < e.2-e.1 →
        |(e.2-e.1)/(W i) - PressureIntegral.radius f e.1| < ε := by
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  obtain ⟨F,s,J,M,β,hs,hJ,hM,hβ,Q⟩ := P.slope d hd
  have hl := P.pos
  have hu := hl.trans_le hm.ordered
  obtain ⟨m,hm',η,hη,test⟩ := ShapeCubic.uniform
    (SlopeBlockSlope.radius_pos hu (abs_pos.mpr hs.ne')) hε
  let R₀ := max 1 R
  let G := ((2*m:ℕ):ℝ)*R₀
  have hG : 0 < G := by
    have : 0 < m := by omega
    unfold G R₀
    positivity
  obtain ⟨C,hC,hest⟩ := SlopeSumRunProfile.piece (d := d) reg hf P ha Q hJ hM hβ hG
    (ShapeHeight.coeff_pos hl hu 80).le hZ hb
  have hz := (hp.sub_const 1).abs
  rw [sub_self,abs_zero] at hz
  have hlim := (eventually_all_finset (Finset.range (2*m+1))).mpr fun j _ =>
    (((SlopeSumRunCompare.limit reg.level j (J^2/l) G C K c (1/l^α)).eventually
      (gt_mem_nhds hη)).and (ShapeSpacing.widths reg j hδ))
  filter_upwards [reg.pos,reg.pos_w,reg.level.eventually (eventually_ge_atTop 1),
    SlopeSumKeep.prices reg.level hp ho,
    ((tendsto_pow_atTop (α := ℝ) (by decide : 4 ≠ 0)).comp reg.level).eventually
      (eventually_ge_atTop G),hz.eventually (gt_mem_nhds hη),hlim,hest] with
    i hh hw hL hpr hlen hz' him hprof x hx hy Y hY hg q hq v hv' B ht e he hlong
  have hp' := zero_lt_one.trans_le hL
  have hg' := hg.2 _ hpr q hq v hv' B ht
  have hsize : ((2*m:ℕ):ℝ)*(R₀*W i) ≤ x+tileWidth (W i) (V i)-x := by
    rw [add_sub_cancel_left,tileWidth,mul_comm (W i),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hlen hh.le
  obtain ⟨u,r,D,h₁,h₂,hur,hd',hD,hcard,hmem,hsize'⟩ :=
    SlopeSumChain.bounded ht.feasible.1 he (by omega : 1 ≤ 2*m) hh (le_max_left 1 R)
      (fun j hj => (hg'.1 j hj).le.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hh.le))
      hsize
  let a := e.1
  obtain ⟨hlo,hlr,hhi⟩ := hD.proper _ hmem
  have hloc : a ∈ Icc x (x+tileWidth (W i) (V i)) := ⟨h₁.trans hlo,hlr.le.trans (hhi.trans h₂)⟩
  have hax : a ∈ Ioo d.1 d.2 := ⟨hx.trans_le hloc.1,hloc.2.trans_lt hy⟩
  have hax' := Ioo_subset_Icc_self hax
  have hv := hl.trans_le (Q.lower _ hax')
  have hF := hs.trans_le (Q.steep _ hax')
  have hF' := abs_pos.mp hF
  let u₀ := |F a| / √(ext f a)
  have hu2 : u₀^2 = (F a)^2/ext f a := by unfold u₀;rw [div_pow,sq_abs,sq_sqrt hv.le]
  have hpow : u₀^2 ≤ J^2/l := by
    rw [hu2,← sq_abs (F a)]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hF.le (Q.slope a hax') 2) hl (Q.lower _ hax')
  have hcube : u₀^2*SlopeBlockSlope.radius (ext f a) (F a)^3 = 6 := by
    have h : SlopeBlockSlope.radius (ext f a) (F a)^3 = 6*ext f a/(F a)^2 :=
      PressureBase.cube (by positivity)
    rw [hu2,h]
    field_simp
  have hbound := (SlopeBlockSlope.bounds hl ⟨Q.lower a hax',Q.upper a hax'⟩ hs
    ⟨Q.steep a hax',Q.slope a hax'⟩).2
  let B' := D.filter fun e => δ*W i ≤ e.2-e.1
  have hsub : B' ⊆ D := Finset.filter_subset ..
  have hm₁ : m ≤ B'.card := SlopeSumRunHalf.half hD
    (fun j k r hj hk => hg'.2.1 j k r (hd' hj) (hd' hk)) hcard
  have hm₂ := (Finset.card_le_card hsub).trans_eq hcard
  have hs : (D \ B').card ≤ B'.card := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hshort (j : ℝ × ℝ) (hj : j ∈ D \ B') : j.2-j.1 ≤ W i/V i^6 := by
    obtain ⟨hjd,hne⟩ := Finset.mem_sdiff.mp hj
    exact (hg'.2.2 j.1 j.2 (hd' hjd) (lt_of_not_ge fun h =>
      hne (Finset.mem_filter.mpr ⟨hjd,h⟩))).1
  have hspan : r-u ≤ G*W i := by unfold G;rw [mul_assoc];exact hsize'
  have hlarge : δ*W i ≤ e.2-e.1 := le_of_not_gt fun h =>
    hlong.not_ge (hg'.2.2 _ _ he h).1
  have ha₀ : |u-a| ≤ 4*G*W i := by
    rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
    change -(u-e.1) ≤ _
    linarith only [hspan,hlo,hhi,hlr]
  have ha₁ : |r-a| ≤ 4*G*W i := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hlr.le.trans hhi))]
    change r-e.1 ≤ _
    linarith only [hspan,hlo,hhi,hlr]
  obtain ⟨he',hw',hcut⟩ := him B'.card (Finset.mem_range.mpr (by omega))
  have hest' := (hprof x hx.le hy.le Y hY.heights hY.long hY.pairs _ hpr _ hloc).2.estimates
    hw h₁ h₂ ha₀ ha₁
  have hk := add_nonneg hK (hq.1.trans hq.2)
  have hcomp := SlopeSumRunCompare.compare ht hk
    (fun j => (SlopeSumRunScale.mark hK hv' hq.1 γ f _ _ hp'.le Y j).trans
      (add_le_add le_rfl hq.2)) hd' hD hsub hv (hm'.trans hm₁) rfl hs hp' hh
    (by positivity) hpow
    (one_div_le_one_div_of_le (rpow_pos_of_pos hl α) (rpow_le_rpow hl.le (Q.lower a hax') ha))
    h₁ h₂ ((div_le_iff₀ hh).mpr hspan) hδ (hlarge.trans (sub_le_sub hhi hlo))
    hw' hcut (fun _ h => (Finset.mem_filter.mp h).2) hshort hest'
  change |(e.2-e.1)/(W i) - PressureIntegral.radius f a| < ε
  unfold PressureIntegral.radius
  rw [(Q.deriv a hax).deriv]
  exact test (by exact_mod_cast hm₁) hcomp (SlopeBlockSlope.radius_pos hv hF) hbound hcube
    hz'.le he'.le e (Finset.mem_filter.mpr ⟨hmem,hlarge⟩)

end OracleCount.Penalised.Extreme.Fast.SlopeSumRunSpacing
