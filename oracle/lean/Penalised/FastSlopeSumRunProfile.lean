module
public import Penalised.FastSlopeSumRunEvent
public import Penalised.FastShapeBalance
import Mathlib.Tactic

/-! Uniform local score estimates for the two long anchors and a possible
short bin between them. See oracle/notes/rare-exterior.md, A proxy for all
exterior choices, and oracle/notes/response-profile.md, Count tests and the
all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumRunProfile
open Real Set Filter Topology ScanSampleRate MarkedPieces SlopeSumBounds SlopeSumLongScan

variable {n : ℕ} {Y : Fin n → ℝ} {f F : ℝ → ℝ} {D S : Bins} {d : ℝ × ℝ}
  {l U s T M β J B c R α w h L x z p u C C' a b : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}

/-- Simultaneous estimates with a common center z. Both inequalities
apply at the cutoff, which allows comparison with exactly equal bins. -/
structure Profile (f : ℝ → ℝ) (Y : Fin n → ℝ) (α w h L p x z R u C : ℝ) : Prop where
  long : ∀ a b, x ≤ a → b ≤ x+tileWidth h L → w ≤ b-a →
    |a-z| ≤ 4*R*h → |b-z| ≤ 4*R*h → h/L^6 ≤ b-a →
    ShapeBalance.Accurate Y α p (ext f z) u L z h (C*√(L*log L)) a b
  tiny : ∀ a b, x ≤ a → b ≤ x+tileWidth h L → w ≤ b-a →
    |a-z| ≤ 4*R*h → |b-z| ≤ 4*R*h → b-a ≤ h/L^6 →
    ShapeMerge.cost α p (ext f z) Y a b ≤ p+C*√(L*log L)

theorem Profile.mono (H : Profile f Y α w h L p x z R u C) (hc : C ≤ C') :
    Profile f Y α w h L p x z R u C' := by
  have he := mul_le_mul_of_nonneg_right hc (sqrt_nonneg (L*log L))
  exact ⟨fun a b ha hb hw h₁ h₂ hd => (H.long a b ha hb hw h₁ h₂ hd).trans he,
    fun a b ha hb hw h₁ h₂ hd => (H.tiny a b ha hb hw h₁ h₂ hd).trans
      (add_le_add le_rfl he)⟩

/-- Restrict the estimates to a common span before moving its cut. -/
theorem Profile.estimates (H : Profile f Y α w h L p x z R u C) (hw : 0 < w)
    (ha : x ≤ a) (hb : b ≤ x+tileWidth h L) (h₁ : |a-z| ≤ 4*R*h) (h₂ : |b-z| ≤ 4*R*h) :
    ShapeBlock.Estimates Y α p (ext f z) a b z u h w L (C*√(L*log L)) := by
  have near (t) (ht : t ∈ Icc a b) : |t-z| ≤ 4*R*h := by
    rw [abs_le]
    exact ⟨(abs_le.mp h₁).1.trans (sub_le_sub ht.1 le_rfl),
      (sub_le_sub ht.2 le_rfl).trans (abs_le.mp h₂).2⟩
  constructor
  · intro i j hi hj he hd
    have hij := (sub_pos.mp (hw.trans_le he)).le
    exact H.long i j (ha.trans hi) (hj.trans hb) he (near i ⟨hi,hij.trans hj⟩)
      (near j ⟨hi.trans hij,hj⟩) hd
  intro i j hi hj he hd
  have hij := (sub_pos.mp (hw.trans_le he)).le
  exact H.tiny i j (ha.trans hi) (hj.trans hb) he (near i ⟨hi,hij.trans hj⟩)
    (near j ⟨hi.trans hij,hj⟩) hd

private theorem tiny (hf : H1Density f) (hs : Slopes (ext f) l U) (hl : 0 < l)
    (Q : RawSmooth.Piece f F d.1 d.2 l U s T M β) (hT : 0 ≤ T) (hR : 0 < R)
    (ha : 0 ≤ α) (hc : 0 ≤ c) (hc' : c*log L ≤ L) (hC : c+6 ≤ C)
    (hr : ShapeResidual.Ready n w J α l (T*(4*R)) h L) (hw : 0 < w) (hlog : 1 ≤ log L)
    (hx : d.1 ≤ x) (hy : x+tileWidth h L ≤ d.2)
    (hY : ShapeHeight.Heights (ext f) Y w l U J)
    (hpairs : ShapeLocalPair.Good (densLaw (ext f)) Y w (h*L^3) x (x+tileWidth h L)
      (L+c*log L)) (hp : p ∈ Icc L (2*L)) (hz : z ∈ Icc d.1 d.2)
    (ha' : x ≤ a) (hb' : b ≤ x+tileWidth h L) (he : w ≤ b-a)
    (h₁ : |a-z| ≤ 4*R*h) (h₂ : |b-z| ≤ 4*R*h) (hd : b-a ≤ h/L^6) :
    ShapeMerge.cost α p (ext f z) Y a b ≤ p+C*√(L*log L) := by
  have hL : 1 ≤ L := by linarith only [hr.level]
  have hh := hr.pos
  have hlen := hd.trans ((div_le_self hh.le (one_le_pow₀ hL)).trans
    (le_mul_of_one_le_right hh.le (one_le_pow₀ hL : 1 ≤ L^3)))
  have hscore := hpairs.2 a b ha' hb' he hlen
  have hleft := hx.trans ha'
  have hright := hb'.trans hy
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope (prim (ext f)) (ext f)
    (sub_pos.mp (hw.trans_le he)) (prim_cont Q.cont).continuousOn
    fun t _ => prim_deriv Q.cont t
  have ht₀ : |t-z| ≤ 4*R*h := by
    rw [abs_le]
    constructor <;> linarith only [ht.1,ht.2,(abs_le.mp h₁).1,(abs_le.mp h₂).2]
  have hmean : |ShapeResidual.avg (ext f) a b-ext f z| ≤ T*(4*R)*h := by
    rw [ShapeResidual.avg,← ht',mul_assoc]
    exact (Q.lip t (Icc_subset_Icc hleft hright (Ioo_subset_Icc_self ht)) z hz).trans
      (mul_le_mul_of_nonneg_left ht₀ hT)
  have hcost := ShapeResidual.tiny hr ha hl hw hY hf.dens hs (Q.left.trans hleft)
    (hright.trans Q.right) he ((half_le_self hl.le).trans (Q.lower z hz))
    (by positivity) hmean ⟨zero_le_one.trans (hL.trans hp.1),hp.2⟩
    (by linarith only [hscore,hc']) hd
  have hsqrt := one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hL hlog)
  have h₃ : log L ≤ √(L*log L) := by
    have ht := zero_le_one.trans hlog
    have hu := zero_lt_one.trans_le hL
    rw [le_sqrt ht (by positivity),sq]
    exact mul_le_mul_of_nonneg_right (log_le_self hu.le) ht
  linarith only [hcost,hscore,hp.1,hsqrt,mul_le_mul_of_nonneg_left h₃ hc,
    mul_le_mul_of_nonneg_right hC (sqrt_nonneg (L*log L))]

/-- On a closed slope use its continuous derivative extension. This version
also handles centers at the endpoints of the piece. -/
theorem piece (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S l U)
    (ha : 0 ≤ α) (Q : RawSmooth.Piece f F d.1 d.2 l U s T M β)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β) (hR : 0 < R) (hJ : 0 ≤ J)
    (hB : 0 ≤ B) (hc : 0 ≤ c) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ x, d.1 ≤ x → x+tileWidth (W i) (V i) ≤ d.2 →
      ∀ Y : Fin (N i) → ℝ, ShapeHeight.Heights (ext f) Y (A i) l U J →
      Noise f Y x (W i) (V i) B →
      ShapeLocalPair.Good (densLaw (ext f)) Y (A i) (W i*(V i)^3)
        x (x+tileWidth (W i) (V i)) (V i+c*log (V i)) →
      ∀ p ∈ Icc (V i) (2*V i), ∀ z ∈ Icc x (x+tileWidth (W i) (V i)),
      s/√U ≤ |F z|/√(ext f z) ∧
      Profile f Y α (A i) (W i) (V i) p x z R (|F z|/√(ext f z)) C := by
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  have hl := P.pos
  have hu := hl.trans_le hm.ordered
  let K := ShapeTrend.coeff l U B (4*R) (M*(4*R)^(1+β)) T
  have hK : 0 < K := ShapeTrend.coeff_pos hl hu.le hB (by positivity) _ _
  let C := K+c+6
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [reg.pos_w,ShapeTrend.uniform reg hβ hl hJ ha hM U B (4*R) T,
    ShapeResidual.eventually_ready reg hl hJ (T*(4*R)) α,
    SlopeSumRunScale.small_log reg.level c zero_lt_one,
    (tendsto_log_atTop.comp reg.level).eventually (eventually_ge_atTop 1)]
    with i hw htrend hr hsmall hlog x hx hy Y hY hn hpairs p hp z hz
  have hz' := Icc_subset_Icc hx hy hz
  have hv := hl.trans_le (Q.lower z hz')
  refine ⟨div_le_div₀ (abs_nonneg _) (Q.steep z hz') (sqrt_pos_of_pos hv)
    (sqrt_le_sqrt (Q.upper z hz')),?_,?_⟩
  · intro a b ha' hb' he h₁ h₂ hd
    have hl' := hx.trans ha'
    have hr' := hb'.trans hy
    have hest := htrend hm.dens hm.slopes hY ⟨by linarith only [hr.level,hp.1],hp.2⟩
      (Q.left.trans hl') (hr'.trans Q.right) he h₁ h₂ hl' hr' hz' (Q.lower _ hz')
      (Q.slope _ hz') Q.ext_deriv (fun t ht => Q.holder t (Ioo_subset_Icc_self ht) z hz')
      (hn a b ha' hb' hd)
    rw [ShapeBalance.Accurate,div_pow,sq_abs,sq_sqrt hv.le]
    exact hest.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith : K ≤ C) (sqrt_nonneg _))
  intro a b ha' hb' he h₁ h₂ hd
  exact tiny hf hm.slopes hl Q hT hR ha hc (by simpa using hsmall)
    (by unfold C; linarith) hr hw hlog hx hy hY hpairs hp hz' ha' hb' he h₁ h₂ hd

/-- One strictly positive slope floor and one error coefficient work for
all interior tiles, all prices in the stated range and all tile centers. -/
theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S l U)
    (hs : S.Nonempty) (ha : 0 ≤ α) (hR : 0 < R) (hJ : 0 ≤ J) (hB : 0 ≤ B) (hc : 0 ≤ c) :
    ∃ a₀ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ d ∈ S,
      ∀ x, d.1 < x → x+tileWidth (W i) (V i) < d.2 →
      ∀ Y : Fin (N i) → ℝ, ShapeHeight.Heights (ext f) Y (A i) l U J →
      Noise f Y x (W i) (V i) B →
      ShapeLocalPair.Good (densLaw (ext f)) Y (A i) (W i*(V i)^3)
        x (x+tileWidth (W i) (V i)) (V i+c*log (V i)) →
      ∀ p ∈ Icc (V i) (2*V i), ∀ z ∈ Icc x (x+tileWidth (W i) (V i)),
      a₀ ≤ |deriv f z|/√(ext f z) ∧
      Profile f Y α (A i) (W i) (V i) p x z R (|deriv f z|/√(ext f z)) C := by
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  have hu := P.pos.trans_le hm.ordered
  choose! F s T M β h₁ h₂ h₃ h₄ Q using P.slope
  choose! C hC hprofile using fun d hd => piece (d := d) reg hf P ha (Q d hd)
    (h₂ d hd) (h₃ d hd) (h₄ d hd) hR hJ hB hc
  obtain ⟨d₀,hd₀,hmin⟩ := S.exists_min_image s hs
  obtain ⟨d₁,hd₁,hmax⟩ := S.exists_max_image C hs
  refine ⟨s d₀/√U,div_pos (h₁ d₀ hd₀) (sqrt_pos_of_pos hu),C d₁,hC d₁ hd₁,?_⟩
  filter_upwards [(eventually_all_finset S).mpr hprofile] with i hi d hd x hx hy Y hY hn
    hpairs p hp z hz
  have hdz : z ∈ Ioo d.1 d.2 := ⟨hx.trans_le hz.1,hz.2.trans_lt hy⟩
  rw [((Q d hd).deriv z hdz).deriv]
  obtain ⟨hl,ht⟩ := hi d hd x hx.le hy.le Y hY hn hpairs p hp z hz
  exact ⟨(div_le_div_of_nonneg_right (hmin d hd) (sqrt_nonneg _)).trans hl,
    ht.mono (hmax d hd)⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumRunProfile
