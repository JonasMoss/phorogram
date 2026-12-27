module
public import Penalised.FastSlopeSumRunKeep
public import Penalised.FastSlopeSumOuterShift
import Mathlib.Tactic

/-! Variation of the realised long-bin tilt under local cut moves.
See oracle/notes/response-pressure.md, Two perturbations, and
oracle/notes/rare-exterior.md, Test for marks after accounting for the exterior. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumOuterTilt
open Real Set MeasureTheory Filter Topology MarkedPieces ScanSampleRate SlopeSumBounds
  SlopeSumLongScan SlopeSumOffer

variable {n : ℕ} {Y : Fin n → ℝ} {f g : ℝ → ℝ} {D S : Bins} {e d : ℝ × ℝ}
  {l U T m b P γ w h L x δ R K v q τ Z ε a r t u t' u' : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}

private theorem nonneg {y z : ℝ} (hg : 0 ≤ γ) (hy : 0 < y) (hz : 0 < z) :
    0 ≤ powerDev γ y z := by
  simpa using Bias.curvature hg hy hz (k := 0) (fun s hs =>
    rpow_nonneg ((lt_min hy hz).trans_le hs.1).le _)

private theorem minimum (H : MarkedCell.Model f g l U T) (hg : 0 ≤ γ)
    (he : Bias.Inside e) {y : ℝ} (hy : 0 < y) :
    Bias.gap f (Bias.phi γ) e ≤ ∫ s in e.1..e.2, powerDev γ (f s) y := by
  obtain ⟨z,hz,hz'⟩ := Bias.avg_attained H.dens.cont he
  have hpos := H.positive z (Icc_subset_Icc he.1 he.2.2 (Ioo_subset_Icc_self hz))
  unfold powerDev
  rw [Bias.decomposition H.dens.cont ((Bias.phi_cont hg).comp H.dens.cont) he,← hz']
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr he.2.1.le) (nonneg hg hpos hy))

/-- Test the larger loss against the other interval's population average.
The entire mismatch is controlled by integrals over the displaced endpoints. -/
theorem projection (H : MarkedCell.Model f g l U T) (hg : 0 ≤ γ) (hm : 0 < m)
    (hP : 0 < P) (hk : ∀ s ∈ Icc m b, s^(γ-1) ≤ P)
    (hF : ∀ s ∈ Icc (0:ℝ) 1, f s ∈ Icc m b)
    (he : Bias.Inside e) (hd : Bias.Inside d) (hr : d.2-d.1 ≤ R*h)
    (h₁ : |e.1-d.1| ≤ τ*h) (h₂ : |e.2-d.2| ≤ τ*h) (hh : 0 < h) (ht : τ ≤ 1) :
    Bias.gap f (Bias.phi γ) e - Bias.gap f (Bias.phi γ) d ≤
      2*P*(T*(R+1))^2*τ*h^3 := by
  obtain ⟨z,hz,hz'⟩ := Bias.avg_attained H.dens.cont hd
  have hz₀ := Icc_subset_Icc hd.1 hd.2.2 (Ioo_subset_Icc_self hz)
  let G (s : ℝ) := powerDev γ (f s) (f z)
  have hG : Continuous G := (((Bias.phi_cont hg).comp H.dens.cont).sub continuous_const).sub
    (continuous_const.mul (H.dens.cont.sub continuous_const))
  have hi (u v : ℝ) : IntervalIntegrable G volume u v := hG.intervalIntegrable _ _
  have hl : Bias.gap f (Bias.phi γ) e ≤ ∫ s in e.1..e.2, G s :=
    minimum H hg he (H.positive z hz₀)
  have hc : (∫ s in d.1..d.2, G s) = Bias.gap f (Bias.phi γ) d := by
    unfold G powerDev
    rw [hz']
    exact Bias.centered H.dens.cont ((Bias.phi_cont hg).comp H.dens.cont) hd _
  have hz₁ : d.1-h ≤ e.1 := by linarith only [(abs_le.mp h₁).1,mul_le_mul_of_nonneg_right ht hh.le]
  have hz₂ : e.2 ≤ d.2+h := by linarith only [(abs_le.mp h₂).2,mul_le_mul_of_nonneg_right ht hh.le]
  let I := Icc (max 0 (d.1-h)) (min 1 (d.2+h))
  have heI : Icc e.1 e.2 ⊆ I := Icc_subset_Icc (max_le he.1 hz₁) (le_min he.2.2 hz₂)
  have hdI : Icc d.1 d.2 ⊆ I :=
    Icc_subset_Icc (max_le hd.1 (sub_le_self _ hh.le)) (le_min hd.2.2 (le_add_of_nonneg_right hh.le))
  have key (u v) (hu : u ∈ I) (hv : v ∈ I) (hs : |v-u| ≤ τ*h) :
      (∫ s in u..v, G s) ≤ P*(T*((R+1)*h))^2*(τ*h) := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := P*(T*((R+1)*h))^2) ?_) (mul_le_mul_of_nonneg_left hs (by positivity))
    intro s hs'
    have hsI := uIcc_subset_Icc hu hv (uIoc_subset_uIcc hs')
    obtain ⟨⟨hs₀,hs₁⟩,hs₂,hs₃⟩ := And.intro (max_le_iff.mp hsI.1) (le_min_iff.mp hsI.2)
    have hs₄ : s ∈ Icc (0:ℝ) 1 := ⟨hs₀,hs₂⟩
    have hdist : |s-z| ≤ (R+1)*h := by
      rw [abs_le]
      constructor <;> linarith only [hs₁,hs₃,hr,hz.1,hz.2]
    have hdiff := (H.lip s hs₄ z hz₀).trans (mul_le_mul_of_nonneg_left hdist H.nn)
    rw [Real.norm_eq_abs,abs_of_nonneg (nonneg hg (H.positive _ hs₄) (H.positive _ hz₀))]
    exact (power_quadratic hg hm hk (hF s hs₄) (hF z hz₀)).trans
      (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hdiff.trans (le_abs_self _))) hP.le)
  have hleft := key _ _ (heI (left_mem_Icc.mpr he.2.1.le))
    (hdI (left_mem_Icc.mpr hd.2.1.le)) ((abs_sub_comm ..).trans_le h₁)
  have hright := key _ _ (hdI (right_mem_Icc.mpr hd.2.1.le))
    (heI (right_mem_Icc.mpr he.2.1.le)) h₂
  linarith only [hl,hc,hleft,hright,
    intervalIntegral.integral_add_adjacent_intervals (hi e.1 d.1) (hi d.1 d.2),
    intervalIntegral.integral_add_adjacent_intervals (hi e.1 d.2) (hi d.2 e.2)]

private theorem charge (hh : 0 < h) (hc : (n:ℝ)*h^3 = L) (hd : h/L^6 < e.2-e.1) :
    L*(PressureValue.charge γ f h L Y {e}/h) = (n:ℝ)*MarkedBase.cell γ (ext f) Y e := by
  rw [PressureValue.charge,powerLoss,longs,Finset.sum_filter,Finset.sum_singleton,
    ite_eq_left (not_le.mpr hd),← hc]
  unfold MarkedBase.cell
  field_simp

private theorem clip (hv : |v| ≤ 1) (he : h/L^6 < e.2-e.1) (hd : h/L^6 < d.2-d.1)
    (K q : ℝ) :
    |reward γ f h L K v q Y e - reward γ f h L K v q Y d| ≤
      |PressureValue.charge γ f h L Y {e}/h - PressureValue.charge γ f h L Y {d}/h| := by
  rw [reward,reward,fee,fee,ite_eq_right he.not_ge,ite_eq_right hd.not_ge,sub_zero,sub_zero,
    ← mul_sub,abs_mul,abs_neg]
  refine (mul_le_of_le_one_left (abs_nonneg _) hv).trans ?_
  unfold amount
  refine (abs_min_sub_min_le_max ..).trans (max_le (by simp) ?_)
  exact (abs_max_sub_max_le_max ..).trans (max_le (by simp) le_rfl)

/-- The interval remains in the tile and its score has the long-bin cutoff. -/
structure Member (x w h L R : ℝ) (e : ℝ × ℝ) : Prop where
  left : x ≤ e.1
  right : e.2 ≤ x+tileWidth h L
  width : w ≤ e.2-e.1
  long : h/L^6 < e.2-e.1
  bound : e.2-e.1 ≤ R*h

theorem Member.inside (H : Member x w h L R e) (hx : 0 ≤ x) (hy : x+tileWidth h L ≤ 1)
    (hw : 0 < w) : Bias.Inside e :=
  ⟨hx.trans H.left,sub_pos.mp (hw.trans_le H.width),H.right.trans hy⟩

/-- Each side of the projection estimate needs the noise of just one bin.
The bound is uniform in the clipping level and surcharge. -/
theorem variation (H : MarkedCell.Model (ext f) g l U T) (hg : 0 ≤ γ) (hZ : 0 ≤ Z)
    (R : ℝ) :
    ∃ C > (0:ℝ), ∃ E > (0:ℝ),
    ∀ {n : ℕ} {Y : Fin n → ℝ} {w h L x J τ : ℝ} {e d : ℝ × ℝ},
    2 ≤ n → 0 < w → 0 < h → 0 < L → 1 ≤ log L → (n:ℝ)*h^3 = L →
    0 ≤ x → x+tileWidth h L ≤ 1 → ShapeHeight.Heights (ext f) Y w l U J →
    Noise f Y x h L Z → Member x w h L R e → Member x w h L R d →
    0 ≤ τ → τ ≤ 1 → |e.1-d.1| ≤ τ*h → |e.2-d.2| ≤ τ*h →
    ∀ v, |v| ≤ 1 → ∀ K q, |reward γ f h L K v q Y e - reward γ f h L K v q Y d| ≤
      C*τ + E*log L/L := by
  obtain ⟨m,b,hm,h₁,hl,hu,hF⟩ := power_range H.dens.cont H.positive H.pos U
  obtain ⟨P,hP,hk⟩ := curvature_cap hm (h₁.1.trans h₁.2) γ
  have hb := zero_lt_one.trans_le h₁.2
  let C := 1+2*P*(T*(R+1))^2
  let E := P*b*Z+2*P*b*b
  refine ⟨C,by unfold C; positivity,E,by unfold E; positivity,?_⟩
  intro n Y w h L x J τ e d hn hw hh hL hlog hc hx hy hY hnoise he hd ht ht' hleft hright v hv K q
  have compare (u t : ℝ × ℝ) (hu' : Member x w h L R u) (ht'' : Member x w h L R t)
      (ha : |u.1-t.1| ≤ τ*h) (hr : |u.2-t.2| ≤ τ*h) :
      PressureValue.charge γ f h L Y {u}/h - PressureValue.charge γ f h L Y {t}/h ≤
        C*τ + E*log L/L := by
    have hu₀ := hu'.inside hx hy hw
    have ht₀ := ht''.inside hx hy hw
    have hp := projection H hg hm hP hk hF hu₀ ht₀ ht''.bound ha hr hh ht'
    have hbound : (n:ℝ)*(Bias.gap (ext f) (Bias.phi γ) u - Bias.gap (ext f) (Bias.phi γ) t)
        ≤ L*(C*τ) := by
      refine (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans ?_
      rw [← hc]
      unfold C
      linarith only [show 0 ≤ (n:ℝ)*h^3*τ by positivity]
    obtain ⟨z,hz,hz'⟩ := Bias.avg_attained H.dens.cont hu₀
    have hA : Bias.avg (ext f) u ∈ Icc m b := by
      rw [← hz']
      exact hF z (Icc_subset_Icc hu₀.1 hu₀.2.2 (Ioo_subset_Icc_self hz))
    have hy' := (hY _ _ hu₀.1 hu₀.2.2 hu'.width).2.2
    have hupper := SlopeSumLoss.noise H hg hm h₁ hP hk hu₀ hn hA
      (show sampleHeight Y u.1 u.2 ∈ Icc m b from ⟨hl.trans hy'.1,hy'.2.trans hu⟩)
    have hpos := (half_pos H.pos).trans_le (hY _ _ ht₀.1 ht₀.2.2 ht''.width).2.2.1
    have hmix : 0 < mixHeight (MarkedBase.mix γ n) (sampleHeight Y t.1 t.2) := by
      by_cases hγ : γ = 0
      · have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        rw [MarkedBase.mix,ite_eq_left hγ]
        exact (by positivity : 0 < 1/(n:ℝ)).trans_le (blend_floor hn hpos.le)
      simpa only [MarkedBase.mix,hγ,↓reduceIte,mixHeight,sub_zero,one_mul,add_zero] using hpos
    have hlo : Bias.gap (ext f) (Bias.phi γ) t ≤ MarkedBase.cell γ (ext f) Y t :=
      minimum H hg ht₀ hmix
    have hz : ShapePacking.square (densLaw (ext f)) Y u ≤ Z*log L :=
      hnoise _ _ hu'.left hu'.right hu'.long.le
    apply le_of_mul_le_mul_left _ hL
    rw [mul_sub,charge hh hc hu'.long,charge hh hc ht''.long,mul_add,mul_div_cancel₀ _ hL.ne']
    unfold E
    linarith only [hupper,hbound,mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ P*b),
      mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2*P*b*b)]
  exact (clip hv he.long hd.long K q).trans (abs_sub_le_iff.mpr
    ⟨compare e d he hd hleft hright,compare d e hd he ((abs_sub_comm ..).trans_le hleft)
      ((abs_sub_comm ..).trans_le hright)⟩)


/-- A pair of exterior anchors may be moved by up to τ h at their inner
endpoints. Neither the original nor the moved anchors need to touch. -/
def Moves (f : ℝ → ℝ) (Y : Fin n → ℝ) (γ h L x δ R τ ε : ℝ) : Prop :=
  ∀ a t u r t' u' : ℝ, x ≤ a → r ≤ x+tileWidth h L → t ≤ u →
    t-a ∈ Icc (δ*h) (R*h) → r-u ∈ Icc (δ*h) (R*h) →
    |t-t'| ≤ τ*h → |u-u'| ≤ τ*h →
    ∀ v, |v| ≤ 1 → ∀ K q,
      |(reward γ f h L K v q Y (a,t) + reward γ f h L K v q Y (u,r)) -
       (reward γ f h L K v q Y (a,t') + reward γ f h L K v q Y (u',r))| ≤ ε

/-- The modulus in the tilt estimate is independent of the tile, sample,
surcharge and clipping level. The height and noise conditions suffice. -/
theorem uniform (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hg : 0 ≤ γ) (hd : 0 < δ) (hZ : 0 ≤ Z) (R : ℝ)
    (he : 0 < ε) :
    ∃ τ > (0:ℝ), τ ≤ min 1 (δ/2) ∧ ∀ᶠ i in atTop, ∀ x,
      0 ≤ x → x+tileWidth (W i) (V i) ≤ 1 → ∀ Y : Fin (N i) → ℝ,
      ShapeHeight.Heights (ext f) Y (A i) l U (ShapeHeight.coeff l U 80) →
      Noise f Y x (W i) (V i) Z → Moves f Y γ (W i) (V i) x δ R τ ε := by
  obtain ⟨T,H⟩ := MarkedPieces.model hf P
  obtain ⟨C,hC,E,hE,hvar⟩ := variation H hg hZ (R+1)
  let τ := min (min 1 (δ/2)) (ε/4/C)
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : τ ≤ min 1 (δ/2) := min_le_left _ _
  have hsmall : C*τ ≤ ε/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)
  have hpow : Tendsto (fun i => V i^6) atTop atTop :=
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).comp reg.level
  refine ⟨τ,ht,ht',?_⟩
  filter_upwards [reg.pos,reg.pos_w,reg.cube,reg.size.eventually (eventually_ge_atTop 2),
    reg.level.eventually (eventually_gt_atTop 0),
    (tendsto_log_atTop.comp reg.level).eventually (eventually_ge_atTop 1),
    SlopeSumRunScale.small_log reg.level E (by positivity : 0 < ε/4),
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hpow).eventually (gt_mem_nhds (half_pos hd)),
    reg.width_eq,OuterGain.widths reg.level] with i hh hw hc hn hL hlog hsmall' hδ hwid hcut
      x hx hy Y hY hnoise
  have hest := (div_le_iff₀ hL).mpr hsmall'
  have hw₀ : A i ≤ W i / (V i)^6 := by
    rw [hwid]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hcut.2.1 hh.le
  have hcut' : W i / V i ^ 6 < δ/2 * W i := by
    simpa only [div_eq_inv_mul,mul_one] using mul_lt_mul_of_pos_right hδ hh
  have hth := mul_le_mul_of_nonneg_right (ht'.trans (min_le_right _ _)) hh.le
  have ht₁ := ht'.trans (min_le_left _ _)
  have ht₂ := mul_le_mul_of_nonneg_right ht₁ hh.le
  intro a t u r t' u' ha hr htu hl hu hlt hut v hv K q
  have hd' := mul_pos hd hh
  have ht₃ : W i / V i ^ 6 < t' - a := by
    linarith only [hcut',hl.1,hth,(abs_le.mp hlt).2]
  have hu₃ : W i / V i ^ 6 < r - u' := by
    linarith only [hcut',hu.1,hth,(abs_le.mp hut).1]
  have ht₄ : W i / V i ^ 6 < t - a := by linarith only [hcut',hl.1,hd']
  have hu₄ : W i / V i ^ 6 < r - u := by linarith only [hcut',hu.1,hd']
  have h₁ : Member x (A i) (W i) (V i) (R+1) (a,t) :=
    ⟨ha,htu.trans ((sub_pos.mp (hd'.trans_le hu.1)).le.trans hr),hw₀.trans ht₄.le,ht₄,
      by dsimp; linarith only [hl.2,hh]⟩
  have h₂ : Member x (A i) (W i) (V i) (R+1) (a,t') :=
    ⟨ha,by dsimp; linarith only [hr,htu,hu.1,hth,(abs_le.mp hlt).1,hd'],hw₀.trans ht₃.le,ht₃,
      by dsimp; linarith only [hl.2,ht₂,(abs_le.mp hlt).1]⟩
  have h₃ : Member x (A i) (W i) (V i) (R+1) (u,r) :=
    ⟨ha.trans ((sub_pos.mp (hd'.trans_le hl.1)).le.trans htu),hr,hw₀.trans hu₄.le,hu₄,
      by dsimp; linarith only [hu.2,hh]⟩
  have h₄ : Member x (A i) (W i) (V i) (R+1) (u',r) :=
    ⟨by dsimp; linarith only [ha,htu,hl.1,hth,(abs_le.mp hut).2,hd'],hr,hw₀.trans hu₃.le,hu₃,
      by dsimp; linarith only [hu.2,ht₂,(abs_le.mp hut).2]⟩
  have left := hvar hn hw hh hL hlog hc hx hy hY hnoise h₁ h₂ ht.le ht₁
    (by simpa using (mul_pos ht hh).le) hlt v hv K q
  have right := hvar hn hw hh hL hlog hc hx hy hY hnoise h₃ h₄ ht.le ht₁
    hut (by simpa using (mul_pos ht hh).le) v hv K q
  rw [add_sub_add_comm]
  refine (abs_add_le ..).trans ?_
  linarith only [left,right,hsmall,hest]


/-- Interior slope-tile version on the events used for run isolation. -/
theorem interior (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hg : 0 ≤ γ) (hd : 0 < δ) (hZ : 0 ≤ Z) (R : ℝ)
    (he : 0 < ε) :
    ∃ τ > (0:ℝ), τ ≤ min 1 (δ/2) ∧ ∀ᶠ i in atTop, ∀ x,
      SlopeSumCapMean.Interior S (W i) (V i) x → ∀ Y : Fin (N i) → ℝ, ∀ b,
      SlopeSumRunEvent.Evidence f Y l U (A i) (W i) (V i) x Z b →
      Moves f Y γ (W i) (V i) x δ R τ ε := by
  obtain ⟨τ,hτ,hτ',H⟩ := uniform reg hf P hg hd hZ R he
  refine ⟨τ,hτ,hτ',?_⟩
  filter_upwards [H] with i hi x hx Y b h
  obtain ⟨e,he,hl,hr⟩ := hx
  obtain ⟨h₁,_,h₂⟩ := P.partition.proper _ (P.subset he)
  exact hi x (h₁.trans hl.le) (hr.le.trans h₂) Y h.heights h.long

open SlopeSumOuterShift

variable {y o : ℝ}

theorem distance (hh : 0 < h) (hτ : T+1/L^6 ≤ τ)
    (ht : t ∈ moves y h o T L) (hu : u ∈ moves y h o T L) : |t-u| ≤ τ*h := by
  rw [abs_le]
  constructor <;> linarith only [ht.1,ht.2,hu.1,hu.2,mul_le_mul_of_nonneg_left hτ hh.le]

/-- The one-sided test for every pair of replacement locations, without
an ordering restriction on those locations. -/
theorem Moves.change (H : Moves f Y γ h L x δ R τ ε)
    (ha : x ≤ a) (hr : r ≤ x+tileWidth h L) (htu : t ≤ u)
    (hl : t-a ∈ Icc (δ*h) (R*h)) (hu : r-u ∈ Icc (δ*h) (R*h))
    (hh : 0 < h) (hτ : T+1/L^6 ≤ τ)
    (ht : t ∈ moves y h o T L) (hu' : u ∈ moves y h o T L) (hv : |v| ≤ 1) (K q : ℝ) :
    Change (reward γ f h L K v q Y) a t u r y h o T L ε := by
  intro l hleft b hright
  exact (abs_le.mp (H a t u r l b ha hr htu hl hu (distance hh hτ ht hleft)
    (distance hh hτ hu' hright) v hv K q)).2

/-- Individual bounds in the form used by the fixed-anchor fine test. -/
theorem Moves.bounds (H : Moves f Y γ h L x δ R τ ε)
    (ha : x ≤ a) (hr : r ≤ x+tileWidth h L) (htu : t ≤ u)
    (hl : t-a ∈ Icc (δ*h) (R*h)) (hu : r-u ∈ Icc (δ*h) (R*h))
    (hh : 0 < h) (hτ : T+1/L^6 ≤ τ)
    (ht : t ∈ moves y h o T L) (hu' : u ∈ moves y h o T L) (hv : |v| ≤ 1) (K q : ℝ) :
    (∀ l ∈ moves y h o T L,
      |reward γ f h L K v q Y (a,t) - reward γ f h L K v q Y (a,l)| ≤ ε) ∧
    (∀ l ∈ moves y h o T L,
      |reward γ f h L K v q Y (u,r) - reward γ f h L K v q Y (l,r)| ≤ ε) := by
  constructor <;> intro l hl'
  · simpa only [add_sub_add_right_eq_sub] using H a t u r l u ha hr htu hl hu
      (distance hh hτ ht hl') (distance hh hτ hu' hu') v hv K q
  · simpa only [add_sub_add_left_eq_sub] using H a t u r t l ha hr htu hl hu
      (distance hh hτ ht ht) (distance hh hτ hu' hl') v hv K q

end OracleCount.Penalised.Extreme.Fast.SlopeSumOuterTilt
