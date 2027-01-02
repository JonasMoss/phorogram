module
public import Penalised.FastShapeBlock
public import Penalised.FastShapeChain
import Mathlib.Tactic

/-! Any long bin in the interior can serve as the first bin of a
comparison block. The number of long bins in that block can be fixed
before choosing the enlargement and the allowed error. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeSpacing
open Set Filter Topology MeasureTheory Real ShapeCompare ShapeBlock ScanSampleRate

variable {n m : ℕ} {X : Fin n → ℝ} {f g F : ℝ → ℝ} {D : Bins}
  {w h α z v l r y a L R J A H δ p q K t B η ε ρ T b U C M β : ℝ}

theorem first (hfit : NearMax w 1 (criterion α z X) D)
    (shape : ShapeIsolate.Shape f X D p q h L B δ z K) (hq : q ≤ 1)
    (hcut : h/L^6 < δ*h) (hw : 0 < w) (hB : 1 ≤ B) (hh : 0 < h)
    (hm : 2 ≤ m) (he : (l,r) ∈ D) (hlo : δ*h ≤ r-l)
    (ht : t ∈ Icc l r) (hl : p ≤ t-40*(B*h)) (hr : t+(32+16*(m:ℝ))*(B*h) ≤ q)
    (hv : 0 < v) (hL : 0 < L) (hR : 0 ≤ R) (hA : a^2 ≤ A) (hu : 1/v^α ≤ H)
    (hJ : q-p ≤ J*h) (hδ : 0 < δ)
    (hw' : w ≤ δ*h/((m:ℝ)+1)) (hcut' : h/L^6 ≤ δ*h/((m:ℝ)+1))
    (est : Estimates X α z v p q y a h w L R) :
    ∃ S : Bins, (l,r) ∈ S ∧ ShapeCubic.Comparisons S (spacing h)
      m (ShapeCompare.total S h/m) a (z/L) (ShapeCompare.error m A J R H L) := by
  obtain ⟨d,E,hsub,hE,hd,heE,hc,hsize,htiny⟩ := ShapeChain.meeting hfit shape hq
    hcut hw hB hh (by omega : 1 ≤ m) he hlo ht hl hr
  let S := E.filter fun e => δ*h ≤ e.2-e.1
  have h₀ := mul_pos (zero_lt_one.trans_le hB) hh
  have hk := (shape _ _ he t ht (by linarith)
    (by linarith only [hr,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) h₀.le])).resolve_right
    (fun e => (e.1.trans_lt hcut).not_ge hlo)
  have hpl : p ≤ l := by linarith only [hl,ht.2,hk.2,h₀]
  have hdq : d ≤ q := by linarith only [hd,ht.1,hr,h₀]
  have hsmall (e) (he : e ∈ E \ S) : e ∈ E ∧ ¬δ*h ≤ e.2-e.1 := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp he
    exact ⟨h₁,fun h => h₂ (Finset.mem_filter.mpr ⟨h₁,h⟩)⟩
  have hcard : (E \ S).card ≤ m := Finset.card_le_card
    (fun _ he => Finset.mem_filter.mpr (hsmall _ he)) |>.trans hsize
  have hrd : r ≤ d := (hE.proper _ heE).2.2
  refine ⟨S,Finset.mem_filter.mpr ⟨heE,hlo⟩,?_⟩
  exact prove_comparisons hfit hsub hE (Finset.filter_subset _ _) hv hm hc hcard
    hL hh hR hA hu hpl hdq ((div_le_iff₀ hh).mpr ((sub_le_sub hdq hpl).trans hJ))
    hδ (hlo.trans (sub_le_sub hrd le_rfl)) hw' hcut'
    (fun _ h => (Finset.mem_filter.mp h).2)
    (fun e h => htiny e (hsmall _ h).1 (lt_of_not_ge (hsmall _ h).2)) est

structure Smooth (f F : ℝ → ℝ) (p q y b T M β : ℝ) : Prop where
  base : y ∈ Icc p q
  pos : b ≤ f y
  slope : |F y| ≤ T
  lip : ∀ x ∈ Icc p q, ∀ t ∈ Icc p q, |f x-f t| ≤ T*|x-t|
  deriv : ∀ x ∈ Ioo p q, HasDerivAt f (F x) x
  holder : ∀ x ∈ Ioo p q, |F x-F y| ≤ M*|x-y|^β

def coeff (b U C J M T β : ℝ) := ShapeTrend.coeff b U C J (M*J^(1+β)) T

theorem estimates_of (hf : Dens f g) (hs : Slopes f b U)
    (ha : 0 ≤ α) (hb : 0 < b) (hM : 0 ≤ M) (hβ : 0 < β)
    (hj : 0 ≤ J) (hp : 0 ≤ p) (hq : q ≤ 1) (hJ : q-p ≤ J*h)
    (sm : Smooth f F p q y b T M β) (hg : ShapeWindow.Good f X α b U w h L p q B C)
    (ht : ShapeTrend.Ready n L h w β (ShapeHeight.coeff b U 6) α b U C J (M*J^(1+β)) T)
    (hr : ShapeResidual.Ready n w (ShapeHeight.coeff b U 6) α b (T*J) h L)
    (hz : z ∈ Icc 0 (2*L))
    (hcost : coeff b U C J M T β*√(L*log L) ≤ R)
    (hshort : L+C*log L+6 ≤ z+R) :
    Estimates X α z (f y) p q y (|F y|/√(f y)) h w L R := by
  have hT := (abs_nonneg _).trans sm.slope
  have hh := hr.pos
  have hL : 1 ≤ L := by linarith [hr.level]
  have hv := hb.trans_le sm.pos
  have hy (x) (hx : x ∈ Icc p q) : |x-y| ≤ J*h := by
    apply le_trans _ hJ
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,sm.base.1,sm.base.2]
  constructor
  · intro l r hl hr' he hd
    have he' := (sub_pos.mp (ht.width.trans_le he)).le
    have h₁ := hy _ ⟨hl,he'.trans hr'⟩
    have h₂ := hy _ ⟨hl.trans he',hr'⟩
    have hc := ShapeTrend.coordinates ht ha hf hs hb sm.pos hg.heights hz
      (hp.trans hl) (hr'.trans hq) he h₁ h₂ sm.slope
      (ShapeLinear.taylor hf.cont.continuousOn sm.deriv sm.holder sm.base hM hβ hh h₁ h₂ hl hr')
      (hg.long l r hl hr' hd)
    rw [div_pow,sq_abs,sq_sqrt hv.le]
    exact hc.trans hcost
  intro l r hl hr' he hd
  have he' := sub_pos.mp (ht.width.trans_le he)
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope (prim f) f he'
    (prim_cont hf.cont).continuousOn fun x _ => prim_deriv hf.cont x
  have hx₀ := Icc_subset_Icc hl hr' (Ioo_subset_Icc_self hx)
  have hmean : |ShapeResidual.avg f l r-f y| ≤ T*J*h := by
    rw [ShapeResidual.avg,← hx',mul_assoc]
    exact (sm.lip x hx₀ y sm.base).trans (mul_le_mul_of_nonneg_left (hy _ hx₀) hT)
  have hspan := hd.trans ((div_le_self hh.le (one_le_pow₀ hL)).trans
    (le_mul_of_one_le_right hh.le (one_le_pow₀ hL : 1 ≤ L^3)))
  have hscore := hg.sharp.2 l r hl hr' he hspan
  have hcost := ShapeResidual.tiny hr ha hb ht.width hg.heights hf hs
    (hp.trans hl) (hr'.trans hq) he ((half_le_self hb.le).trans sm.pos)
    (mul_nonneg hT hj) hmean hz (by linarith only [hscore,hg.small,hL]) hd
  linarith only [hcost,hscore,hshort]

theorem estimates (hf : Dens f g) (hs : Slopes f b U)
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hM : 0 ≤ M) (hβ : 0 < β)
    (hC : 0 < C) (hj : 0 ≤ J) (hp : 0 ≤ p) (hq : q ≤ 1) (hJ : q-p ≤ J*h)
    (sm : Smooth f F p q y b T M β) (hg : ShapeWindow.Good f X α b U w h L p q B C)
    (ht : ShapeTrend.Ready n L h w β (ShapeHeight.coeff b U 6) α b U C J (M*J^(1+β)) T)
    (hr : ShapeResidual.Ready n w (ShapeHeight.coeff b U 6) α b (T*J) h L)
    (hz : z ∈ Icc 0 (2*L)) :
    Estimates X α z (f y) p q y (|F y|/√(f y)) h w L
      (ShapeCompare.allowance (coeff b U C J M T β) C L z) := by
  have hk : 0 ≤ coeff b U C J M T β := (ShapeTrend.coeff_pos hb
    (hb.trans_le hu).le hC.le hj _ _).le
  have hlog := log_nonneg (show 1 ≤ L by linarith [hr.level])
  refine estimates_of hf hs ha hb hM hβ hj hp hq hJ sm hg ht hr hz ?_ ?_
  · unfold ShapeCompare.allowance
    linarith only [abs_nonneg (z-L),mul_nonneg hC.le hlog]
  unfold ShapeCompare.allowance
  linarith only [neg_abs_le (z-L),mul_nonneg hk (sqrt_nonneg (L*log L))]

/-- Above L the short-bin price contributes no positive error, even if
the price is much further than log L from the transition. -/
theorem above (hf : Dens f g) (hs : Slopes f b U)
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hM : 0 ≤ M) (hβ : 0 < β)
    (hC : 0 < C) (hj : 0 ≤ J) (hp : 0 ≤ p) (hq : q ≤ 1) (hJ : q-p ≤ J*h)
    (sm : Smooth f F p q y b T M β) (hg : ShapeWindow.Good f X α b U w h L p q B C)
    (ht : ShapeTrend.Ready n L h w β (ShapeHeight.coeff b U 6) α b U C J (M*J^(1+β)) T)
    (hr : ShapeResidual.Ready n w (ShapeHeight.coeff b U 6) α b (T*J) h L)
    (hlog : 1 ≤ log L) (hz : z ∈ Icc L (2*L)) :
    Estimates X α z (f y) p q y (|F y|/√(f y)) h w L
      ((coeff b U C J M T β+C+6)*√(L*log L)) := by
  have hk : 0 ≤ coeff b U C J M T β := (ShapeTrend.coeff_pos hb
    (hb.trans_le hu).le hC.le hj _ _).le
  have hL : 1 ≤ L := by linarith [hr.level]
  have hv := one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hL hlog)
  have h₁ : log L ≤ √(L*log L) := by
    have hl := zero_le_one.trans hlog
    have hp := zero_lt_one.trans_le hL
    rw [le_sqrt hl (by positivity),sq]
    exact mul_le_mul_of_nonneg_right ((log_le_sub_one_of_pos hp).trans
      (sub_le_self _ zero_le_one)) hl
  refine estimates_of hf hs ha hb hM hβ hj hp hq hJ sm hg ht hr
    ⟨by linarith [hz.1],hz.2⟩ ?_ ?_
  · exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
  linarith only [hv,mul_le_mul_of_nonneg_left h₁ hC.le,hz.1,
    mul_nonneg hk (sqrt_nonneg (L*log L))]

section Limits
variable {ι : Type*} {u : Filter ι} {N : ι → ℕ} {V H₀ W Z : ι → ℝ}

theorem widths (reg : Regime u N V H₀ W) (m : ℕ) (hδ : 0 < δ) :
    ∀ᶠ i in u, W i ≤ δ*H₀ i/((m:ℝ)+1) ∧ H₀ i/V i^6 ≤ δ*H₀ i/((m:ℝ)+1) := by
  have ht := (tendsto_pow_atTop (α := ℝ) (by decide : 6 ≠ 0)).comp reg.level
  have hw : Tendsto (fun i => ScanBlocks.width (V i)) u (𝓝 0) := by
    have hx := tendsto_neg_atTop_atBot.comp
      (reg.level.atTop_div_const (show 0 < (2:ℝ) by norm_num))
    apply tendsto_exp_atBot.comp
    refine tendsto_atBot_mono' u ?_ hx
    filter_upwards [reg.level.eventually (eventually_ge_atTop 1)] with i hi
    change -V i/2 - log (V i)/3 ≤ -(V i/2)
    linarith [log_nonneg hi]
  have hd : (0:ℝ) < δ/((m:ℝ)+1) := by positivity
  filter_upwards [reg.width_eq,reg.pos,hw.eventually (gt_mem_nhds hd),
    ht.inv_tendsto_atTop.eventually (gt_mem_nhds hd)] with i he hp hw' ht'
  rw [he,mul_comm δ,mul_div_assoc,div_eq_mul_inv (H₀ i) (V i^6)]
  exact ⟨mul_le_mul_of_nonneg_left hw'.le hp.le,mul_le_mul_of_nonneg_left ht'.le hp.le⟩

theorem price (hL : Tendsto V u atTop) (hz : Tendsto (fun i => Z i/V i) u (𝓝 1)) :
    ∀ᶠ i in u, Z i ∈ Icc (98/100*V i) (2*V i) := by
  filter_upwards [hL.eventually (eventually_gt_atTop 0),
    hz.eventually (lt_mem_nhds (by norm_num : (98:ℝ)/100<1)),
    hz.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with i hi h₁ h₂
  exact ⟨(le_div_iff₀ hi).mp h₁.le,(div_le_iff₀ hi).mp h₂.le⟩

def buffer (B : ℝ) (m : ℕ) := (40+16*(m:ℝ))*B

/-- Taking a sufficiently wide buffer before going to the sample limit
ensures the bin is the first of a complete block. -/
theorem buffered (hfit : NearMax w 1 (criterion α z X) D)
    (shape : ShapeIsolate.Shape f X D p q h L B δ z K) (hq : q ≤ 1)
    (hcut : h/L^6 < δ*h) (hw : 0 < w) (hB : 1 ≤ B) (hh : 0 < h)
    (hm : 2 ≤ m) (he : (l,r) ∈ D) (hlo : h/L^6 < r-l)
    (ht : t ∈ Icc l r) (hl : p ≤ t-buffer B m*h) (hr : t+buffer B m*h ≤ q)
    (hv : 0 < v) (hL : 0 < L) (hR : 0 ≤ R) (hA : a^2 ≤ A) (hu : 1/v^α ≤ H)
    (hJ : q-p ≤ J*h) (hδ : 0 < δ)
    (hw' : w ≤ δ*h/((m:ℝ)+1)) (hcut' : h/L^6 ≤ δ*h/((m:ℝ)+1))
    (est : Estimates X α z v p q y a h w L R) :
    ∃ S : Bins, (l,r) ∈ S ∧ ShapeCubic.Comparisons S (spacing h)
      m (ShapeCompare.total S h/m) a (z/L) (ShapeCompare.error m A J R H L) := by
  have hp := mul_pos (zero_lt_one.trans_le hB) hh
  have h₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hp.le
  unfold buffer at hl hr
  have hlen := (shape l r he t ht (by linarith only [h₀,hp,hl])
    (by linarith only [h₀,hp,hr])).resolve_right (fun h => hlo.not_ge h.1)
  exact first hfit shape hq hcut hw hB hh hm he hlen.1 ht (by linarith only [hl,h₀])
    (by linarith only [hr,hp]) hv hL hR hA hu hJ hδ hw' hcut' est

/-- A price envelope gives a single event for the whole price window.
It is enough that its half-width be little-o of the main price. -/
theorem uniform {s : ℝ} (reg : Regime u N V H₀ W)
    (hz : Tendsto (fun i => Z i/V i) u (𝓝 0))
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : Dens f g) (hfu : Slopes f b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β) (hR : 0 < R) (hη : 0 < η) :
    ∃ B, 1 ≤ B ∧ ∃ P > (0:ℝ), ∀ J : ℝ, 0 ≤ J → ∃ δ > (0:ℝ), ∃ C > (0:ℝ),
    ∀ᶠ i in u, H₀ i/V i^6 < δ*H₀ i ∧ ∀ p q : ℝ,
      0 ≤ p → p ≤ q → q ≤ 1 → q-p ≤ J*H₀ i → ShapeSeparation.Steep f p q s →
      (∀ x ∈ Icc p q, ∀ t ∈ Icc p q, |f x-f t| ≤ T*|x-t|) →
      ∃ E : Set (Fin (N i) → ℝ), MeasurableSet E ∧
        (iidLaw (densLaw f) (N i)).real E ≤ C/(V i)^6 ∧
        ∀ X ∉ E, ShapeWindow.Good f X α b U (W i) (H₀ i) (V i) p q B C ∧
          ∀ {z : ℝ} {D : Bins}, |z - V i| ≤ |Z i| →
            NearMax (W i) 1 (criterion α z X) D →
            ShapeIsolate.Shape f X D p q (H₀ i) (V i) B δ z (7+ShapeIsolate.slack α b) ∧
            ∀ {F : ℝ → ℝ} {y ρ : ℝ}, Smooth f F p q y b T M β →
              0 < ρ → ρ ≤ R → (F y)^2/f y*ρ^3 = 6 →
              ∀ l r, (l,r) ∈ D → H₀ i/V i^6 < r-l → ∀ t ∈ Icc l r,
                p ≤ t-P*H₀ i → t+P*H₀ i ≤ q → |(r-l)/H₀ i-ρ| < η := by
  obtain ⟨m,hm,ε,hε,hclose⟩ := ShapeCubic.uniform hR hη
  obtain ⟨B,hB,h⟩ := ShapeIsolate.uniform reg ha hb hu hs hf hfu
  have hpB := zero_lt_one.trans_le hB
  refine ⟨B,hB,buffer B m,by unfold buffer;positivity,fun J hJ => ?_⟩
  obtain ⟨δ,hδ,C,hC,hiso⟩ := h J T hJ hT
  let K := coeff b U C J M T β
  let A := T^2/b
  let H := 1/b^α
  let Y := fun i => V i+Z i
  have hk : 0 < K := ShapeTrend.coeff_pos hb (hb.trans_le hu).le hC.le hJ _ _
  have hk' := (ShapeHeight.coeff_pos hb (hb.trans_le hu) 6).le
  have hy : Tendsto (fun i => Y i/V i) u (𝓝 1) := by
    have h₁ := hz.const_add 1
    rw [add_zero] at h₁
    refine h₁.congr' ?_
    filter_upwards [reg.level.eventually (eventually_gt_atTop 0)] with i hi
    rw [show Y i = V i+Z i by rfl,add_div,div_self hi.ne']
  have hz' := hz.abs
  rw [abs_zero] at hz'
  have he := ShapeCompare.error_limit reg.level hy m A J K C H
  refine ⟨δ,hδ,C,hC,?_⟩
  filter_upwards [hiso,widths reg m hδ,reg.pos_w,
    ShapeTrend.eventually_ready reg hβ hb hk' α U C J (M*J^(1+β)) T,
    ShapeResidual.eventually_ready reg hb hk' (T*J) α,
    he.eventually (gt_mem_nhds hε),
    hz'.eventually (gt_mem_nhds (lt_min hε (by norm_num : (0:ℝ)<1/50)))]
    with i hi hw hw' ht hr he' hz₀
  have hh := hr.pos
  have hL : 1 ≤ V i := by linarith [hr.level]
  have hV := zero_lt_one.trans_le hL
  have hd : |Z i| / V i < min ε (1/50) := by
    rwa [abs_div,abs_of_pos hV] at hz₀
  refine ⟨hi.1,?_⟩
  intro p q hp hpq hq hspan hslope hlip
  obtain ⟨E,hE,hprob,hgood⟩ := hi.2 p q hp hpq hq hspan hslope hlip
  refine ⟨E,hE,hprob,?_⟩
  intro X hx
  obtain ⟨hg,hshape⟩ := hgood X hx
  refine ⟨hg,?_⟩
  intro z D hprice hfit
  have hz₁ := (div_le_div_of_nonneg_right hprice hV.le).trans_lt hd
  have hz₂ := (div_lt_iff₀ hV).mp (lt_min_iff.mp hz₁).2
  have hz₃ : z ∈ Icc (98/100*V i) (2*V i) := by
    constructor <;> linarith [(abs_lt.mp hz₂).1,(abs_lt.mp hz₂).2]
  have hD := hshape hz₃ hfit
  refine ⟨hD,?_⟩
  intro F y ρ sm hρ hρ' har l r hlr hlen t ht' h₁ h₂
  have hv := hb.trans_le sm.pos
  have hsq : (|F y| / √(f y))^2 = (F y)^2/f y := by rw [div_pow,sq_abs,sq_sqrt hv.le]
  have hA : (|F y|/√(f y))^2 ≤ A := by
    rw [hsq]
    unfold A
    rw [← sq_abs (F y)]
    gcongr
    exact sm.slope
    exact sm.pos
  have hH : 1/(f y)^α ≤ H :=
    div_le_div_of_nonneg_left zero_le_one (rpow_pos_of_pos hb _) (rpow_le_rpow hb.le sm.pos ha)
  have hest := estimates hf hfu ha hb hu hM hβ hC hJ hp hq hspan sm hg ht hr
    (show z ∈ Icc 0 (2*V i) from ⟨by linarith [hz₃.1],hz₃.2⟩)
  have hR₀ : 0 ≤ ShapeCompare.allowance K C (V i) z := by
    have := log_nonneg hL
    unfold ShapeCompare.allowance
    positivity
  obtain ⟨S,hS,hcomp⟩ := buffered hfit hD hq hi.1 hw' hB hh hm hlr hlen ht' h₁ h₂
    hv hV hR₀ hA hH hspan hδ hw.1 hw.2 hest
  have hpr : |z/V i-1| ≤ ε := by
    rw [div_sub_one hV.ne',abs_div,abs_of_pos hV]
    exact (lt_min_iff.mp hz₁).1.le
  have herr : ShapeCompare.error m A J (ShapeCompare.allowance K C (V i) z) H (V i) ≤ ε := by
    apply le_trans _ he'.le
    unfold ShapeCompare.error ShapeCompare.allowance Y
    rw [add_sub_cancel_left]
    gcongr
  exact hclose le_rfl hcomp hρ hρ' (by rw [hsq,har]) hpr herr (l,r) hS

end Limits
end OracleCount.Penalised.Extreme.Fast.ShapeSpacing
