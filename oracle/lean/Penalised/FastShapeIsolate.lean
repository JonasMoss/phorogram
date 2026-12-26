module
public import Penalised.FastShapeWindow
public import Penalised.FastShapeResidual
public import Penalised.FastShapeRuns
import Mathlib.Tactic

/-! Simultaneous local shape of the actual penalised fit. The same event
works for every near maximiser. Affine subtraction for absorbing a small
run is at the empirical height of its nonsmall neighbour. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeIsolate
open Real Set Filter Topology MeasureTheory ShapeResidual ScanSampleRate

variable {n : ℕ} {X : Fin n → ℝ} {f g : ℝ → ℝ} {D : Bins}
  {b U l r v α z h w M L t p q B C a d e : ℝ}

def slack (α b : ℝ) := 1/(b/2)^α

structure Setup (f g : ℝ → ℝ) (X : Fin n → ℝ) (α z b U w h L p q M B C : ℝ) : Prop where
  dens : Dens f g
  slope : Slopes f b U
  pos : 0 < b
  power : 0 ≤ α
  price : z ∈ Icc (98/100*L) (2*L)
  width : 0 < w
  left : 0 ≤ p
  right : q ≤ 1
  span : q-p ≤ h*L^3
  factor : 1 ≤ M
  variation : ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, |f x-f y| ≤ (M-1)*h
  good : ShapeWindow.Good f X α b U w h L p q B C
  calibrated : ShapeResidual.Ready n w (ShapeHeight.coeff b U 6) α b M h L
  scale : h/L^6 ≤ ShapeResidual.cutoff b M*h
  noise : C*log L*U ≤ ShapeResidual.cutoff b M*L
  margin : slack α b ≤ L/100

structure Ref (f : ℝ → ℝ) (p q b M h v : ℝ) : Prop where
  lower : b/2 ≤ v
  close : ∀ l r, p ≤ l → l < r → r ≤ q → |avg f l r - v| ≤ M*h

namespace Setup
variable (S : Setup f g X α z b U w h L p q M B C)
include S

theorem price_pos : z ∈ Icc 0 (2*L) :=
  ⟨by linarith [S.price.1,S.calibrated.level],S.price.2⟩

theorem mean_mem (hl : p ≤ l) (he : l < r) (hr : r ≤ q) :
    avg f l r ∈ Icc b U := by
  have h := S.slope l r (S.left.trans hl) he.le (hr.trans S.right)
  exact ⟨(le_div_iff₀ (sub_pos.mpr he)).mpr h.1,(div_le_iff₀ (sub_pos.mpr he)).mpr h.2⟩

theorem of_mean (hl : p ≤ l) (he : l < r) (hr : r ≤ q)
    (hv : b/2 ≤ v) (hv' : |avg f l r-v| ≤ h) : Ref f p q b M h v := by
  refine ⟨hv,?_⟩
  intro a d ha had hd
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope (prim f) f had
    (prim_cont S.dens.cont).continuousOn fun x _ => prim_deriv S.dens.cont x
  obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope (prim f) f he
    (prim_cont S.dens.cont).continuousOn fun x _ => prim_deriv S.dens.cont x
  have h₁ := S.variation x (Icc_subset_Icc ha hd (Ioo_subset_Icc_self hx))
    y (Icc_subset_Icc hl hr (Ioo_subset_Icc_self hy))
  rw [hx',hy'] at h₁
  exact (abs_sub_le (avg f a d) (avg f l r) v).trans ((add_le_add h₁ hv').trans_eq (by ring))

theorem population (hl : p ≤ l) (he : w ≤ r-l) (hr : r ≤ q) :
    Ref f p q b M h (avg f l r) := by
  have h := sub_pos.mp (S.width.trans_le he)
  exact S.of_mean hl h hr ((half_le_self S.pos.le).trans (S.mean_mem hl h hr).1)
    (by rw [sub_self,abs_zero]; exact S.calibrated.pos.le)

theorem empirical (hl : p ≤ l) (he : w ≤ r-l) (hr : r ≤ q)
    (hsize : ShapeResidual.cutoff b M*h ≤ r-l) : Ref f p q b M h (sampleHeight X l r) := by
  have hw := S.width.trans_le he
  have ht := sub_pos.mp hw
  have hm := S.mean_mem hl ht hr
  have hn : 0 < (n : ℝ) := by
    have := S.calibrated.size
    exact_mod_cast (by omega : 0 < n)
  refine S.of_mean hl ht hr (S.good.heights _ _ (S.left.trans hl) (hr.trans S.right) he).2.2.1 ?_
  rw [abs_sub_comm]
  apply le_of_sq_le_sq _ S.calibrated.pos.le
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ (mul_pos hn hw)
  rw [score_eq S.dens S.slope S.pos S.calibrated.size (S.left.trans hl) ht (hr.trans S.right)]
  have hz := S.good.long l r hl hr (S.scale.trans hsize)
  have hv := S.pos.le.trans hm.1
  calc
    _ ≤ C*log L*U := mul_le_mul hz hm.2 hv ((sq_nonneg _).trans hz)
    _ ≤ ShapeResidual.cutoff b M*L := S.noise
    _ = (n:ℝ)*(ShapeResidual.cutoff b M*h)*h^2 := by rw [← S.calibrated.cube]; ring
    _ ≤ _ := by gcongr

theorem unit_le (hv : Ref f p q b M h v) : 1/v^α ≤ slack α b :=
  div_le_div_of_nonneg_left zero_le_one (rpow_pos_of_pos (half_pos S.pos) _)
    (rpow_le_rpow (half_pos S.pos).le hv.lower S.power)

theorem lower (hv : Ref f p q b M h v) (hl : p ≤ l) (hr : r ≤ q) (he : w ≤ r-l) :
    -1 ≤ ShapeMerge.cost α z v X l r :=
  (envelope S.calibrated S.power S.pos S.width S.good.heights
    (S.left.trans hl) (hr.trans S.right) he hv.lower
    (hv.close l r hl (sub_pos.mp (S.width.trans_le he)) hr) S.price_pos).1

theorem single (hl : p ≤ l) (hr : r ≤ q) (he : w ≤ r-l) :
    score (densLaw f) (Ico l r) X ^ 2 ≤ 101/100*L :=
  S.good.pairs.2 _ _ hl hr he ((sub_le_sub hr hl).trans S.span)

theorem upper (hv : Ref f p q b M h v) (hl : p ≤ l) (hr : r ≤ q) (he : w ≤ r-l)
    (hs : r-l < ShapeResidual.cutoff b M*h) :
    ShapeMerge.cost α z v X l r ≤ score (densLaw f) (Ico l r) X ^ 2 + L/10 :=
  ShapeResidual.small S.calibrated S.power S.pos S.width S.good.heights S.dens S.slope
    (S.left.trans hl) (hr.trans S.right) he hv.lower (zero_le_one.trans S.factor)
    (hv.close l r hl (sub_pos.mp (S.width.trans_le he)) hr) S.price_pos
    (by linarith only [S.single hl hr he,S.calibrated.level]) hs.le

theorem pair (hv : Ref f p q b M h v) (hl : p ≤ l) (hr : r ≤ q)
    (he : w ≤ t-l) (he' : w ≤ r-t)
    (hs : t-l < ShapeResidual.cutoff b M*h) (hs' : r-t < ShapeResidual.cutoff b M*h) :
    ShapeMerge.cost α z v X l t + ShapeMerge.cost α z v X t r ≤ 121/100*L := by
  have h₁ := hl.trans (sub_pos.mp (S.width.trans_le he)).le
  have h₂ := (sub_pos.mp (S.width.trans_le he')).le.trans hr
  have hz := S.good.pairs.1 (l,t,r)
    ⟨S.left.trans hl,hr.trans S.right,he,(sub_le_sub h₂ hl).trans S.span,
      he',(sub_le_sub hr h₁).trans S.span⟩ ⟨h₁,h₂⟩
  simp only [pairScore] at hz
  linarith only [hz,S.upper hv hl h₂ he hs,S.upper hv h₁ hr he' hs']

theorem survive (hv : Ref f p q b M h v) (hl : p ≤ l) (hr : r ≤ q) (he : w ≤ r-l)
    (hs : r-l < ShapeResidual.cutoff b M*h)
    (hlow : z-1-1/v^α ≤ ShapeMerge.cost α z v X l r) :
    z-(7+slack α b) ≤ score (densLaw f) (Ico l r) X ^ 2 ∧ r-l ≤ h/L^6 := by
  have ht : r-l ≤ h/L^6 := by
    by_contra! hh
    linarith only [S.good.long_small l r hl hr hh.le,S.upper hv hl hr he hs,
      hlow,S.unit_le hv,S.margin,S.price.1,S.calibrated.level]
  have hu := ShapeResidual.tiny S.calibrated S.power S.pos S.width S.good.heights S.dens S.slope
    (S.left.trans hl) (hr.trans S.right) he hv.lower (zero_le_one.trans S.factor)
    (hv.close l r hl (sub_pos.mp (S.width.trans_le he)) hr) S.price_pos
    (by linarith only [S.single hl hr he,S.calibrated.level]) ht
  exact ⟨by linarith only [hu,hlow,S.unit_le hv],ht⟩

theorem isolated (hfit : NearMax w 1 (criterion α z X) D) (hB : 0 < B)
    (he : (l,r) ∈ D) (ht : t ∈ Icc l r) (hl : p ≤ t-32*(B*h)) (hr : t+32*(B*h) ≤ q)
    (hs : r-l < ShapeResidual.cutoff b M*h) :
    z-(7+slack α b) ≤ score (densLaw f) (Ico l r) X ^ 2 ∧ r-l ≤ h/L^6 ∧
      ∃ a d, p ≤ a ∧ d ≤ q ∧ (a,l) ∈ D ∧ (r,d) ∈ D ∧
        ShapeResidual.cutoff b M*h ≤ l-a ∧ ShapeResidual.cutoff b M*h ≤ d-r := by
  refine ShapeRuns.isolated hfit S.left S.right hB S.calibrated.pos
    (S.good.upper S.price_pos hfit) ?_ ?_ ?_ ?_ he ht hl hr hs
  · intro x y u v t hp hq h1 h2 h3 h4 s1 s2 s3 s4
    have w1 := hfit.valid.2 _ h1
    change w ≤ y-x at w1
    have w2 := hfit.valid.2 _ h2
    change w ≤ u-y at w2
    have w3 := hfit.valid.2 _ h3
    change w ≤ v-u at w3
    have w4 := hfit.valid.2 _ h4
    change w ≤ t-v at w4
    have wp := S.width
    have ref := S.population hp w1 (by linarith)
    have hv := (half_pos S.pos).trans_le ref.lower
    exact ShapeMerge.no4 hfit wp hv h1 h2 h3 h4 S.calibrated.level S.price.1
      ((S.unit_le ref).trans S.margin) (S.lower ref hp hq (by linarith))
      (S.pair ref hp (by linarith) w1 w2 s1 s2)
      (S.pair ref (by linarith) hq w3 w4 s3 s4)
  · intro x y u hp hq h1 h2 s1 s2
    have w1 := hfit.valid.2 _ h1
    change w ≤ y-x at w1
    have w2 := hfit.valid.2 _ h2
    change w ≤ u-y at w2
    have wp := S.width
    have ref := S.empirical hp w1 (by linarith) s1
    have hv := (half_pos S.pos).trans_le ref.lower
    have ha := ShapeMerge.anchor_zero (X := X) hv (sub_pos.mp (wp.trans_le w1)) rfl α z
    exact S.survive ref (by linarith) hq w2 s2 (ShapeMerge.anchor_one hfit wp hv h1 h2
      (S.lower ref hp hq (by linarith)) ha)
  · intro x y u v hp hq h1 h2 h3 s1 s2 s3
    have w1 := hfit.valid.2 _ h1
    change w ≤ y-x at w1
    have w2 := hfit.valid.2 _ h2
    change w ≤ u-y at w2
    have w3 := hfit.valid.2 _ h3
    change w ≤ v-u at w3
    have wp := S.width
    have ref := S.empirical hp w1 (by linarith) s1
    have hv := (half_pos S.pos).trans_le ref.lower
    have ha := ShapeMerge.anchor_zero (X := X) hv (sub_pos.mp (wp.trans_le w1)) rfl α z
    exact ShapeMerge.anchor_two hfit wp hv h1 h2 h3 S.calibrated.level S.price.1
      ((S.unit_le ref).trans S.margin) (S.lower ref hp hq (by linarith)) ha
      (S.pair ref (by linarith) hq w2 w3 s2 s3)
  · intro x y u v t hp hq h1 h2 h3 h4 s1 s2 s3 s4
    have w1 := hfit.valid.2 _ h1
    change w ≤ y-x at w1
    have w2 := hfit.valid.2 _ h2
    change w ≤ u-y at w2
    have w3 := hfit.valid.2 _ h3
    change w ≤ v-u at w3
    have w4 := hfit.valid.2 _ h4
    change w ≤ t-v at w4
    have wp := S.width
    have ref := S.empirical hp w1 (by linarith) s1
    have hv := (half_pos S.pos).trans_le ref.lower
    have ha := ShapeMerge.anchor_zero (X := X) hv (sub_pos.mp (wp.trans_le w1)) rfl α z
    exact ShapeMerge.anchor_three hfit wp hv h1 h2 h3 h4 S.calibrated.level S.price.1
      ((S.unit_le ref).trans S.margin) (S.lower ref hp hq (by linarith)) ha
      (S.pair ref (by linarith) (by linarith) w2 w3 s2 s3)
      (by
        have hh : p ≤ v := by linarith
        linarith only [S.single hh hq w4,S.upper ref hh hq w4 s4])

end Setup

theorem preparation {ι : Type*} {u : Filter ι} {N : ι → ℕ} {V H W : ι → ℝ}
    (reg : Regime u N V H W) (hb : 0 < b) (hu : b ≤ U) (M C J α : ℝ) :
    ∀ᶠ i in u,
      ShapeResidual.Ready (N i) (W i) (ShapeHeight.coeff b U 6) α b M (H i) (V i) ∧
      J*H i ≤ H i*V i^3 ∧ H i/V i^6 < ShapeResidual.cutoff b M*H i ∧
      C*log (V i)*U ≤ ShapeResidual.cutoff b M*V i ∧ slack α b ≤ V i/100 := by
  have hδ := ShapeResidual.cutoff_pos hb M
  have hlog : Tendsto (fun i => log (V i)/V i) u (𝓝 0) := by
    simpa only [Function.comp_def,rpow_one] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp reg.level)
  have hnoise := hlog.const_mul (C*U)
  rw [mul_zero] at hnoise
  have hpow := (tendsto_pow_atTop (α := ℝ) (by decide : 6 ≠ 0)).comp reg.level
  filter_upwards [eventually_ready reg hb (ShapeHeight.coeff_pos hb (hb.trans_le hu) 6).le M α,
    reg.level.eventually (eventually_ge_atTop J),
    reg.level.eventually (eventually_ge_atTop (100*slack α b)),
    hpow.inv_tendsto_atTop.eventually (gt_mem_nhds hδ),
    hnoise.eventually (gt_mem_nhds hδ)] with i hr hj hs ht hn
  have hL : 1 ≤ V i := by linarith [hr.level]
  have hh := hr.pos
  change (V i^6)⁻¹ < ShapeResidual.cutoff b M at ht
  change C*U*(log (V i)/V i) < ShapeResidual.cutoff b M at hn
  rw [← mul_div_assoc,div_lt_iff₀ (zero_lt_one.trans_le hL)] at hn
  refine ⟨hr,?_,?_,by linarith,by linarith⟩
  · rw [mul_comm J]
    exact mul_le_mul_of_nonneg_left (hj.trans (by
      simpa using pow_le_pow_right₀ hL (by decide : 1 ≤ 3))) hh.le
  rw [div_eq_inv_mul]
  exact mul_lt_mul_of_pos_right ht hh

/-- The fitted bins meeting the buffered window are either isolated,
high-scoring shorts, or have lengths in a fixed compact interval on
the h scale. -/
def Shape (f : ℝ → ℝ) (X : Fin n → ℝ) (D : Bins)
    (p q h L B δ z K : ℝ) : Prop :=
  ∀ l r, (l,r) ∈ D → ∀ t ∈ Icc l r, p ≤ t-32*(B*h) → t+32*(B*h) ≤ q →
  (δ*h ≤ r-l ∧ r-l < 8*(B*h)) ∨
  (r-l ≤ h/L^6 ∧ z-K ≤ score (densLaw f) (Ico l r) X ^ 2 ∧
    ∃ a d, p ≤ a ∧ d ≤ q ∧ (a,l) ∈ D ∧ (r,d) ∈ D ∧ δ*h ≤ l-a ∧ δ*h ≤ d-r)

theorem Setup.shape (S : Setup f g X α z b U w h L p q M B C)
    (hfit : NearMax w 1 (criterion α z X) D) (hB : 0 < B) :
    Shape f X D p q h L B (ShapeResidual.cutoff b M) z (7+slack α b) := by
  intro l r he t ht hl hr
  rcases lt_or_ge (r-l) (ShapeResidual.cutoff b M*h) with hs|hs
  · obtain ⟨hz,hw,ha⟩ := S.isolated hfit hB he ht hl hr hs
    exact .inr ⟨hw,hz,ha⟩
  have hh := mul_pos hB S.calibrated.pos
  exact .inl ⟨hs,S.good.upper S.price_pos hfit l r he t ht (by linarith) (by linarith)⟩

/-- A measurable exception for each deterministic enlarged tile.
The enlargement factor J and Lipschitz constant R are fixed before
taking the limit. All choices of price and fit share the event. -/
theorem uniform {ι : Type*} {u : Filter ι} {N : ι → ℕ} {V H W : ι → ℝ} {s : ℝ}
    (reg : Regime u N V H W) (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : Dens f g) (hfu : Slopes f b U) :
    ∃ B, 1 ≤ B ∧ ∀ J R : ℝ, 0 ≤ J → 0 ≤ R → ∃ δ > (0:ℝ), ∃ C > (0:ℝ),
    ∀ᶠ i in u, H i/V i^6 < δ*H i ∧ ∀ p q : ℝ,
      0 ≤ p → p ≤ q → q ≤ 1 → q-p ≤ J*H i → ShapeSeparation.Steep f p q s →
      (∀ x ∈ Icc p q, ∀ y ∈ Icc p q, |f x-f y| ≤ R*|x-y|) →
      ∃ E : Set (Fin (N i) → ℝ), MeasurableSet E ∧
        (iidLaw (densLaw f) (N i)).real E ≤ C/(V i)^6 ∧
        ∀ X ∉ E, ShapeWindow.Good f X α b U (W i) (H i) (V i) p q B C ∧
          ∀ {z : ℝ} {D : Bins}, z ∈ Icc (98/100*V i) (2*V i) →
            NearMax (W i) 1 (criterion α z X) D →
            Shape f X D p q (H i) (V i) B δ z (7+slack α b) := by
  obtain ⟨B,hB,h⟩ := ShapeWindow.uniform reg ha hb hu hs hf hfu
  refine ⟨B,hB,fun J R hJ hR => ?_⟩
  obtain ⟨C,hC,hgood⟩ := h J
  let M := 1+R*J
  refine ⟨ShapeResidual.cutoff b M,ShapeResidual.cutoff_pos hb M,C,hC,?_⟩
  filter_upwards [hgood,preparation reg hb hu M C J α,reg.pos_w] with i hgood hp hw
  obtain ⟨ready,hspan,hscale,hnoise,hmargin⟩ := hp
  refine ⟨hscale,?_⟩
  intro p q hp hpq hq hlen ht hlip
  have hm : 1 ≤ M := le_add_of_nonneg_right (mul_nonneg hR hJ)
  have hosc (x : ℝ) (hx : x ∈ Icc p q) (y : ℝ) (hy : y ∈ Icc p q) :
      |f x - f y| ≤ (M-1)*H i := by
    have hxy : |x-y| ≤ q-p := by
      rw [abs_le]
      constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    exact (hlip _ hx _ hy).trans ((mul_le_mul_of_nonneg_left (hxy.trans hlen) hR).trans_eq
      (by unfold M;ring))
  obtain ⟨E,hE,hP,hG⟩ := hgood p q hp hpq hq hlen ht
  refine ⟨E,hE,hP,fun X hx => ⟨hG X hx,?_⟩⟩
  intro z D hz hfit
  have S : Setup f g X α z b U (W i) (H i) (V i) p q M B C :=
    ⟨hf,hfu,hb,ha,hz,hw,hp,hq,hlen.trans hspan,hm,hosc,hG X hx,ready,hscale.le,hnoise,hmargin⟩
  exact S.shape hfit (zero_lt_one.trans_le hB)

end OracleCount.Penalised.Extreme.Fast.ShapeIsolate
