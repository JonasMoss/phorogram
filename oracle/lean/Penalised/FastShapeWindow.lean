module
public import Penalised.FastShapeLongNoise
public import Penalised.FastShapePairRate
public import Penalised.FastShapeUpper
import Mathlib.Tactic

/-! One measurable exception per sloping window for the short and long
score bounds, empirical heights and upper bound on fitted bin lengths.
The fit and the price can depend on the sample. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeWindow
open Real Set MeasureTheory Filter Topology ScanSampleRate ShapeSeparation

/-- Pointwise conditions on a successful window. The sharp pair estimate
allows the two outer endpoints to lie outside the window. -/
structure Good (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ)
    (α b U w h L p q B C : ℝ) : Prop where
  heights : ShapeHeight.Heights f X w b U (ShapeHeight.coeff b U 6)
  tight : ShapeLocalPair.Good (densLaw f) X w (h*L^3) p q
    (L+ShapePairRate.factor 5 b U*log L)
  cap : ShapePairRate.factor 5 b U*log L ≤ C*log L
  long : ∀ l r, p ≤ l → r ≤ q → h/L^6 ≤ r-l →
    score (densLaw f) (Ico l r) X^2 ≤ C*log L
  small : C*log L ≤ L/100
  upper : ∀ {z : ℝ} {D : Bins}, z ∈ Icc 0 (2*L) → NearMax w 1 (criterion α z X) D →
    ∀ l r, (l,r) ∈ D → ∀ t ∈ Icc l r, p ≤ t-3*(B*h) → t+3*(B*h) ≤ q →
    r-l < 8*(B*h)

section Pointwise
variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {α b U w h L p q B C : ℝ}

theorem Good.sharp (H : Good f X α b U w h L p q B C) :
    ShapeLocalPair.Good (densLaw f) X w (h*L^3) p q (L+C*log L) := by
  have ht := add_le_add_right H.cap L
  exact ⟨fun e hs hk => (H.tight.1 e hs hk).trans ht,
    fun l r hl hr hw hu => (H.tight.2 l r hl hr hw hu).trans ht⟩

theorem Good.pairs (H : Good f X α b U w h L p q B C) :
    ShapeLocalPair.Good (densLaw f) X w (h*L^3) p q (101/100*L) := by
  have ht : L+C*log L ≤ 101/100*L := by linarith only [H.small]
  exact ⟨fun e hs hk => (H.sharp.1 e hs hk).trans ht,
    fun l r hl hr hw hu => (H.sharp.2 l r hl hr hw hu).trans ht⟩

theorem Good.long_small (H : Good f X α b U w h L p q B C) :
    ∀ l r, p ≤ l → r ≤ q → h/L^6 ≤ r-l → score (densLaw f) (Ico l r) X^2 ≤ L/100 :=
  fun l r hl hr hw => (H.long l r hl hr hw).trans H.small

end Pointwise

/-- The length constant is fixed before the enlargement factor. For each
factor the probability constant and the starting index are uniform over all
eligible windows. No independence between the four estimates is required. -/
theorem uniform {ι : Type*} {u : Filter ι} {N : ι → ℕ} {L h w : ι → ℝ}
    {α b U s : ℝ} {f g : ℝ → ℝ}
    (reg : Regime u N L h w) (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : Dens f g) (hfu : Slopes f b U) :
    ∃ B, 1 ≤ B ∧ ∀ M : ℝ, ∃ C > (0:ℝ), ∀ᶠ i in u, ∀ p q : ℝ,
      0 ≤ p → p ≤ q → q ≤ 1 → q-p ≤ M*h i → Steep f p q s →
      ∃ E : Set (Fin (N i) → ℝ), MeasurableSet E ∧
        (iidLaw (densLaw f) (N i)).real E ≤ C/(L i)^6 ∧
        ∀ X ∉ E, Good f X α b U (w i) (h i) (L i) p q B C := by
  obtain ⟨B,hB,hupper⟩ := ShapeUpper.uniform reg ha hb hu hs
  refine ⟨B,hB,fun M => ?_⟩
  have hm : 0 < max M 1 := zero_lt_one.trans_le (le_max_right ..)
  obtain ⟨A,hA,h₁⟩ := hupper M
  obtain ⟨J,hJ,h₂⟩ := ShapeLongNoise.uniform_all reg hb hu hm
  obtain ⟨K,hK,h₃⟩ := ShapePairRate.windows reg hb (hb.trans_le hu) hm.le 5 hf hfu
  obtain ⟨P,hP,h₄⟩ := ShapeHeight.eventual_dens reg hb (hb.trans_le hu) 6
  let C := A+J+K+P+|ShapePairRate.factor 5 b U|
  have hsum : A+J+K+P ≤ C := le_add_of_nonneg_right (abs_nonneg _)
  have hcap : ShapePairRate.factor 5 b U ≤ C :=
    (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))
  have hlog : Tendsto (fun i => log (L i)/L i) u (𝓝 0) := by
    simpa only [Function.comp_def,rpow_one] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp reg.level)
  have hsmall := hlog.const_mul C
  rw [mul_zero] at hsmall
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [h₁,h₂,h₃,h₄,reg.pos,reg.cube,
    reg.h_zero.eventually (gt_mem_nhds zero_lt_one),
    reg.level.eventually (eventually_ge_atTop 1),
    hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/100))]
    with i h₁ h₂ h₃ h₄ hh hc hh₁ hL hi p q hp hpq hq hM ht
  have hL' := zero_lt_one.trans_le hL
  have hn : L i ≤ (N i : ℝ) := by
    rw [← hc]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hh.le hh₁.le)
  have hw := hM.trans (mul_le_mul_of_nonneg_right (le_max_left M 1) hh.le)
  obtain ⟨E,hE,pE,gE⟩ := h₁ hf hfu hp hpq hq hM ht
  obtain ⟨F,hF,pF,gF⟩ := h₂ hf hfu hp hpq hq hw
  obtain ⟨G,hG,pG,gG⟩ := h₃ p q hp hpq hq hw
  obtain ⟨pH,gH⟩ := h₄ hf hfu
  obtain ⟨R,hsub,hR,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp gE)
  let H := ShapeHeight.exceptional f (N i) (w i) b U 6
  let μ := iidLaw (densLaw f) (N i)
  have := hf.prob
  refine ⟨E ∪ F ∪ G ∪ H ∪ R,(((hE.union hF).union hG).union
    (ShapeHeight.exceptional_meas ..)).union hR,?_,?_⟩
  · have add {S T : Set (Fin (N i) → ℝ)} {a c : ℝ}
        (hs : μ.real S ≤ a) (ht : μ.real T ≤ c) : μ.real (S ∪ T) ≤ a+c :=
      (measureReal_union_le _ _).trans (add_le_add hs ht)
    have ph : μ.real H ≤ P/(L i)^6 := pH.trans (by gcongr)
    have pg : μ.real G ≤ K/(L i)^6 := pG
    refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_def (s := R),hnull,ENNReal.toReal_zero,add_zero]
    refine (add (add (add pE pF) pg) ph).trans ?_
    rw [← add_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hsum (by positivity)
  intro X hx
  simp only [mem_union,not_or] at hx
  obtain ⟨⟨⟨⟨xe,xf⟩,xg⟩,xh⟩,xr⟩ := hx
  refine ⟨gH X xh,gG X xg,mul_le_mul_of_nonneg_right hcap (log_nonneg hL),?_,?_,
    (not_not.mp (mt (@hsub X) xr)) xe⟩
  · intro l r hl hr hd
    exact (gF X xf l r hl hr hd).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hA,hK,hP,hsum]) (log_nonneg hL))
  change C*(log (L i)/L i) < 1/100 at hi
  rw [← mul_div_assoc,div_lt_iff₀ hL'] at hi
  linarith only [hi]

end OracleCount.Penalised.Extreme.Fast.ShapeWindow
