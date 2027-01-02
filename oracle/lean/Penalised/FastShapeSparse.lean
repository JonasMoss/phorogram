module
public import Penalised.FastShapeAbsorb
public import Penalised.FastShapeTile
import Mathlib.Tactic

/-! No concentration on exceptional tiles. The same global height event
and integrable remainder work for every subcollection of disjoint tiles.
The tile endpoints can be chosen after the sample has been observed. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeSparse
open MeasureTheory Filter Real Set Topology ShapePacking ScanSampleRate

variable {ι ι' : Type*} {n : ℕ} {X : Fin n → ℝ} {f g : ℝ → ℝ}
  {b U A M h w L α z K R T : ℝ} {D : Bins} {s : Finset ι} {p q : ι → ℝ}

def budget (b A M : ℝ) := 4+22*(ShapeResidual.drift b M*A)

theorem budget_ge (hb : 0 < b) (hA : 0 ≤ A) (M : ℝ) : 1 ≤ budget b A M := by
  unfold budget
  linarith only [mul_nonneg (ShapeResidual.drift_nonneg hb M) hA]

structure Tiles (f : ℝ → ℝ) (s : Finset ι) (p q : ι → ℝ) (h L A M : ℝ) : Prop where
  disjoint : (s : Set ι).PairwiseDisjoint (fun i => Ico (p i) (q i))
  left : ∀ i ∈ s, 0 ≤ p i
  right : ∀ i ∈ s, q i ≤ 1
  width : ∀ i ∈ s, q i - p i ≤ h*L^3
  regular : ∀ i ∈ s, (q i - p i ≤ A*h ∧
    ∀ x ∈ Icc (p i) (q i), ∀ y ∈ Icc (p i) (q i), |f x-f y| ≤ M*h) ∨
    ∀ x ∈ Icc (p i) (q i), ∀ y ∈ Icc (p i) (q i), f x = f y

def Controlled (f : ℝ → ℝ) (X : Fin n → ℝ) (D : Bins) (s : Finset ι) (p q : ι → ℝ)
    (b A M h L R : ℝ) : Prop :=
  let V := ShapeAbsorb.K (budget b A M)*(s.card + R/L)
  (((complete D s p q).card : ℝ) +
    L⁻¹ * (∑ e ∈ complete D s p q, square (densLaw f) X e) ≤ V) ∧
  (((meeting D s p q).card : ℝ) +
    L⁻¹ * (∑ e ∈ shorts (meeting D s p q) (h/L^6), square (densLaw f) X e) ≤ V)

theorem deterministic (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b)
    (ha : 0 ≤ α) (hA : 0 ≤ A) (hw : 0 < w)
    (hr : ShapeResidual.Ready n w K α b M h L)
    (hr₀ : ShapeResidual.Ready n w K α b 0 h L)
    (hu : 1/(b/2)^α ≤ L) (hg : ShapeHeight.Heights f X w b U K)
    (hp : ShapePairRate.Packing (densLaw f) w (h*L^3) T X R)
    (ht : T ∈ Icc 0 (101/100*L)) (hz : z ∈ Icc (98/100*L) (2*L))
    (hfit : NearMax w 1 (criterion α z X) D) (tiles : Tiles f s p q h L A M) :
    Controlled f X D s p q b A M h L R := by
  have hJ := budget_ge hb hA M
  have hδ := ShapeResidual.drift_nonneg hb M
  have hδ' := mul_nonneg hδ hA
  have htile : ShapeAbsorb.TileBound (densLaw f) X D s p q (budget b A M) L := by
    intro i hi
    have hl := tiles.left i hi
    have hq := tiles.right i hi
    rcases tiles.regular i hi with ⟨hw',hm⟩|hflat
    · exact ShapeTile.bound hr hf hs hg ha hb hw hz hfit hl hq hm hδ'
        ((mul_le_mul_of_nonneg_left hw' hδ).trans_eq (mul_assoc ..).symm) hu
    exact ShapeTile.bound hr₀ hf hs hg ha hb hw hz hfit hl hq
      (fun x hx y hy => by rw [hflat _ hx _ hy,sub_self,abs_zero,zero_mul]) hδ'
      (by simpa [ShapeResidual.drift] using
        (show 0 ≤ ShapeResidual.drift b M*A*h from mul_nonneg hδ' hr.pos.le)) hu
  have hL : 1 ≤ L := by linarith [hr.level]
  have hv : h/L^6 ≤ h*L^3 :=
    (div_le_self hr.pos.le (one_le_pow₀ hL)).trans (le_mul_of_one_le_right hr.pos.le (one_le_pow₀ hL))
  exact ⟨ShapeAbsorb.complete_bound hfit.valid hJ hr.level ht.1 ht.2 hp tiles.disjoint tiles.width htile,
    ShapeAbsorb.meeting_bound hfit.valid hJ hr.level ht.1 ht.2 hp tiles.disjoint tiles.width hv htile⟩

/-- The global remainder is integrable with any prescribed inverse
power of L. The height event has any prescribed polynomial confidence.
No selection, tile family or price is fixed in advance. -/
theorem uniform {u : Filter ι'} {N : ι' → ℕ} {V H W : ι' → ℝ}
    (reg : Regime u N V H W) (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b)
    (hu : b ≤ U) (ha : 0 ≤ α) (A M : ℝ) (hA : 0 ≤ A) (k j : ℕ) (τ : Type*) :
    ∃ C > (0:ℝ), ∀ᶠ i in u, ∃ E : Set (Fin (N i) → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) (N i)).real E ≤ C/(N i:ℝ)^k ∧
      ∃ R : (Fin (N i) → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧
      Integrable R (iidLaw (densLaw f) (N i)) ∧
      (∫ X, R X ∂iidLaw (densLaw f) (N i)) ≤ C/(H i * V i^(j+1)) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) (N i), X ∉ E →
        ShapeHeight.Heights f X (W i) b U (ShapeHeight.coeff b U k) ∧
        ∀ {z : ℝ} {D : Bins}, z ∈ Icc (98/100*V i) (2*V i) →
        NearMax (W i) 1 (criterion α z X) D →
        ∀ {s : Finset τ} {p q : τ → ℝ}, Tiles f s p q (H i) (V i) A M →
          Controlled f X D s p q b A M (H i) (V i) (R X) := by
  have hU := hb.trans_le hu
  have hk := (ShapeHeight.coeff_pos hb hU k).le
  obtain ⟨C₁,hC₁,hE⟩ := ShapeHeight.eventual_dens reg hb hU k
  obtain ⟨C₂,hC₂,hR⟩ := ShapePairRate.global_bound reg hb hU j hf hs
  let c := ShapePairRate.factor j b U
  have hc : 0 ≤ c := by unfold c ShapePairRate.factor ShapePairRate.bound; positivity
  have hlog : Tendsto (fun i => log (V i)/V i) u (𝓝 0) := by
    simpa only [Function.comp_def,rpow_one] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp reg.level)
  have ht := hlog.const_mul c
  rw [mul_zero] at ht
  refine ⟨C₁+C₂,by positivity,?_⟩
  filter_upwards [hE,hR,reg.pos_w,ShapeResidual.eventually_ready reg hb hk M α,
    ShapeResidual.eventually_ready reg hb hk 0 α,
    reg.level.eventually (eventually_ge_atTop (1/(b/2)^α)),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/100))] with i hE hR hw hr hr₀ he hsmall
  have hL : 1 ≤ V i := by linarith [hr.level]
  have hl := zero_lt_one.trans_le hL
  have hh := hr.pos
  change c*(log (V i)/V i) < 1/100 at hsmall
  rw [← mul_div_assoc,div_lt_iff₀ hl] at hsmall
  have ht' : V i+c*log (V i) ∈ Icc 0 (101/100*V i) :=
    ⟨add_nonneg hl.le (mul_nonneg hc (log_nonneg hL)),by linarith⟩
  obtain ⟨hP,hG⟩ := hE hf hs
  obtain ⟨R,hpos,hi,hint,hpack⟩ := hR
  refine ⟨ShapeHeight.exceptional f (N i) (W i) b U k,ShapeHeight.exceptional_meas ..,
    hP.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hC₂.le) (by positivity)),
    R,hpos,hi,hint.trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC₁.le) (by positivity)),?_⟩
  filter_upwards [hpack] with X hpack hx
  refine ⟨hG X hx,?_⟩
  intro z D hz hfit s p q htiles
  exact deterministic hf hs hb ha hA hw hr hr₀ he (hG X hx) hpack ht' hz hfit htiles

end OracleCount.Penalised.Extreme.Fast.ShapeSparse
