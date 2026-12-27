module
public import Penalised.FastSlopeSumRunKeep
import Mathlib.Tactic

/-! Trim the boundary strips and test the tilted and untilted scans with arbitrarily tight selectors. See oracle/notes/response-profile.md, Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumRunCore
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumBounds SlopeSumFit SlopeSumSelector SlopeSumKeep SlopeSumCapMean SlopeSumRunKeep SlopeSumActive SlopeSumSandwich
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
variable {J : ℝ} {B₀ : ℝ} {P₀ : ℝ} {F₁ F₂ F₃ F₄ : (Fin n → ℝ) → Bins}

abbrev inner (f : ℝ → ℝ) (E : Set (Fin n → ℝ)) (x h L M : ℝ)
    (F : (Fin n → ℝ) → Bins) := SlopeSumRunTrim.rate (ScanPooled.data f n) E x h L M F

/-- It suffices to test a pair of accurate selectors on opposite sides of
each positive surcharge. The exterior strips may have any fixed width. -/
structure Tests (f : ℝ → ℝ) (S : Bins) (α γ U : ℝ) (N : ℕ → ℕ) (A W V Z : ℕ → ℝ)
    (K v c : ℝ) (I : (i : ℕ) → ℝ → Set (Fin (N i) → ℝ)) : Prop where
  upper : ∃ M ≥ (0:ℝ), ∃ B > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ i in atTop,
    ∀ x, Interior S (W i) (V i) x → ∀ q ∈ Icc 0 (V i),
    live α U (V i) (Z i) q c → ∀ F,
    Pick (ScanPooled.data f (N i)) f α γ (A i) (W i) (V i) K (Z i) v q x 1 F →
    inner f (I i x) x (W i) (V i) M F ≤
      B*exp (-b*q)*PressurePair.width γ f S Z V i/V i + B/(V i)^3
  matchAt : ∀ q > (0:ℝ), ∀ η > (0:ℝ), ∃ d ∈ Ioo 0 q, ∃ M ≥ (0:ℝ),
    ∀ᶠ i in atTop, ∀ x, Interior S (W i) (V i) x → live α U (V i) (Z i) q c →
    ∃ F G, Pick (ScanPooled.data f (N i)) f α γ (A i) (W i) (V i) K (Z i) v (q-d) x (1/V i) F ∧
      Pick (ScanPooled.data f (N i)) f α γ (A i) (W i) (V i) K (Z i) 0 (q+d) x (1/V i) G ∧
      V i*(inner f (I i x) x (W i) (V i) M F - inner f (I i x) x (W i) (V i) M G) ≤
        η*PressurePair.width γ f S Z V i

theorem bracket (hf : H1Density f)
    (H : Site n k f α γ w h L p v x) (H₀ : Site n k f α γ w h L p 0 x)
    (hp : p ∈ Icc L (2*L)) (hk : 0 ≤ K) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hE : MeasurableSet E)
    (hg : ∀ Y ∈ E, SlopeSumRunEvent.Geometry f Y α γ w h L K x δ R T c)
    {d : ℝ} (hd : d ∈ Ioo 0 q) (hq : q+d ≤ c*log L)
    (h₁ : Pick (ScanPooled.data f n) f α γ w h L K p v q x 1 F₁)
    (h₂ : Pick (ScanPooled.data f n) f α γ w h L K p 0 q x 1 F₂)
    (h₃ : Pick (ScanPooled.data f n) f α γ w h L K p v (q-d) x (1/L) F₃)
    (h₄ : Pick (ScanPooled.data f n) f α γ w h L K p 0 (q+d) x (1/L) F₄) :
    L*(SlopeSumActive.count f E h L F₁ - SlopeSumActive.count f E h L F₂) ≤
      L*(inner f E x h L M F₃ - inner f E x h L M F₄) + (4/d+2*(1+M/δ))/L^3 := by
  have := hf.prob
  have hL : 1 ≤ L := by linarith only [H.safe.level]
  have hl := zero_lt_one.trans_le hL
  have ht := one_div_le_one_div_of_le zero_lt_one hL
  rw [div_one] at ht
  have hq₁ : q-d ∈ Icc 0 (c*log L) := ⟨sub_nonneg.mpr hd.2.le,by linarith [hd.1]⟩
  have hq₂ : q+d ∈ Icc 0 (c*log L) := ⟨by linarith [hd.1,hd.2],hq⟩
  have hleft := scaled H hk E (sub_lt_self q hd.1) h₃ h₁ ht le_rfl
  have hright := scaled H₀ hk E (lt_add_of_pos_right q hd.1) h₂ h₄ le_rfl ht
  rw [sub_sub_cancel] at hleft
  rw [add_sub_cancel_left] at hright
  have hu := (SlopeSumRunTrim.difference H (relax h₃ ht) hp hq₁ hδ hE hg hM).2
  have hv := (SlopeSumRunTrim.difference H₀ (relax h₄ ht) hp hq₂ hδ hE hg hM).1
  have heq : (4/d+2*(1+M/δ))/L^3 = 2*(2/(d*L^3))+L*(2*(1+M/δ)/L^4) := by
    have := hd.1
    field_simp
    ring
  rw [heq]
  unfold SlopeSumActive.count inner
  linarith only [hleft,hright,mul_le_mul_of_nonneg_left hu hl.le,mul_le_mul_of_nonneg_left hv hl.le]


theorem rare (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S l U)
    (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop) (hv : |v| ≤ 1) (hK : 0 ≤ K)
    (hT : 0 < T) (hc : 0 < c) (hd : 0 < δ)
    (H : Retained f S α γ U N A W V K I T c δ R B₀ J)
    (h : Tests f S α γ U N A W V Z K v c I) :
    Rare f S α γ U N A W V Z K v := by
  have := hf.prob
  obtain ⟨_,hm⟩ := MarkedPieces.model hf P
  have hu := P.pos.trans_le hm.ordered
  have hD := SlopeSumTest.width hf P hs γ Z V
  have ht := SlopeSumKeep.sites reg hf P ha hg hp hv
  have hz := SlopeSumKeep.prices reg.level hp ho
  obtain ⟨M,hM,B,hB,b,hb,hupper⟩ := h.upper
  refine ⟨I,T,hT,c,hc,B+2*(1+M/δ),by positivity,b,hb,H.full,H.clear,?_,?_⟩
  · filter_upwards [ht,hz,H.full,H.shape,hupper,reg.level.eventually (eventually_ge_atTop 1)]
      with i hi hprice hfull hgeo hupp hL x hx q hq hactive F hF
    obtain ⟨_,J',_⟩ := hi x hx
    have hq' := (SlopeSumActive.range hu hprice.1 hq.1 hactive).2.le
    have hdif := (SlopeSumRunTrim.difference J' hF hprice ⟨hq.1,hq'⟩ hd (hfull x hx).1
      (fun Y hY => (hgeo x hx Y hY).1) hM).2
    have hl := zero_lt_one.trans_le hL
    have hpos := zero_lt_one.trans_le (hD i)
    have hab : B ≤ B+2*(1+M/δ) := le_add_of_nonneg_right (by positivity)
    have h₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hab (exp_pos (-b*q)).le) hpos.le) hl.le
    have h₂ := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*(1+M/δ))
      (by positivity) (pow_le_pow_right₀ hL (by decide : 3 ≤ 4))
    have h₃ := hupp x hx q hq hactive F hF
    unfold SlopeSumActive.count
    unfold inner at h₃
    rw [add_div B (2*(1+M/δ))]
    linarith only [hdif,h₁,h₂,h₃]
  intro q hq η hη
  obtain ⟨d,hdi,M,hM,hmatch⟩ := h.matchAt q hq (η/2) (by positivity)
  have hsmall := (tendsto_const_nhds (x := 4/d+2*(1+M/δ))).div_atTop
    ((tendsto_pow_atTop (α := ℝ) (by decide : 3 ≠ 0)).comp reg.level)
  have hmax := (tendsto_log_atTop.comp reg.level).const_mul_atTop
    (by positivity : 0 < c*U^α)
  filter_upwards [ht,hz,H.full,H.shape,hmatch,hmax.eventually (eventually_ge_atTop (q+d)),
    hsmall.eventually (gt_mem_nhds (by positivity : 0 < η/2))]
    with i hi hprice hfull hgeo hj hr hsmall' x hx hactive F G hF hG
  obtain ⟨_,J',J₀⟩ := hi x hx
  obtain ⟨F',G',hF',hG',hcomp⟩ := hj x hx hactive
  have htest := bracket hf J' J₀ hprice hK hd hM (hfull x hx).1
    (fun Y hY => (hgeo x hx Y hY).1) hdi hr hF hG hF' hG'
  have h₁ := hsmall'.le.trans (le_mul_of_one_le_right (half_pos hη).le (hD i))
  simp only [Function.comp_apply] at h₁
  linarith only [h₁,hcomp,htest]


/-- Test a constructed family of retained events. -/
def InteriorTests (f : ℝ → ℝ) (S : Bins) (α γ U : ℝ) (N : ℕ → ℕ) (A W V Z : ℕ → ℝ)
    (v : ℝ) :=
  ∃ᶠ K in atTop, ∃ I, ∃ T > (0:ℝ), ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∃ R M J : ℝ,
    Retained f S α γ U N A W V K I T c δ R M J ∧ Tests f S α γ U N A W V Z K v c I

theorem reduce (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S l U)
    (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop) (hv : |v| ≤ 1)
    (h : InteriorTests f S α γ U N A W V Z v) :
    ∃ᶠ K in atTop, Rare f S α γ U N A W V Z K v := by
  apply (Frequently.and_eventually h (eventually_ge_atTop (0:ℝ))).mono
  rintro K ⟨⟨I,T,hT,c,hc,δ,hd,R,M,J,hI,ht⟩,hk⟩
  exact rare reg hf P hs ha hg hp ho hv hk hT hc hd hI ht

open AttainedPrice AttainedInfimum AttainedFamily

theorem optimal {F : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}
    (r : Family N V W A f α F) (hf : H1Density f) (P : Conditions f D S l U)
    (hs : S.Nonempty) (hg : 0 ≤ γ)
    (hpos : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (fun i => y i/V i) atTop (𝓝 1) → Tendsto (LocateProbe.offset y V) atTop atTop →
      ∀ a ∈ Ioc (0:ℝ) 1, InteriorTests f S α γ U N A W V y a)
    (hneg : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (LocatePrice.correction y V) atTop (𝓝 (star γ f S)) →
      ∀ a ∈ Ioc (0:ℝ) 1, InteriorTests f S α γ U N A W V y (-a))
    (hz : ∀ᶠ i in atTop, 0 ≤ Z i) :
    Tendsto (scaledGap γ f W V F Z) atTop (𝓝 0) ↔
      Tendsto (LocatePrice.correction Z V) atTop (𝓝 (star γ f S)) := by
  refine SlopeSumLongMean.optimal r hf P hs hg ?_ ?_ hz
  · intro y hn hp ho a ha
    exact reduce r.reg hf P hs r.power hg hp ho (by rw [abs_of_pos ha.1];exact ha.2)
      (hpos y hn hp ho a ha)
  intro y hn hc a ha
  obtain ⟨hp,ho⟩ := AttainedPrice.shift r.reg.level hc
  exact reduce r.reg hf P hs r.power hg hp ho (by rw [abs_neg,abs_of_pos ha.1];exact ha.2)
    (hneg y hn hc a ha)

end OracleCount.Penalised.Extreme.Fast.SlopeSumRunCore
