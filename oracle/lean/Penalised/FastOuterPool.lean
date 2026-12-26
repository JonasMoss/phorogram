module
public import Penalised.FastOuterJoint
public import Penalised.FastOuterNoise
public import Penalised.FastEventRamp
public import Penalised.FastScanSqueeze
import Mathlib.Tactic

/-! Transfer the two shift comparisons to the unconditional sample
law, allowing a separate failure set for each direction of the comparison.
The null exception may depend on the label set and the coupling. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterPool
open MeasureTheory Filter Topology Set Real Function ScanPooled ScanSlice ScanPhysical
open ScanHungarian ScanWinShift ScanTest ScanLowerShift ScanExternal ScanBlocks
open OracleCount.Penalised.Local hiding value

variable {n : ℕ} {I : Finset (Fin n)} {P : Measure (Input I.card)}
  {f D : ℝ → ℝ} {y h τ σ κ c L : ℝ} {s : ScanPooled.Setup f D y h τ σ κ c L n}

def extra (τ L : ℝ) := 8*(τ+2)/L^7

theorem extra_nonneg (s : ScanPooled.Setup f D y h τ σ κ c L n) : 0 ≤ extra τ L := by
  have ht := s.tile.length
  have hp := zero_lt_one.trans s.ready.large
  unfold extra
  positivity

theorem exceptional (k : Coupled s I P) (ht : 1 ≤ ScanCellScale.trim L) (F : Set (Fin n → ℝ)) (ok : Space I → Prop)
    (he : ∀ᵐ ω ∂joint f y h τ I P, readout f y h τ I ω ∉ F → ω ∉ miss s I →
      ω ∉ (OuterNoise.extra s I ∪ EventRamp.extra s I) → ok ω) :
    let μ := joint f y h τ I P
    ∃ G : Set (Space I), (∀ ω ∉ G, ok ω) ∧
      μ.real G ≤ μ.real (readout f y h τ I ⁻¹' F) + μ.real (miss s I) +
        extra τ L * μ.real univ := by
  have := s.dens.prob
  have := k.expmt.prob
  intro μ
  let H := (readout f y h τ I ⁻¹' F ∪ miss s I) ∪ (OuterNoise.extra s I ∪ EventRamp.extra s I)
  have h : ∀ᵐ ω ∂μ, ω ∉ H → ok ω := by
    filter_upwards [he] with ω hω hn
    exact hω (fun hh => hn (.inl (.inl hh))) (fun hh => hn (.inl (.inr hh)))
      (fun hh => hn (.inr hh))
  refine ⟨H ∪ {ω | ¬ok ω},fun ω hn => Classical.byContradiction fun ho => hn (.inr ho),?_⟩
  have heq : H ∪ {ω | ¬ok ω} =ᵐ[μ] H := by
    filter_upwards [h] with ω hω
    change (ω ∈ H ∨ ¬ ok ω) ↔ ω ∈ H
    exact ⟨fun h => h.elim id (fun hk => Classical.byContradiction fun hn => hk (hω hn)),Or.inl⟩
  rw [measureReal_congr heq]
  exact (measureReal_union_le ..).trans <|
    add_le_add (measureReal_union_le ..) (EventRamp.combined_extra_le k ht)

def Marked (W U : Path) (T o L x C B e σ : ℝ) :=
  ∃ t u k, ∃ S : Scores T,
    Approx S L x o e U ∧
    Compared S.proxy (ScanOutside.core o T W) L k e t ∧
    Near S L σ (S.marked t u) ∧
    u ∈ Icc (width L) (1/L^6) ∧ L*t.val ∈ Icc B (L*T-B) ∧ C ≤ k

def Empty (W U : Path) (T o L x C e σ : ℝ) :=
  ∃ t k, ∃ S : Scores T,
    Approx S L x o e U ∧
    Compared S.proxy (ScanOutside.core o T W) L k e t ∧
    Near S L σ (S.empty t) ∧ 0 ≤ k ∧ k ≤ C

def OnSample (s : ScanPooled.Setup f D y h τ σ κ c L n) (I : Finset (Fin n))
    (P : Measure (Input I.card)) (F : Set (Fin n → ℝ)) (ok : Space I → Prop) :=
  ∀ᵐ ω ∂joint f y h τ I P, readout f y h τ I ω ∉ F → ω ∉ miss s I →
    ω ∉ (OuterNoise.extra s I ∪ EventRamp.extra s I) → ok ω

variable {V x C B Z : ℕ → ℝ} {a b c₀ : ℝ}

theorem upper (hL : Tendsto V atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun i => x i / V i) atTop (𝓝 0)) (hc : 0 < c₀)
    (hC : Tendsto C atTop (𝓝 c₀)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun i => Z i / B i) atTop (𝓝 0))
    (hconst : 16*cStar/c₀^2 < b) (η : ℝ) :
    ∀ᶠ i in atTop, ∀ {n : ℕ} {f D : ℝ → ℝ} {y h τ σ κ c : ℝ}
      (s : ScanPooled.Setup f D y h τ σ κ c (V i) n)
      {T d δ A ε e tol r H R : ℝ} (ht : 0 < T), 0 < d → 0 ≤ δ → 0 < r → 0 ≤ ε →
    R ≤ ε → tol+3*e < η →
    ∀ {ι : Type} [Fintype ι] (o : ι → ℝ), (∀ j, 0 ≤ o j) →
    Pairwise (Disjoint on fun j => Ioo (o j) (o j+d+T+d)) →
    ∀ {M N F G : Set (Fin n → ℝ)}, NullMeasurableSet M (data f n) →
      NullMeasurableSet N (data f n) → NullMeasurableSet F (data f n) →
      NullMeasurableSet G (data f n) →
    (∀ I P, Coupled s I P →
      ∃ tab : Outside I → Table, Nonempty (ScanWinMeas.Params tab OuterParams.Param) ∧
        OnSample s I P G (fun ω =>
          ∃ p, ScanExposure.competitive (tab ω.1) (ScanTransfer.pair s.mesh τ ω.2).1 R p ∧
            (p ≠ none → readout f y h τ I ω ∈ N)) ∧
        OnSample s I P F (fun ω => readout f y h τ I ω ∈ M →
          let W := ScanTransfer.pair s.mesh τ ω.2
          ∃ j, (ω.1,W.1) ∈ ScanExternal.base ht (o j+d)
            (ScanExposure.upper tab (o j) T d δ ε r H A (V i) (Z i)) ∧
            Marked W.1 W.2 T (o j+d) (V i) (x i) (C i) (B i) e tol)) →
    let μ := data f n
    let hbad := ScanPooled.cost κ τ (V i) + extra τ (V i)
    μ.real M ≤ b * rare (x i-η) / ScanTile.penalty d (-δ) A *
      (μ.real N + μ.real G + hbad) + μ.real F + hbad + 2/(V i)^6 := by
  have hb' : 0 < b := lt_trans (by unfold cStar; positivity) hconst
  filter_upwards [ScanSqueeze.upper hL hx hs hc hC hb hv hconst η,
    (ScanCellScale.trim_top hL).eventually (eventually_ge_atTop 1)] with i hi htrim
    n f D y h τ σ κ c s T d δ A ε e tol r H R ht hd hδ hr he hR ht' ι hι o ho hdis
    M N F G hM hN hF hG hdata
  let m := b * rare (x i-η) / ScanTile.penalty d (-δ) A
  have hm : 0 ≤ m := by unfold m rare ScanTile.penalty; positivity
  have hext := extra_nonneg s
  have hp := upper_with s hM hN hF hG hm hext hext
  intro μ hbad
  rw [show μ.real N + μ.real G + hbad = μ.real N + μ.real G + ScanPooled.cost κ τ (V i) +
    extra τ (V i) by unfold hbad;ring,show hbad = ScanPooled.cost κ τ (V i) + extra τ (V i) from rfl,
    ← add_assoc _ (ScanPooled.cost κ τ (V i)) (extra τ (V i))]
  apply hp
  intro I P k
  have := s.dens.prob
  have := k.expmt.prob
  obtain ⟨tab,⟨param⟩,h₁,h₂⟩ := hdata I P k
  obtain ⟨g,hg,hg'⟩ := exceptional k htrim G _ h₁
  obtain ⟨f',hf,hf'⟩ := exceptional k htrim F _ h₂
  choose! p hsel hcut using hg
  let X := readout f y h τ I
  let ν := joint f y h τ I P
  have hu := hi k.motion ht hd hδ hr he hR ht' o ho hdis tab param
    (M := X ⁻¹' M) (N := X ⁻¹' N) (F := f') (G := g) (H := H) (A := A)
    p hsel hcut (by
      intro ω hω hn
      obtain ⟨j,hj,t,u,k,S,ht⟩ := hf ω hn hω
      exact ⟨j,t,u,k,S,hj,ht⟩)
  refine hu.trans ?_
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  have h₃ := mul_le_mul_of_nonneg_left hg' hm
  change m * _ + _ ≤ m * _ + _ + _ + _
  linarith only [h₃,hf']

theorem lower (hL : Tendsto V atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun i => x i / V i) atTop (𝓝 0)) (hc : 0 < c₀)
    (hC : Tendsto C atTop (𝓝 c₀)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun i => Z i / B i) atTop (𝓝 0))
    (ha : 0 ≤ a) (hconst : a < 16*cStar/c₀^2) (η : ℝ) :
    ∀ᶠ i in atTop, ∀ {n : ℕ} {f D : ℝ → ℝ} {y h τ σ κ c : ℝ}
      (s : ScanPooled.Setup f D y h τ σ κ c (V i) n)
      {T d δ A ε e tol : ℝ} (ht : 0 < T), 0 < d → 4*d ≤ T → 0 ≤ ε → tol+3*e ≤ η →
    ∀ {ι : Type} [Fintype ι] (o : ι → ℝ), (∀ j, 0 ≤ o j) →
    Pairwise (Disjoint on fun j => Ioo (o j) (o j+T)) →
    ∀ {M N F G : Set (Fin n → ℝ)}, NullMeasurableSet M (data f n) →
      NullMeasurableSet N (data f n) → NullMeasurableSet F (data f n) →
      NullMeasurableSet G (data f n) →
    (∀ I P, Coupled s I P →
      ∃ tab : Outside I → Table, Nonempty (ScanWinMeas.Params tab OuterParams.Param) ∧
        OnSample s I P G (fun ω => readout f y h τ I ω ∈ N →
          ∃ j, (ω.1,(ScanTransfer.pair s.mesh τ ω.2).1) ∈
            ScanSqueeze.inverse ht tab (o j) (V i) (B i) (Z i) ε d δ A) ∧
        OnSample s I P F (fun ω => readout f y h τ I ω ∉ M →
          let W := ScanTransfer.pair s.mesh τ ω.2
          ∀ j, (ω.1,W.1) ∈ ScanExternal.base ht (o j)
            (decisive tab (o j) T (V i) (B i) (Z i) ε) →
            Empty W.1 W.2 T (o j) (V i) (x i) (C i) e tol)) →
    let μ := data f n
    let hbad := ScanPooled.cost κ τ (V i) + extra τ (V i)
    a * rare (x i+η) * ScanTile.penalty d (-δ) A *
      (μ.real N - μ.real G - hbad - 2/(V i)^6) - μ.real F - hbad ≤ μ.real M := by
  filter_upwards [ScanSqueeze.lower hL hx hs hc hC hb hv ha hconst η,
    (ScanCellScale.trim_top hL).eventually (eventually_ge_atTop 1)] with i hi htrim
    n f D y h τ σ κ c s T d δ A ε e tol ht hd hw he ht' ι hι o ho hdis
    M N F G hM hN hF hG hdata
  let m := a * rare (x i+η) * ScanTile.penalty d (-δ) A
  have hm : 0 ≤ m := by unfold m rare ScanTile.penalty; positivity
  have hext := extra_nonneg s
  have hp := lower_with s hM hN hF hG hm hext hext
  intro μ hbad
  unfold hbad
  simp only [← sub_sub]
  apply hp
  intro I P k
  have := s.dens.prob
  have := k.expmt.prob
  obtain ⟨tab,⟨param⟩,h₁,h₂⟩ := hdata I P k
  obtain ⟨g,hg,hg'⟩ := exceptional k htrim G _ h₁
  obtain ⟨f',hf,hf'⟩ := exceptional k htrim F _ h₂
  let X := readout f y h τ I
  have hl := hi k.motion ht hd hw he ht' o ho hdis tab param
    (M := X ⁻¹' M) (N := X ⁻¹' N) (F := f') (G := g) (δ := δ) (A := A)
    (fun ω hω hn => hg ω hn hω) (fun j ω hj hω hn => hf ω hn hω j hj)
  refine le_trans ?_ hl
  rw [← mul_assoc]
  have h₃ := mul_le_mul_of_nonneg_left hg' hm
  change m * _ - _ - _ - _ ≤ m * _ - _
  linarith only [h₃,hf']

end OracleCount.Penalised.Extreme.Fast.OuterPool
