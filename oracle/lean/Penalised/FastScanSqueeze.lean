module
public import Penalised.FastScanSource
public import Penalised.FastScanWinMeas
public import Penalised.FastScanSelected
public import Penalised.FastScanTest
public import Penalised.FastScanExposure
import Mathlib.Tactic

/-! Local selection bounds for the two-anchor score. The empirical
fit is read only on the original coupling. The translated tests are
defined entirely in terms of the motion and auxiliary data. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanSqueeze
open MeasureTheory Filter Topology Set Real Function ScanTile ScanWinShift ScanMove
open ScanBlocks ScanReveal ScanTest ScanLowerShift ScanSource ScanExternal
open OracleCount.Penalised.Local hiding value

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {L x C B V : ℕ → ℝ} {a b c η : ℝ}

/-- The lower event need not be chosen on the space of observations.
Its inverse image under the shift is taken in the marginal law. -/
def inverse {T : ℝ} (ht : 0 < T) (D : Ξ → Table) (o L B V ε d δ A : ℝ) :=
  source (o+d) (o+T-2*d) d (-δ) A
    (base ht o (decisive D o T L B V ε))

omit [MeasurableSpace Ξ] in
theorem mem_inverse {T o d δ l r H ε R ζ K A : ℝ} (ht : 0 < T) (ho : 0 ≤ o)
    (hd : 0 < d) (hr : 0 < r) (hl : 0 ≤ l) (hδ : 0 ≤ δ)
    {D : Ξ → Table} {i : Ξ} {W : Path} (h : candidate (D i) W o T d δ r H ε R ζ)
    (h₁ : W o - W (loc ht o W) ≤ K)
    (h₂ : W (o+T) - W (loc ht o W) ≤ K)
    (h₃ : |W (o+d+d)-W (o+d)| ≤ A ∧ |W (o+T-2*d+d)-W (o+T-2*d)| ≤ A) :
    (i,W) ∈ inverse ht D o l (l*d) (√l*(K+δ)) ε d δ A :=
  ⟨to_decisive ht ho hd hr hl hδ h h₁ h₂,h₃⟩


theorem lower (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0))
    (ha : 0 ≤ a) (hconst : a < 16*cStar/c^2) (η : ℝ) :
    ∀ᶠ n in atTop, ∀ {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
      {ι : Type} [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
      {ν : Measure Ξ} [IsFiniteMeasure ν] {f : Ω → Ξ × Path × Path},
    MeasurePreserving f μ (ν.prod (wiener.prod wiener)) →
    ∀ {T d δ A ε e σ : ℝ} (ht : 0 < T), 0 < d → 4*d ≤ T → 0 ≤ ε → σ+3*e ≤ η →
    ∀ (o : ι → ℝ), (∀ i, 0 ≤ o i) →
    Pairwise (Disjoint on fun i => Ioo (o i) (o i+T)) →
    ∀ (D : Ξ → Table) {P : Type*} [MeasurableSpace P] [StandardBorelSpace P],
    ScanWinMeas.Params D P →
    let E := fun i => decisive D (o i) T (L n) (B n) (V n) ε
    ∀ {M N F G : Set Ω},
    (∀ ω ∈ N, ω ∉ G → ∃ i, partialData f ω ∈
      inverse ht D (o i) (L n) (B n) (V n) ε d δ A) →
    (∀ i ω, partialData f ω ∈ base ht (o i) (E i) →
      ω ∉ M → ω ∉ F → ∃ t k, ∃ S : Scores T,
      Approx S (L n) (x n) (o i) e (f ω).2.2 ∧
      Compared S.proxy (ScanOutside.core (o i) T (f ω).2.1) (L n) k e t ∧
      Near S (L n) σ (S.empty t) ∧ 0 ≤ k ∧ k ≤ C n) →
    a * rare (x n+η) * (penalty d (-δ) A * (μ.real N - μ.real G)) - μ.real F ≤ μ.real M := by
  have hs' : Tendsto (fun n => (x n+η)/L n) atTop (𝓝 0) := by
    simp only [add_div]
    simpa only [add_zero] using hs.add ((tendsto_const_nhds (x := η)).div_atTop hL)
  filter_upwards [ScanSelected.lower hL (tendsto_atTop_add_const_right _ η hx)
    hs' hc hC hb hv ha hconst] with n hn Ω Ξ mΩ mΞ bΞ ι hi μ hμ ν hν f hf T d δ A ε e σ ht hd hw he hη
    o ho hdis D P mP sP param E M N F G hcov hforce
  have hE (i : ι) : NullMeasurableSet (E i) (ν.prod (wiener.map (seen ht (o i)))) :=
    ScanWinMeas.decisive_null param ..
  have hh (i : ι) : o i+d+d ≤ o i+T-2*d := by linarith
  let Y := fun i => inverse ht D (o i) (L n) (B n) (V n) ε d δ A
  refine hn hf ht hd o ho E Y hE
    (fun i => source_null (add_nonneg (ho i) hd.le) hd (hh i) (-δ) A
      (base_nullMeas ht _ (hE i)))
    (fun _ _ h => h.2.2.1)
    (fun i => source_moves (add_nonneg (ho i) hd.le) (hh i) ..)
    (ScanLowerShift.disjoint ht ho D _ _ _ he hdis) ?_ (force_mark ht hη hforce)
  intro ω hω
  by_cases h : ω ∈ G
  · exact .inr h
  exact .inl (mem_iUnion.mpr (hcov ω hω h))


theorem upper (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0))
    (hconst : 16*cStar/c^2 < b) (η : ℝ) :
    ∀ᶠ n in atTop, ∀ {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
      {ι : Type} [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
      {ν : Measure Ξ} [IsFiniteMeasure ν] {f : Ω → Ξ × Path × Path},
    MeasurePreserving f μ (ν.prod (wiener.prod wiener)) →
    ∀ {T d δ A ε e σ r H R : ℝ} (ht : 0 < T), 0 < d → 0 ≤ δ → 0 < r → 0 ≤ ε →
    R ≤ ε → σ+3*e < η →
    ∀ (o : ι → ℝ), (∀ i, 0 ≤ o i) →
    Pairwise (Disjoint on fun i => Ioo (o i) (o i+d+T+d)) →
    ∀ (D : Ξ → Table) {P : Type*} [MeasurableSpace P] [StandardBorelSpace P],
    ScanWinMeas.Params D P →
    let E := fun i => ScanExposure.upper D (o i) T d δ ε r H A (L n) (V n)
    ∀ {M N F G : Set Ω} (p : Ω → Option (ℝ × Anchor)),
    (∀ ω ∉ G, ScanExposure.competitive (D (f ω).1) (f ω).2.1 R (p ω)) →
    (∀ ω ∉ G, p ω ≠ none → ω ∈ N) →
    (∀ ω ∈ M, ω ∉ F → ∃ i t u k, ∃ S : Scores T,
      partialData f ω ∈ base ht (o i+d) (E i) ∧
      Approx S (L n) (x n) (o i+d) e (f ω).2.2 ∧
      Compared S.proxy (ScanOutside.core (o i+d) T (f ω).2.1) (L n) k e t ∧
      Near S (L n) σ (S.marked t u) ∧
      u ∈ Icc (width (L n)) (1/(L n)^6) ∧
      L n*t.val ∈ Icc (B n) (L n*T-B n) ∧ C n ≤ k) →
    μ.real M ≤ b * rare (x n-η) * ((μ.real N + μ.real G) / penalty d (-δ) A) + μ.real F := by
  have hs' : Tendsto (fun n => (x n-η)/L n) atTop (𝓝 0) := by
    simp only [sub_div]
    simpa only [sub_zero] using hs.sub ((tendsto_const_nhds (x := η)).div_atTop hL)
  have hx' : Tendsto (fun n => x n-η) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-η) hx
  filter_upwards [ScanSelected.upper hL hx' hs' hc hC hb hv hconst]
    with n hn Ω Ξ mΩ mΞ bΞ ι hi μ hμ ν hν f hf T d δ A ε e σ r H R ht hd hδ hr he hR hη
    o ho hdis D P mP sP param E M N F G p hsel hN hcov
  refine hn hf ht hd (fun i => o i+d) (fun i => add_nonneg (ho i) hd.le) E
    (fun i => strict D (Ioo (o i) (o i+d+T+d)) ε)
    (fun i => ScanExposure.upper_nullMeas (ScanWinMeas.revealed_null param ..) _ _)
    (fun i => ScanWinMeas.strict_null param measurableSet_Ioo ε) (fun _ _ h => h.2)
    (fun i => ScanExposure.moves ht (ho i) hd hr hδ D ε H A (L n) (V n))
    (pairwise_strict D he hdis) (cover_mark ht hη hcov)
    (ScanExposure.upper_force hR hsel hN)

end OracleCount.Penalised.Extreme.Fast.ScanSqueeze
