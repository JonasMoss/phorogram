module
public import Penalised.FastScanTile
public import Penalised.FastScanExternal
import Mathlib.Tactic

/-! Both bounds for the selected probability, with an arbitrary
coupling to the data. The remaining hypotheses concern deterministic
inclusions, ramp increments and the law of the motions. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanSelected
open MeasureTheory ProbabilityTheory Filter Topology Set Function Real
open ScanBlocks ScanReveal ScanTile ScanEnvelope ScanExternal OracleCount.Penalised.Local

variable {L x C B V : ℕ → ℝ} {c a b : ℝ}

theorem upper (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (hd : 16*cStar/c^2 < b) :
    ∀ᶠ n in atTop, ∀ {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
      {ι : Type} [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
      {ν : Measure Ξ} [IsFiniteMeasure ν] {f : Ω → Ξ × Path × Path},
    MeasurePreserving f μ (ν.prod (wiener.prod wiener)) →
    ∀ {T d δ A : ℝ} (ht : 0 < T), 0 < d → ∀ (o : ι → ℝ), (∀ i, 0 ≤ o i) →
    ∀ (E : ι → Set (Ξ × View)) (Y : ι → Set (Ξ × Path)),
    (∀ i, NullMeasurableSet (E i) (ν.prod (wiener.map (seen ht (o i))))) →
    (∀ i, NullMeasurableSet (Y i) (ν.prod wiener)) →
    (∀ i, ∀ y ∈ E i, good T (L n) (V n) y.2.2) →
    (∀ i, Moves d δ A (base ht (o i) (E i)) (Y i)) →
    Pairwise (Disjoint on Y) →
    ∀ {M N F G : Set Ω},
    M ⊆ (⋃ i, f ⁻¹' hits ht (L n) (x n) (o i) (C n) (B n) (E i)) ∪ F →
    (⋃ i, partialData f ⁻¹' Y i) ⊆ N ∪ G →
    μ.real M ≤ b * rare (x n) * ((μ.real N + μ.real G) / penalty d δ A) + μ.real F := by
  filter_upwards [upper_null_all hL hx hs hc hC hb hv hd]
    with n hn Ω Ξ mΩ mΞ ι hi μ hm ν hν f hf T d δ A ht hd' o ho E Y he hy hg hmove hdis M N F G hcov hforce
  have hp : 0 < b := lt_trans (by unfold cStar; positivity) hd
  refine ScanTile.upper hf hd' (mul_pos hp (exp_pos _)).le
    (fun i => base_nullMeas ht (o i) (he i))
    (fun i => hits_nullMeas ht _ _ _ _ _ (he i)) hy ?_ hmove hdis hcov hforce
  exact fun i => hn ν T (o i) ht (ho i) (E i) (he i) (hg i)


theorem lower (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (ha : 0 ≤ a) (hd : a < 16*cStar/c^2) :
    ∀ᶠ n in atTop, ∀ {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
      {ι : Type} [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
      {ν : Measure Ξ} [IsFiniteMeasure ν] {f : Ω → Ξ × Path × Path},
    MeasurePreserving f μ (ν.prod (wiener.prod wiener)) →
    ∀ {T d δ A : ℝ} (ht : 0 < T), 0 < d → ∀ (o : ι → ℝ), (∀ i, 0 ≤ o i) →
    ∀ (E : ι → Set (Ξ × View)) (Y : ι → Set (Ξ × Path)),
    (∀ i, NullMeasurableSet (E i) (ν.prod (wiener.map (seen ht (o i))))) →
    (∀ i, NullMeasurableSet (Y i) (ν.prod wiener)) →
    (∀ i, ∀ y ∈ E i, inside T (L n) (B n) (V n) y.2.2) →
    (∀ i, Moves d δ A (Y i) (base ht (o i) (E i))) →
    Pairwise (Disjoint on fun i => base ht (o i) (E i)) →
    ∀ {M N F G : Set Ω},
    N ⊆ (⋃ i, partialData f ⁻¹' Y i) ∪ G →
    (⋃ i, f ⁻¹' hits ht (L n) (x n) (o i) (C n) 0 (E i)) ⊆ M ∪ F →
    a * rare (x n) * (penalty d δ A * (μ.real N - μ.real G)) - μ.real F ≤ μ.real M := by
  filter_upwards [lower_null_all hL hx hs hc hC hb hv hd]
    with n hn Ω Ξ mΩ mΞ ι hi μ hm ν hν f hf T d δ A ht hd' o ho E Y he hy hg hmove hdis M N F G hcov hforce
  refine ScanTile.lower hf hd' (mul_nonneg ha (exp_pos _).le)
    (fun i => base_nullMeas ht (o i) (he i))
    (fun i => hits_nullMeas ht _ _ _ _ _ (he i)) hy ?_ ?_ hmove hdis hcov hforce
  · exact fun i => hn ν T (o i) ht (ho i) (E i) (he i) (hg i)
  exact fun i q hq => hq.1

end OracleCount.Penalised.Extreme.Fast.ScanSelected
