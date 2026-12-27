module
public import Penalised.FastSlopeSumActive
import Mathlib.Tactic

/-! Combine the short-count tests with the all-long response, retaining the expected differences on exceptional samples. See oracle/notes/response-profile.md, From regular tiles to the proposed price. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumResponse
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumEnvelope ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumBounds SlopeSumFit SlopeSumMarked SlopeSumClip SlopeSumFree SlopeSumTrial SlopeSumTileSplit SlopeSumTileBound SlopeSumInsertion PressureValue OuterCode SlopeSumOffer SlopeSumCap AttainedPrice AttainedInfimum AttainedFamily SlopeSumCapMean SlopeSumSelector SlopeSumKeep SlopeSumSelectorTilt SlopeSumActive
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

def extra (f : ℝ → ℝ) (n : ℕ) (α γ w h L K p v x : ℝ) :=
  cleanMean f n α γ w h L K p v x -
    ∫ Y, SlopeSumValue.optimum f α γ h L p v x Y ∂ScanPooled.data f n

def Long (f : ℝ → ℝ) (S : Bins) (α γ : ℝ) (N : ℕ → ℕ) (A W V Z : ℕ → ℝ) (K v : ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ x, Interior S (W i) (V i) x →
    V i * (extra f (N i) α γ (A i) (W i) (V i) K (Z i) v x -
           extra f (N i) α γ (A i) (W i) (V i) K (Z i) 0 x) ≤
      tileWidth (W i) (V i) * (ε * PressurePair.width γ f S Z V i)

theorem patch (J : Site n k f α γ w h L p v x) (J₀ : Site n k f α γ w h L p 0 x)
    (hf : H1Density f) (hk : K ∈ Icc (0:ℝ) L)
    (hE : MeasurableSet E) (ht : (ScanPooled.data f n).real Eᶜ ≤ T/L^9)
    (hc : L * |(avg f n α γ w h L K p v L x - avg f n α γ w h L K p 0 L x) -
      (cleanMean f n α γ w h L K p v x - cleanMean f n α γ w h L K p 0 x)| ≤
      tileWidth h L * (2*M/L)) :
    L * (SlopeSumCapMean.mean f n α γ w h L K p v x -
         SlopeSumCapMean.mean f n α γ w h L K p 0 x) ≤
    L * (SlopeSumActive.drop E f α γ w h L K p v x - SlopeSumActive.drop E f α γ w h L K p 0 x) +
    L * (extra f n α γ w h L K p v x - extra f n α γ w h L K p 0 x) +
    tileWidth h L * (2*(T+M)/L) := by
  have hl : 0 ≤ L := by linarith [J.safe.level]
  have h₁ := SlopeSumKeep.difference J J₀ hf hk hE ht 0
  have h₂ := SlopeSumKeep.difference J J₀ hf hk hE ht L
  have h₃ := (mul_le_mul_of_nonneg_left (le_abs_self _) hl).trans h₁
  have h₄ := (mul_le_mul_of_nonneg_left (neg_le_abs _) hl).trans h₂
  have h₅ := (mul_le_mul_of_nonneg_left (le_abs_self _) hl).trans hc
  unfold SlopeSumCapMean.mean SlopeSumActive.drop extra
  simp only [div_eq_mul_inv] at h₃ h₄ h₅ ⊢
  linarith only [h₃,h₄,h₅]

theorem stable (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop)
    (hk : 0 ≤ K) (hv : |v| ≤ 1)
    (hr : Rare f S α γ U N A W V Z K v)
    (hl : Long f S α γ N A W V Z K v) :
    Stable f S α γ N A W V Z K v := by
  obtain ⟨I,T,_,hI,hd⟩ := SlopeSumActive.integrate reg hf P hs ha hg hp hk hv hr
  obtain ⟨M,_,hM⟩ := SlopeSumSelectorTilt.uniform reg hf P hs ha hg hk
  have ht : Tendsto (fun i => 2*(T+M)/V i) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := 2*(T+M))).div_atTop reg.level
  intro ε he
  have he' : 0 < ε/3 := by positivity
  filter_upwards [hI,hd _ he',hl _ he',hM,sites reg hf P ha hg hp hv,
    SlopeSumKeep.prices reg.level hp ho,reg.level.eventually (eventually_ge_atTop K),
    ht.eventually (gt_mem_nhds he')] with i hi hj hl' hm hsite hz hK ht' x hx
  obtain ⟨_,J,J₀⟩ := hsite x hx
  obtain ⟨e,he,hu,hw⟩ := hx
  have hx : Interior S (W i) (V i) x := ⟨e,he,hu,hw⟩
  obtain ⟨hE,hprob⟩ := hi x hx
  have h₁ := patch J J₀ hf ⟨hk,hK⟩ hE hprob (hm e he x hu hw _ hz _ hv)
  have ht₁ : 0 ≤ tileWidth (W i) (V i) := by
    have := J.safe.small.1
    unfold tileWidth
    positivity
  have ht₂ := mul_le_mul_of_nonneg_left (ht'.le.trans
    (le_mul_of_one_le_right he'.le (SlopeSumTest.width hf P hs γ Z V i))) ht₁
  linarith only [h₁,hj x hx,hl' x hx,ht₂]


def Inputs (f : ℝ → ℝ) (S : Bins) (α γ U : ℝ) (N : ℕ → ℕ) (A W V Z : ℕ → ℝ) (v : ℝ) :=
  ∃ᶠ K in atTop, Rare f S α γ U N A W V Z K v ∧ Long f S α γ N A W V Z K v

theorem small (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop) (hv : |v| ≤ 1)
    (h : Inputs f S α γ U N A W V Z v) :
    SlopeSumGain.Small f S α γ N A W V Z v := by
  obtain ⟨K,⟨hr,hl⟩,hk,hs'⟩ := (Frequently.and_eventually h
    ((eventually_ge_atTop (0:ℝ)).and (SlopeSumCapMean.small reg hf P hs ha hg))).exists
  exact hs' Z hp v hv (stable reg hf P hs ha hg hp ho hk hv hr hl)

theorem optimal {F : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}
    (r : Family N V W A f α F) (hf : H1Density f) (P : Conditions f D S l U)
    (hs : S.Nonempty) (hg : 0 ≤ γ)
    (hpos : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (fun i => y i/V i) atTop (𝓝 1) → Tendsto (LocateProbe.offset y V) atTop atTop →
      ∀ a ∈ Ioc (0:ℝ) 1, Inputs f S α γ U N A W V y a)
    (hneg : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (LocatePrice.correction y V) atTop (𝓝 (star γ f S)) →
      ∀ a ∈ Ioc (0:ℝ) 1, Inputs f S α γ U N A W V y (-a))
    (hz : ∀ᶠ i in atTop, 0 ≤ Z i) :
    Tendsto (scaledGap γ f W V F Z) atTop (𝓝 0) ↔
      Tendsto (LocatePrice.correction Z V) atTop (𝓝 (star γ f S)) := by
  refine SlopeSumFlats.optimal r hf P hs hg ?_ ?_ hz
  · intro y hn hp ho a ha
    exact small r.reg hf P hs r.power hg hp ho (by rw [abs_of_pos ha.1];exact ha.2)
      (hpos y hn hp ho a ha)
  intro y hn hc a ha
  obtain ⟨hp,ho⟩ := AttainedPrice.shift r.reg.level hc
  exact small r.reg hf P hs r.power hg hp ho (by rw [abs_neg,abs_of_pos ha.1];exact ha.2)
    (hneg y hn hc a ha)

end OracleCount.Penalised.Extreme.Fast.SlopeSumResponse
