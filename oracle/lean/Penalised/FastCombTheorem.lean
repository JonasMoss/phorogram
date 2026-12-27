module
public import Penalised.FastCombCoupled
import Mathlib.Tactic

/-! Prediction on a whole block for arbitrary coupled standard Gaussian grids. See oracle/notes/response-tubes.md, Predicting the phase from coarse observations. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombTheorem
open Real Set MeasureTheory ProbabilityTheory Filter Topology PressureGrid PressureGaussian PressureSlope RigidityRates RigidityClass RigidityLabels RigidityTheorem RigidityWinner CombMix CombPrediction CombCoupled
open scoped Classical

variable {m q : ℕ} {G : Grid m} {t p l r B : ℝ}

abbrev Label (p : ℝ) := Fin (size (band p))
abbrev Triple (p : ℝ) := Fin (segments p) × Label p × Label p

theorem card (p : ℝ) : Fintype.card (Triple p) = RigiditySaving.pairs p := by
  simp [Triple,Label,RigiditySaving.pairs,sq]

theorem budget :
    ∀ᶠ p : ℝ in atTop, 2*p^(-226:ℝ) + (RigiditySaving.pairs p:ℝ) *
      (2*(RigiditySaving.factor * RigiditySaving.loss p)) ≤ p^(-(1:ℝ)/60) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/600)).eventually
      (eventually_ge_atTop (32*RigiditySaving.factor)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 226-1/60)).eventually
      (eventually_ge_atTop 4)] with p hp h₁ h₂
  have hp' : 0 < p := by linarith
  have hi : 4*p^(-226:ℝ) ≤ p^(-(1:ℝ)/60) := by
    refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ p^(-226:ℝ))).trans_eq ?_
    rw [← rpow_add hp']
    norm_num
  have hl : 0 ≤ RigiditySaving.factor * RigiditySaving.loss p := by
    unfold RigiditySaving.factor RigiditySaving.loss
    positivity
  have he := mul_le_mul_of_nonneg_right (RigiditySaving.budget hp) hl
  have hpos : 0 ≤ RigiditySaving.loss p := by unfold RigiditySaving.loss; positivity
  have hc := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ p^((2:ℝ)/75) * RigiditySaving.loss p by positivity)
  have ht : p^((1:ℝ)/600) * (p^((2:ℝ)/75) * RigiditySaving.loss p) = p^(-(1:ℝ)/60) := by
    rw [RigiditySaving.loss,← rpow_add hp',← rpow_add hp']
    norm_num
  linarith only [hi,he,hc,ht]

structure Segments (G : Grid m) (p : ℝ) (x y : Fin (segments p) → ℝ) : Prop where
  lo : ∀ i, 0 ≤ x i
  hi : ∀ i, y i ≤ m*G.step
  span : ∀ i, y i - x i = RigidityRates.span p

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → Vec m} {x y : Fin (segments p) → ℝ}

def fail (G : Grid m) (p t : ℝ) (x y : Fin (segments p) → ℝ) (X Y : Ω → Vec m)
    (j : Triple p) := {ω | ¬ Near (10*band p) (label j.2.2) (label j.2.1) ∧
      Matches G (x j.1) (y j.1) (band p) (label j.2.1) (t • X ω) ∧
      Matches G (x j.1) (y j.1) (band p) (label j.2.2) (t • Y ω)}

theorem bound (h : Block G q t p B l r) (hp : conditions p B) (hB : 0 ≤ B)
    (hs : Segments G p x y)
    (hX : MeasurePreserving X μ (gaussian m)) (hY : MeasurePreserving Y μ (gaussian m))
    (he : ∀ ω, CombFine.Local q G.step l r (X ω - Y ω)) :
    μ.real (⋃ j, fail G p t x y X Y j) ≤ (RigiditySaving.pairs p:ℝ) *
      (2*(RigiditySaving.factor * RigiditySaving.loss p)) := by
  have hw (j : Triple p) :
      μ.real (fail G p t x y X Y j) ≤ 2*(RigiditySaving.factor * RigiditySaving.loss p) := by
    rcases (fail G p t x y X Y j).eq_empty_or_nonempty with h'|⟨ω,hω⟩
    · rw [h',measureReal_empty]
      have : 0 < p := by linarith [hp.1]
      unfold RigiditySaving.factor RigiditySaving.loss
      positivity
    exact CombCoupled.separated h hp hB (hs.lo j.1) (hs.hi j.1) (hs.span j.1) hω.1 hX hY
      (fun z hz => ⟨he z,hz.2⟩)
  refine (measureReal_iUnion_fintype_le _).trans ?_
  simpa only [Finset.card_univ,nsmul_eq_mul,card] using
    Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => hw j)


/-- Any anchor-based label, or any label whose band contains all cuts, is allowed. -/
def Agrees (G : Grid m) (p t : ℝ) (x y : Fin (segments p) → ℝ) (z z' : Vec m) : Prop :=
  Qualified G (t • z) p ∧ Qualified G (t • z') p ∧
    ∀ i, ∀ u v : Label p,
      Fits (select G (t • z)) (x i) (y i) (band p) (label u) →
      Fits (select G (t • z')) (x i) (y i) (band p) (label v) →
      Near (10*band p) (label v) (label u)

/-- Uniform in the dimension, menu, comparison amplitude and coupling.
Each pair of Gaussian marginals is tested at the same amplitude. -/
theorem prediction (hB : 0 ≤ B) :
    ∀ᶠ p : ℝ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {m q : ℕ} {G : Grid m} {l r t : ℝ}
      {x y : Fin (segments p) → ℝ} {X Y : Ω → Vec m},
      Experiment G p → Block G q t p B l r → t ∈ Icc (pos (p+2)) (pos (p-1)) →
      Segments G p x y →
      MeasurePreserving X μ (gaussian m) → MeasurePreserving Y μ (gaussian m) →
      (∀ ω, CombFine.Local q G.step l r (X ω - Y ω)) →
      ∃ E : Set Ω, MeasurableSet E ∧ μ.real E ≤ p ^ (-(1:ℝ)/60) ∧
        ∀ ω ∉ E, Agrees G p t x y (X ω) (Y ω) := by
  filter_upwards [RigidityWinner.eventual,CombPrediction.eventual B,budget]
    with p hw hp hb Ω _ μ _ m q G l r t x y X Y hg h ht hs hX hY he
  obtain ⟨U,hU,hu,hq⟩ := hw hg
  let S := ⋃ j, fail G p t x y X Y j
  let E := (X ⁻¹' U ∪ Y ⁻¹' U) ∪ S
  have hl : μ.real E ≤ p ^ (-(1:ℝ)/60) := by
    refine (measureReal_union_le _ _).trans ((add_le_add
      (measureReal_union_le _ _) (bound h hp hB hs hX hY he)).trans ?_)
    rw [hX.measureReal_preimage hU.nullMeasurableSet,hY.measureReal_preimage hU.nullMeasurableSet]
    exact (add_le_add (by linarith : (gaussian m).real U + (gaussian m).real U ≤
      2*p^(-226:ℝ)) le_rfl).trans hb
  refine ⟨toMeasurable μ E,measurableSet_toMeasurable _ _,by
    simpa [Measure.real_def] using hl,?_⟩
  intro ω hω
  have hn : ω ∉ E := fun h' => hω (subset_toMeasurable μ E h')
  have h₁ := hq (X ω) (fun hu => hn (Or.inl (Or.inl hu))) t ht
  have h₂ := hq (Y ω) (fun hu => hn (Or.inl (Or.inr hu))) t ht
  refine ⟨h₁,h₂,?_⟩
  intro i u v hu hv
  by_contra hsep
  exact hn (Or.inr (mem_iUnion.mpr ⟨(i,u,v),hsep,⟨h₁.widths,h₁.heights,hu⟩,
    ⟨h₂.widths,h₂.heights,hv⟩⟩))

end OracleCount.Penalised.Extreme.Fast.CombTheorem
