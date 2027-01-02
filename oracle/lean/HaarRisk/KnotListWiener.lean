module

public import HaarRisk.KnotListFit
public import HaarRisk.KnotPassage
public import HaarRisk.KnotFreeSupport
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Tactic

/-! # Constants independent of the Brownian realisation

See `oracle/notes/knot-stein.md`, equation (10). Choose the one-block
success probability on the canonical Wiener space. Transfer it to any
continuous Brownian motion using equality of finite-dimensional laws. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.ListGap
open MeasureTheory ProbabilityTheory Real Set Free
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} {δ A price : ℝ}

private theorem fdd (hw : IsPreBrownianReal W P) (hm : ∀ t, Measurable (W t)) :
    IsProjectiveLimit (α := fun _ : ℝ≥0 => ℝ)
      (P.map (fun ω t => W t ω)) BrownianReal.projectiveFamily := by
  intro I
  have m : Measurable (fun ω t => W t ω) := measurable_pi_iff.mpr hm
  rw [Measure.map_map I.measurable_restrict m]
  exact (hw.hasLaw I).map_eq

theorem success_canonical (hw : IsPreBrownianReal W P) (hc : ∀ ω, Continuous (W · ω))
    (hm : ∀ t, Measurable (W t)) (hd : 0 < δ) (a A : ℝ) :
    P.real {ω | Success (path W ω) a δ A} =
      stdWienerInfinitePi.real {ω | Success (path gluedWienerProcess ω) a δ A} := by
  let eval : C(ℝ≥0,ℝ) → ℝ≥0 → ℝ := fun b t => b t
  let S := {b : C(ℝ≥0,ℝ) | Success (path (fun t (w : C(ℝ≥0,ℝ)) => w t) b) a δ A}
  have hM (t : ℝ) : Measurable (fun b : C(ℝ≥0,ℝ) =>
      path (fun u (w : C(ℝ≥0,ℝ)) => w u) b t) :=
    (ContinuousMap.measurable_eval t.toNNReal).add measurable_const
  have hS : MeasurableSet S := success_measurable hd
    (path_continuous (fun b : C(ℝ≥0,ℝ) => b.continuous))
    (fun t _ => (hM t).sub (hM a)) A
  have hc' : (inferInstance : MeasurableSpace C(ℝ≥0,ℝ)) =
      MeasurableSpace.comap eval inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    change (⨆ t : ℝ≥0, MeasurableSpace.comap (fun b : C(ℝ≥0,ℝ) => b t) inferInstance) =
      MeasurableSpace.comap eval (⨆ t : ℝ≥0, MeasurableSpace.comap
        (fun b : ℝ≥0 → ℝ => b t) inferInstance)
    rw [MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]; rfl
  have hS' : MeasurableSet[MeasurableSpace.comap eval inferInstance] S := hc' ▸ hS
  obtain ⟨E,hE,he⟩ := hS'
  have hEq := (fdd hw hm).unique
    (fdd isBrownianReal_gluedWienerProcess.toIsPreBrownianReal measurable_gluedWienerProcess)
  have hsame := congrArg (fun ν : Measure (ℝ≥0 → ℝ) => ν E) hEq
  rw [Measure.map_apply (measurable_pi_iff.mpr hm) hE,
    Measure.map_apply (measurable_pi_iff.mpr measurable_gluedWienerProcess) hE] at hsame
  let X : Ω → C(ℝ≥0,ℝ) := fun ω => ⟨_, hc ω⟩
  let Y := fun ω => (⟨_, continuous_gluedWienerProcess ω⟩ : C(ℝ≥0,ℝ))
  change P.real (X ⁻¹' S) = stdWienerInfinitePi.real (Y ⁻¹' S)
  rw [← he]
  exact congrArg ENNReal.toReal hsame


/-- The constants depend only on the width floor and price. In particular
the same constants work on every continuous Brownian realisation. -/
theorem universal (hd : 0 < δ) (hp : 0 ≤ price) :
    ∃ c d p : ℝ, 0 < c ∧ 0 < d ∧ 0 < p ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (W : ℝ≥0 → Ω → ℝ), IsPreBrownianReal W P → (∀ ω, Continuous (W · ω)) →
        (∀ t, Measurable (W t)) → ∀ C : ℝ, 0 ≤ C → ∀ L : ℝ, 26*δ ≤ L → ∀ F : Finset Bins,
        (∀ B ∈ F, Valid δ L B) → (F.card:ℝ) ≤ exp (C*L) →
        P.real {ω | ∃ B ∈ F, optimum δ L price (path W ω) - score (path W ω) price B <
          c * exp (-d*C) * L} ≤ error p ⌊L/(26*δ)⌋₊ := by
  obtain ⟨A,hA,hbig⟩ := amplitude hd hp
  obtain ⟨p,hp',hs⟩ := success_probability isBrownianReal_gluedWienerProcess hd hA
  let T := 26*δ
  let D := 2*(speed δ A + √((speed δ A)^2+2))/(1-exp (-(δ/20)))
  have ht : 0 < T := by unfold T; positivity
  have hD : 0 ≤ D := by
    have hA' : 0 < A := by linarith
    have hb' : 0 < 1-exp (-(δ/20)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
    unfold D speed
    positivity
  have hK : 0 < K δ D := zero_lt_one.trans_le (K_ge δ hD)
  refine ⟨c₁ p T (K δ D), c₂ p T, p, ?_, ?_, hp', ?_⟩
  · unfold c₁; positivity
  · unfold c₂; positivity
  intro Ω m P hP W hw hc hm C hC L hL F hf hcard
  have hL₀ : 0 < L := ht.trans_le hL
  let n := ⌊L/T⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr ((le_div_iff₀ ht).mpr (by rwa [one_mul]))
  have hl : (n:ℝ)*T ≤ L := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity : 0 ≤ L/T))
  have hu : L ≤ 2*T*n := by
    have he : L < ((n:ℝ)+1)*T := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right hn' ht.le]
  exact finite hw hc hm hd hp hA hbig hp'
    (fun a ha => (hs a ha).trans_eq (success_canonical hw hc hm hd a A).symm) hD
    (fun _ ha s => low_bound hw hm hc hd ha s A) hC hn hl hu F hf hcard

end OracleCount.Knot.ListGap
