module

public import HaarRisk.KnotFree
public import HaarRisk.KnotListSmall
public import HaarRisk.KnotIndep
public import HaarRisk.KnotTreeCount
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic

/-! # The free fitting score and the deterministic list comparison

See `oracle/notes/knot-stein.md`, "Why preassigned trees miss the free optimum".
The unrestricted score is the supremum over all finite partitions respecting
the width floor. On continuous paths this supremum is finite. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.ListGap
open MeasureTheory ProbabilityTheory Set Filter Free
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} {δ L price A p C D : ℝ}

/-- Supremum of the penalised score over all feasible partitions. -/
def optimum (δ L price : ℝ) (Y : ℝ → ℝ) :=
  ⨆ B : {B : Bins // Valid δ L B}, score Y price B.val

theorem bounded (hd : 0 < δ) (hL : 0 ≤ L) (hp : 0 ≤ price)
    {Y : ℝ → ℝ} (hY : Continuous Y) :
    BddAbove (range fun B : {B : Bins // Valid δ L B} => score Y price B.val) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 L) hY.continuousOn
  refine ⟨L/δ * ((2*M)^2/δ), ?_⟩
  rintro _ ⟨⟨B,hB⟩,rfl⟩
  have hc : (B.card:ℝ) ≤ L/δ := by
    apply (le_div_iff₀ hd).mpr
    have ht := telescope hB.1 hL id
    simpa only [Finset.sum_const, nsmul_eq_mul, id_eq, sub_zero] using
      (Finset.sum_le_sum hB.2).trans_eq ht
  have he (e : ℝ × ℝ) (h : e ∈ B) : energy Y e.1 e.2 - price ≤ (2*M)^2/δ := by
    obtain ⟨hl,ht,hr⟩ := hB.1.proper e h
    have hb : |Y e.2 - Y e.1| ≤ 2*M := by
      apply (abs_sub _ _).trans
      simpa only [Real.norm_eq_abs, two_mul] using
        add_le_add (hM _ ⟨hl.trans ht.le,hr⟩) (hM _ ⟨hl,ht.le.trans hr⟩)
    refine (sub_le_self _ hp).trans ?_
    unfold energy
    rw [← sq_abs (Y e.2 - Y e.1)]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hb 2) hd (hB.2 e h)
  change score Y price B ≤ _
  unfold score
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum he).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (2*M)^2/δ))

omit [MeasurableSpace Ω] in
theorem path_continuous (hc : ∀ ω, Continuous (W · ω)) (ω : Ω) :
    Continuous (path W ω) := by
  unfold path
  exact ((hc ω).comp (show Continuous Real.toNNReal by fun_prop)).add (by fun_prop)

/-- This uncountable supremum is measurable by lower semicontinuity on path space. -/
theorem optimum_measurable (hm : ∀ t, Measurable (W t)) (hc : ∀ ω, Continuous (W · ω))
    (hd : 0 < δ) (hL : 0 ≤ L) (hp : 0 ≤ price) :
    Measurable (fun ω => optimum δ L price (path W ω)) := by
  let X : Ω → C(ℝ,ℝ) := fun ω => ⟨_,path_continuous hc ω⟩
  have hx : Measurable X := ContinuousMap.measurable_iff_eval.mpr fun t =>
    (hm t.toNNReal).add measurable_const
  have hs : LowerSemicontinuous (fun Y : C(ℝ,ℝ) => optimum δ L price Y) := by
    unfold optimum
    apply lowerSemicontinuous_ciSup (fun Y => bounded hd hL hp Y.continuous)
    intro B
    apply Continuous.lowerSemicontinuous
    unfold score energy
    fun_prop
  change Measurable ((fun Y : C(ℝ,ℝ) => optimum δ L price Y) ∘ X)
  exact hs.measurable.comp hx


/-- A finite-horizon bound with explicit constants. -/
theorem finite {n : ℕ} (hw : IsPreBrownianReal W P)
    (hc : ∀ ω, Continuous (W · ω)) (hm : ∀ t, Measurable (W t))
    (hd : 0 < δ) (hp : 0 ≤ price) (hA : 2 < A)
    (hbig : 1 ≤ 2*(A-2)^2/(3*δ) - 24/δ - 3*price)
    (hp' : 0 < p) (hs : ∀ a : ℝ, 0 ≤ a → p ≤ P.real {ω | Success (path W ω) a δ A})
    (hD : 0 ≤ D) (hlo : ∀ a : ℝ, 0 ≤ a → ∀ s : Site a δ, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ z : ℝ, 0 < z → P.real (low (path W) s A σ z) ≤ D*z)
    (hC : 0 ≤ C) (hn : 0 < n) (hL : (n:ℝ)*(26*δ) ≤ L) (hL' : L ≤ 2*(26*δ)*n)
    (F : Finset Bins) (hf : ∀ B ∈ F, Valid δ L B) (hcard : (F.card : ℝ) ≤ Real.exp (C*L)) :
    P.real {ω | ∃ B ∈ F, optimum δ L price (path W ω) - score (path W ω) price B <
      c₁ p (26*δ) (K δ D) * Real.exp (-c₂ p (26*δ)*C) * L} ≤ error p n := by
  classical
  let T := 26*δ
  let start (j : Fin n) := (j:ℝ)*T
  have ht : 0 < T := by unfold T; positivity
  have ha (j : Fin n) : 0 ≤ start j := by unfold start; positivity
  let ε := epsilon p T (K δ D) C
  obtain ⟨he,he',_⟩ := epsilon_spec hp' ht (K_ge δ hD) hC
  choose s hgain using fun i : ↥F => Free.gain hd hp hA hbig (hf i.val i.property) hL
  let E (j : Fin n) := {ω | Success (path W ω) (start j) δ A}
  let bad (i : ↥F) (j : Fin n) := {ω | Missing (path W ω) (s i j) A ε}
  let gap (i : ↥F) (ω : Ω) := optimum δ L price (path W ω) - score (path W ω) price i.val
  obtain ⟨hM,hI,hJ⟩ := block_tests (n := n) (A := A) hw hc hm hd
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (block_comparison F.attach E bad gap hp' ht (K_ge δ hD) hC hn hL'
      (by simpa using hcard) hM hI (fun j => hs _ (ha j)) (fun i _ => hJ _ ε he he')
      (fun i _ j => missing_le hw hd (ha j) (s i j) he (hlo _ (ha j) _)) ?_)
  · rintro ω ⟨B,hB,hw'⟩
    exact ⟨⟨B,hB⟩, Finset.mem_attach .., hw'⟩
  · intro i _ ω J h
    obtain ⟨B,hB,hb⟩ := hgain i (path W ω) ε he he' J h
    have hb' : score (path W ω) price B ≤ optimum δ L price (path W ω) :=
      le_ciSup (bounded hd (le_trans (by positivity) hL) hp (path_continuous hc ω))
        (⟨B,hB⟩ : {B : Bins // Valid δ L B})
    exact le_sub_iff_add_le'.mpr (hb.trans hb')

end OracleCount.Knot.ListGap
