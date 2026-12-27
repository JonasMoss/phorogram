module

public import HaarRisk.KnotListFit
public import HaarRisk.KnotPassage
public import HaarRisk.KnotFreeSupport
import Mathlib.Tactic

/-! # Exponential lists miss the free optimum

See `oracle/notes/knot-stein.md`, "Why preassigned trees miss the free optimum",
equation (10). The constants are chosen before the exponential rate of the
list, the horizon and the choice of partitions. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.ListGap
open MeasureTheory ProbabilityTheory Filter Free Real
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} {δ price : ℝ}

/-- Quantitative version of (10). The error is uniform in the list and rate C. -/
theorem quantitative (hw : IsPreBrownianReal W P) (hc : ∀ ω, Continuous (W · ω))
    (hm : ∀ t, Measurable (W t)) (hd : 0 < δ) (hp : 0 ≤ price) :
    ∃ c d p : ℝ, 0 < c ∧ 0 < d ∧ 0 < p ∧
      ∀ C : ℝ, 0 ≤ C → ∀ L : ℝ, 26*δ ≤ L → ∀ F : Finset Bins,
      (∀ B ∈ F, Valid δ L B) → (F.card:ℝ) ≤ exp (C*L) →
      P.real {ω | ∃ B ∈ F, optimum δ L price (path W ω) - score (path W ω) price B <
        c * exp (-d*C) * L} ≤ error p ⌊L/(26*δ)⌋₊ := by
  have hb : IsBrownianReal W P := ⟨hw, ae_of_all _ hc⟩
  obtain ⟨A,hA,hbig⟩ := amplitude hd hp
  obtain ⟨p,hp',hs⟩ := success_probability hb hd hA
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
  intro C hC L hL F hf hcard
  have hL₀ : 0 < L := ht.trans_le hL
  let n := ⌊L/T⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr ((le_div_iff₀ ht).mpr (by rwa [one_mul]))
  have hl : (n:ℝ)*T ≤ L := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity : 0 ≤ L/T))
  have hu : L ≤ 2*T*n := by
    have he : L < ((n:ℝ)+1)*T := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right hn' ht.le]
  exact finite hw hc hm hd hp hA hbig hp' hs hD
    (fun _ ha s => low_bound hw hm hc hd ha s A) hC hn hl hu F hf hcard

/-- Equation (10) for any deterministic list of partitions. -/
theorem comparison (hw : IsPreBrownianReal W P) (hc : ∀ ω, Continuous (W · ω))
    (hm : ∀ t, Measurable (W t)) (hd : 0 < δ) (hp : 0 ≤ price) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ C : ℝ, 0 ≤ C → ∀ F : ℝ → Finset Bins,
      (∀ᶠ L in atTop, (∀ B ∈ F L, Valid δ L B) ∧ ((F L).card:ℝ) ≤ exp (C*L)) →
      Tendsto (fun L => P.real {ω | ∃ B ∈ F L,
        optimum δ L price (path W ω) - score (path W ω) price B < c * exp (-d*C) * L})
        atTop (nhds 0) := by
  obtain ⟨c,d,p,hc',hd',_,h⟩ := quantitative hw hc hm hd hp
  refine ⟨c,d,hc',hd',?_⟩
  intro C hC F hF
  have ht : 0 < 26*δ := by positivity
  have hn : Tendsto (fun L => ⌊L/(26*δ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const ht)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((error_tendsto p).comp hn) (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [eventually_ge_atTop (26*δ),hF] with L hL hf
  exact h C hC L hL _ hf.1 hf.2

/-- Equation (10) for every feasible pruning in an exponential family of
preassigned trees. The number of trees contributes rate C, the number of
prunings adds at most log(2)/δ, absorbed in the leading constant. -/
theorem tree_comparison (hw : IsPreBrownianReal W P) (hc : ∀ ω, Continuous (W · ω))
    (hm : ∀ t, Measurable (W t)) (hd : 0 < δ) (hp : 0 ≤ price) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ C : ℝ, 0 ≤ C → ∀ (J : Type)
      (trees : ℝ → Finset J) (A : ℝ → J → Finset Bins),
      (∀ᶠ L in atTop, ((trees L).card:ℝ) ≤ exp (C*L) ∧
        ∀ j ∈ trees L, FromTree δ L (A L j) ∧ ∀ B ∈ A L j, Valid δ L B) →
      Tendsto (fun L => P.real {ω | ∃ j ∈ trees L, ∃ B ∈ A L j,
        optimum δ L price (path W ω) - score (path W ω) price B < c * exp (-d*C) * L})
        atTop (nhds 0) := by
  classical
  obtain ⟨c,d,hc',hd',h⟩ := comparison hw hc hm hd hp
  let r := Real.log 2 / δ
  have hr : 0 ≤ r := div_nonneg (Real.log_nonneg (by norm_num)) hd.le
  refine ⟨c * exp (-d*r), d, by positivity, hd', ?_⟩
  intro C hC J trees A hF
  let F (L : ℝ) := (trees L).biUnion (A L)
  have hlist : ∀ᶠ L in atTop, (∀ B ∈ F L, Valid δ L B) ∧
      ((F L).card:ℝ) ≤ exp ((C+r)*L) := by
    filter_upwards [hF] with L hL
    refine ⟨?_, tree_count (trees L) (A L) hL.1 hd fun j hj => (hL.2 j hj).1⟩
    intro B hB
    obtain ⟨j,hj,hj'⟩ := Finset.mem_biUnion.mp hB
    exact (hL.2 j hj).2 B hj'
  apply (h (C+r) (add_nonneg hC hr) F hlist).congr
  intro L
  congr 1
  ext ω
  rw [show c * exp (-d*r) * exp (-d*C) = c * exp (-d*(C+r)) by
    rw [mul_assoc, ← exp_add, mul_add, add_comm (-d*r)]]
  simp only [F, Set.mem_ofPred_eq, Finset.mem_biUnion]
  constructor
  · rintro ⟨B,⟨j,hj,hB⟩,he⟩
    exact ⟨j,hj,B,hB,he⟩
  · rintro ⟨j,hj,B,hB,he⟩
    exact ⟨B,⟨j,hj,hB⟩,he⟩

end OracleCount.Knot.ListGap
