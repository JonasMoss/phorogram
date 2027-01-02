module

public import RegularSecond.Continuous.ListCore
public import RegularSecond.Continuous.ListScale

/-! # Upper noise bound on a polynomial list of grids

Section 6.1 of `regular-exact-line.md`, in the two endpoint cases.
As in the lower bound over the continuum, the far part is the complement
of the central union of pieces. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open Upper LineGap

variable {f v : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ} {F h a s u t V B : ℝ}

open LineFormula Far

/-- At any prescribed polynomial confidence, uniformly over the choice of
a deterministic polynomial list. -/
theorem list_far (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
    {θ : ℝ} (hθ : θ = 3/4 ∨ θ = 2) (hm : LogMoment f θ)
    {κ η D A : ℝ} (hκ : 0 < κ) (hη : 0 < η) (hD : 0 ≤ D) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ T : Finset (ℝ × ℝ), (T.card:ℝ) ≤ (n:ℝ)^D →
    sampleLaw f n {X | ∃ G ∈ T,
      κ/(n:ℝ)^(1/3:ℝ) ≤ G.1 ∧ G.1 ≤ 1 ∧
      1/(n*G.1) - noise f G.1 G.2 X <
        (∑ i ∈ mid ⌈(n:ℝ)^(1/300:ℝ)⌉₊, ∫ x in piece i, dens f G.1 G.2 X x) -
          η * ((n:ℝ)^(-(5/6):ℝ) / (if θ = 2 then √(log n) else 1))}
    ≤ ENNReal.ofReal ((n:ℝ)^(-A)) := by
  classical
  have hw := hf.weak hΩ
  let F := 1 + √(∫ x, v x ^ 2)
  have hF : 1 ≤ F := le_add_of_nonneg_right (sqrt_nonneg _)
  obtain ⟨K,hK,hreg⟩ := region_tail hw (hf.le_bound hΩ)
  let d := A+D+2
  have hd : 0 < d := by unfold d; positivity
  let δ := min 1 (κ*η^2/(56*d))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : 56*d*δ ≤ κ*η^2 := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  filter_upwards [list_cost hΩ hf hθ hm hδ (min_le_left _ _),list_orders hd hκ hη hF,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop K] with n hcost
      ⟨hn,hL,hs,hu,hnu,hthird,hfifth,hl,horders⟩ hnK T hT
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp := hw.isProbability_sample n
  let L := log (n:ℝ)
  let r := factor θ L
  let u := (n:ℝ)^(1/6:ℝ)
  let M := mid ⌈(n:ℝ)^(1/300:ℝ)⌉₊
  let t := η * ((n:ℝ)^(-(5/6):ℝ)/r)
  have hr : 0 < r := factor_pos θ hL
  have hr2 : r^2 ≤ L := factor_sq θ hL
  have ht : 0 < t := by unfold t; positivity
  let E (G : ℝ × ℝ) := {X : Fin n → ℝ |
    κ/(n:ℝ)^(1/3:ℝ) ≤ G.1 ∧ G.1 ≤ 1 ∧
    1/(n*G.1) - noise f G.1 G.2 X <
      (∑ i ∈ M, ∫ x in piece i, dens f G.1 G.2 X x) - t}
  have he (G : ℝ × ℝ) : sampleLaw f n (E G) ≤ ENNReal.ofReal (K*n*exp (-(d*L))) := by
    rcases (E G).eq_empty_or_nonempty with heq|⟨X,hh,hh1,_⟩
    · simp [heq]
    rw [hthird] at hh
    have hh0 : 0 < G.1 := lt_of_lt_of_le (by positivity) hh
    refine (measure_mono (s := E G) fun _ hX => hX.2.2).trans (pass_to_far hw hh0 M (a := G.2)
      (t := t) fun I hi => ?_)
    obtain ⟨h1,h2⟩ := horders G.1 r hh hr hr2
    obtain ⟨hP,hQ⟩ := hcost I hi
    have hv := list_variance hd hκ hη hL hr hr2 hδ hu hnu hh hδ' hl hP hQ
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    unfold t
    rw [hfifth]
    exact hreg I G.2 hn hh0 hh1 h1 hs (by positivity) h2 hv
  refine (measure_mono (t := ⋃ G ∈ T, E G) (by
    rintro X ⟨G,hG,h⟩; exact mem_iUnion₂.mpr ⟨G,hG,h⟩)).trans
    ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun G _ => he G).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ (n:ℝ)^D * (n*n*exp (-(d*L))) := by gcongr
    _ = _ := by
      rw [rpow_def_of_pos hn',rpow_def_of_pos hn',← sq (n:ℝ),← rpow_two,
        rpow_def_of_pos hn',← exp_add,← exp_add]
      unfold d L
      congr 1
      ring

end OracleCount.RegularSecond.Continuous
