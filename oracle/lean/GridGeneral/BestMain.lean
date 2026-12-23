module

public import GridGeneral.BestInf
public import GridGeneral.BestStrict

/-! # The best placement: main theorem

`best_placement` puts together existence and uniqueness (`exists_best_place`), the infimum over the
placements bounded below (`placement_glb`), and φ > `sharpC` (`sharpC_lt_phi`). It has no
hypothesis on φ. The formula holds for every choice R of minimizers of t φ(r) + r (`any_choice`).

The minimum is one of the limit functional `placeRisk`. The limit theorem for the risk is proved
for placements bounded below only. For these `placeRisk` is the limit constant
(`Placement.placeRisk_eq`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {l μ : ℝ}

/-- Two choices of minimizers give the same placement almost everywhere. -/
theorem any_choice (hD : Dens f g) (hμ : 0 < μ) {R : ℝ → ℝ} (hR : ∀ t, 0 < t → IsBest t (R t)) :
    bestPlace f g μ l =ᵐ[unitVol] fun x => unitOf |g x| (f x) * R (f x / μ) / l := by
  have hN : ((fun y => y * μ) '' jumps).Countable := jumps_countable.image _
  filter_upwards [level_one hD 0, level_slope hD hN] with x h1 h2
  by_cases hg : g x = 0
  · simp only [bestPlace, hg, abs_zero, unitOf_zero, zero_mul]
  · have hf : 0 < f x := (hD.nonneg x).lt_of_ne fun h => hg (h1 h.symm)
    have hj : f x / μ ∉ jumps := fun h => hg (h2 ⟨_, h, div_mul_cancel₀ _ hμ.ne'⟩)
    have ht := div_pos hf hμ
    simp only [bestPlace]
    rw [best_unique ht hj (hR _ ht)]

/-- **The best placement.** Let f in H¹[0,1] be a density that is not uniform and l > 0. Let R(t)
minimize t φ(r) + r over r > 0. Then there is a price μ > 0 such that ρ = θ R(f/μ)/l, with
θ = (f'²/f)^(1/3), is a placement of finite cost. No placement costs less, a placement of the same
cost equals ρ almost everywhere, and the cost is the infimum over the placements bounded below. -/
theorem best_placement (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) (hl : 0 < l)
    {R : ℝ → ℝ} (hR : ∀ t, 0 < t → IsBest t (R t)) :
    ∃ μ > 0, ∃ ρ : ℝ → ℝ, (∀ x, ρ x = (|deriv f x|^2 / f x)^(1/3:ℝ) * R (f x / μ) / l) ∧
      Alloc ρ ∧ placeRisk f (deriv f) ρ l ≠ ⊤ ∧
      (∀ r, Alloc r → placeRisk f (deriv f) ρ l ≤ placeRisk f (deriv f) r l) ∧
      (∀ r, Alloc r → placeRisk f (deriv f) r l = placeRisk f (deriv f) ρ l → r =ᵐ[unitVol] ρ) ∧
      IsGLB {v | ∃ c > 0, ∃ r, Placement r c ∧
        v = ∫ x in (0:ℝ)..1, gridC |deriv f x| (f x) (1 / (l * r x))}
        (placeRisk f (deriv f) ρ l).toReal := by
  obtain ⟨μ, hμ, hA, hfin, hmin⟩ := exists_best_place h (fun _ hr => sharpC_lt_phi hr) hne hl
  let ρ (x : ℝ) : ℝ := (|deriv f x|^2 / f x)^(1/3:ℝ) * R (f x / μ) / l
  have he : bestPlace f (deriv f) μ l =ᵐ[unitVol] ρ := by
    refine (ext_bestPlace f μ l).symm.trans ((any_choice h.dens hμ hR).trans ?_)
    exact (ext_ae f).mono fun x hx => by simp only [hx.1, hx.2, unitOf, ρ]
  have hc := placeRisk_congr he f (deriv f) l
  rw [hc] at hfin
  have hA' := hA.congr he
  have hmin' (r : ℝ → ℝ) (hr : Alloc r) := hc ▸ (hmin r hr).1
  refine ⟨μ, hμ, ρ, fun _ => rfl, hA', hfin, hmin', fun r hr h1 => ?_,
    placement_glb h hl hA' hfin hmin'⟩
  exact ((hmin r hr).2 (h1.trans hc.symm)).trans he

end OracleCount.GridGeneral
