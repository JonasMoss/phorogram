module
public import Penalised.Cancel
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-! Exponential exceptional sets from independent common-cut events.
Identical distributions are unnecessary if the success probabilities have
a common positive lower bound. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem marks_bound (θ p : ℝ) (E : ℕ → Set Path)
    (hm : ∀ i, MeasurableSet (E i)) (hi : iIndepSet E wiener)
    {δ : ℝ} (hd : 0 < δ) (ht : ∀ i, δ ≤ wiener.real (E i))
    (hg : ∀ n i : ℕ, 12*(i+1) ≤ n → ∀ W ∈ E i, Good θ p n W) :
    ∃ s : ℕ → Set Path, ∃ A ρ : ℝ, 0 ≤ A ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ n,
      MeasurableSet (s n) ∧ wiener.real (s n) ≤ A*(ρ^n)^2 ∧
      ∀ W, ¬Good θ p n W → W ∈ s n := by
  let u : ℝ := 1 - min δ (1/2)
  have hu : 0 < u := by unfold u; linarith [min_le_right δ (1/2:ℝ)]
  have hu' : u < 1 := sub_lt_self _ (lt_min hd (by norm_num))
  let ρ := u ^ ((24:ℝ)⁻¹)
  have hr : 0 < ρ := by unfold ρ; positivity
  have he : ρ^24 = u := by
    simpa only [ρ,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hu.le (n := 24) (by decide)
  have hr' : ρ < 1 := by
    by_contra! h
    exact hu'.not_ge (he ▸ one_le_pow₀ h (n := 24))
  let s := fun n : ℕ => ⋂ i ∈ Finset.range (n/12), (E i)ᶜ
  refine ⟨s,1/u,ρ,by positivity,hr,hr',?_⟩
  intro n
  refine ⟨MeasurableSet.biInter (Finset.range (n/12)).countable_toSet
    (fun i _ => (hm i).compl),?_,?_⟩
  · have hs : wiener (s n) = ∏ i ∈ Finset.range (n/12), wiener (E i)ᶜ :=
      (iIndepSet_iff _ _).mp hi _ (f := fun i => (E i)ᶜ)
        (fun i _ => (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (E i))).compl)
    have := hi.isProbabilityMeasure
    rw [Measure.real,hs,ENNReal.toReal_prod]
    calc
      _ ≤ ∏ _i ∈ Finset.range (n/12), u := by
        refine Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun i _ => ?_)
        change wiener.real (E i)ᶜ ≤ u
        rw [probReal_compl_eq_one_sub (hm i)]
        exact sub_le_sub_left ((min_le_left _ _).trans (ht i)) _
      _ = u^(n/12) := by simp
      _ ≤ 1/u*(ρ^n)^2 := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hu, ← pow_succ, ← he, ← pow_mul, ← pow_mul]
        exact pow_le_pow_of_le_one hr.le hr'.le (by omega)
  · intro W hW
    refine mem_iInter₂.mpr fun i h => ?_
    have hi' := Finset.mem_range.mp h
    exact fun hE => hW (hg n i (by omega) W hE)

end OracleCount.Penalised.Local
