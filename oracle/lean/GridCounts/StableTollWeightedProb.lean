module
public import GridCounts.StableTollWeighted
import Mathlib.Tactic

/-! # One price for an arbitrary prescribed mixture of intermediate lengths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The number of prices is independent of the cardinality, total mass
and support of the mixture inside the admissible range.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v h u M B ε q R η : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j m a b i k K N n : ℕ} {I : Finset ℕ} {g : ℕ → ℝ}

theorem stable_toll_weighted (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ η > (0:ℝ), ∃ K₀ : ℕ, ∃ n : ℕ, 0 < n ∧ ∃ a₀ > (0:ℝ),
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      ∀ (I : Finset ℕ) (g : ℕ → ℝ) (M : ℝ), 0 < M → (∑ i ∈ I, g i) ≤ M →
        (∀ i ∈ I, 0 ≤ g i) → (∀ i ∈ I, K₀ ≤ i+1 ∧ (i+1:ℝ)/t ≤ η) →
      ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ f < n,
      let h := a/2^f
      let S := latticeSites 0 u
      let v := linePrice u (2*h)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ ⦃w : ℝ⦄, (w = -v ∨ w = v) →
          tollWeighted j (tollData S (linePath p) x w) I g ≤ ε*M*h*u := by
  obtain ⟨B,hB,hb⟩ := stable_negative_count hR (half_pos hq)
  let δ := ε/(4*B)
  have hδ : 0 < δ := by unfold δ; positivity
  have hq' : 0 < δ*(q/2)/2 := by positivity
  obtain ⟨η,hη,K₀,n,hn,a₀,ha₀,hc⟩ := stable_toll_cuts_many hq' hR (half_pos hε) hq'
  refine ⟨η,hη,K₀,n,hn,min a₀ (1/8),by positivity,?_⟩
  filter_upwards [hb,hc,self_mem_nhdsWithin] with u hb hc hu k hk hl hr t I g M hM hsum hg hi a ha ha'
  change 0 < u at hu
  obtain ⟨ha₁,ha₂⟩ := le_min_iff.mp ha'
  let P (i f : ℕ) (p : Path × Path) :=
    let h := a/2^f
    let S := latticeSites 0 u
    let v := linePrice u (2*h)
    ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
      Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
      ∀ ⦃w : ℝ⦄, (w = -v ∨ w = v) →
        tollCuts S (linePath p) x j (i+1) w ≤ ε/2*h*u*(i+1:ℝ)^2
  obtain ⟨f,hf,E,hE,he⟩ := tollMany.mixture hn hδ (half_pos hq) hg hM hsum P (by
    intro i hi'
    obtain ⟨hi₁,hi₂⟩ := hi i hi'
    have h₁ := hc k hk hl hr (i+1) hi₁ (by simpa only [Nat.cast_add,Nat.cast_one] using hi₂) a ha ha₁
    simp only [Nat.cast_add,Nat.cast_one] at h₁
    exact h₁)
  obtain ⟨F,hF,hh⟩ := hb k hk hr
  refine ⟨f,hf,?_⟩
  intro h S v
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox w hw
  obtain ⟨hpe,hpf⟩ := not_or.mp hp
  have hpos : 0 < h := by unfold h; positivity
  have h₁ : h ≤ a := div_le_self ha.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have h₂ : 2*h < 1 := by linarith only [h₁,ha₂]
  have hcost : tollGain S 0 x (fee (linePath p) id w) j ≤ B*(2*h)*u := by
    have hc (z : ℝ) (hz : |z| = 2*h) := hx.toll_gain_bound ox hu hk rfl
      (hz.trans_lt h₂) (hh p hpf)
    have hneg : |-(2*h)| = 2*h := (abs_neg _).trans (abs_of_pos (by positivity))
    have hpos' : |2*h| = 2*h := abs_of_pos (by positivity)
    change w = -v ∨ w = v at hw
    rcases hw with rfl|rfl
    · simpa only [hneg,show linePrice u (-(2*h)) = -v by simp [v,linePrice]] using hc _ hneg
    simpa only [hpos'] using hc _ hpos'
  exact hx.toll_weighted (sampleSites_finite 0 0 _ hu) hB hpos hu hε hg hsum hcost
    (fun i => P i f p) (he p hpe) (fun _ _ h => h hx ox hw)

end OracleCount.GridCone
