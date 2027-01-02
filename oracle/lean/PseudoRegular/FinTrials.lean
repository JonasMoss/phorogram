module

public import PseudoRegular.ChainBridge
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {k M : ℕ}

/-- Each selected coordinate lies in the finite set of child windows. -/
theorem bridge_fin_disjoint (h : IsBrownianReal W P) (k : ℕ) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ M : ℕ in atTop, ∀ a b : ChainRow k → ℝ,
      (∀ i, |a i| ≤ 1) → (∀ i, |b i| ≤ 1) →
      ∃ E, MeasurableSet E ∧
        p ≤ (Measure.pi fun _ : ChainRow k => P.map (windowMk h 0 1)).real E ∧
        ∀ ω ∈ E, ∃ S : Finset (ChainRow k → Fin (2*M+1)),
          (∀ t ∈ S, (fun i => ((t i).val:ℤ)) ∈ chainTrials k M ∧
            ω ∈ tupleHit M a b (fun i => ((t i).val:ℤ))) ∧
          (∀ i, Set.InjOn (fun x : ChainRow k → Fin (2*M+1) => x i) S) ∧
          (M:ℝ)^(1/3:ℝ) ≤ S.card := by
  obtain ⟨p,hp,he⟩ := bridge_disjoint h k
  refine ⟨p,hp,?_⟩
  filter_upwards [he] with M hm a b ha hb
  obtain ⟨E,hE,hP,hS⟩ := hm a b ha hb
  refine ⟨E,hE,hP,fun ω hω => ?_⟩
  obtain ⟨T,hT,ht,hi,hn⟩ := hS ω hω
  let ρ := fun (t : ChainRow k → Fin (2*M+1)) i => ((t i).val:ℤ)
  have hin : Function.Injective ρ := by
    intro t s he
    exact funext fun i => Fin.ext (Nat.cast_injective (congrFun he i))
  let S := Finset.univ.filter fun t => ρ t ∈ T
  have hsubset : T ⊆ S.image ρ := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hT hy)
    have hr (i) := doubledRow_mem hx i
    let t := fun i => (⟨(doubledRow x i).toNat, by have := hr i; omega⟩ : Fin (2*M+1))
    have het : ρ t = doubledRow x := by
      funext i
      exact Int.toNat_of_nonneg (hr i).1
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,het.symm ▸ hy⟩,het⟩
  refine ⟨S, fun t ht' => ⟨hT (Finset.mem_filter.mp ht').2,ht _ (Finset.mem_filter.mp ht').2⟩,
    fun i t ht' u hu heq => hin (hi i (Finset.mem_filter.mp ht').2
      (Finset.mem_filter.mp hu).2 ?_), hn.trans ?_⟩
  · exact congrArg (fun j : Fin (2*M+1) => (j.val:ℤ)) heq
  · exact_mod_cast (Finset.card_le_card hsubset).trans Finset.card_image_le

end OracleCount.PseudoRegular
