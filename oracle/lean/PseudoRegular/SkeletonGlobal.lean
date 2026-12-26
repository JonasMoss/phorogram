module

public import PseudoRegular.SkeletonFilterChain
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal Topology Function
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "Path" => C(unitInterval, ℝ)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Path}
variable {k : ℕ} {U : ChainRow k → Set ℝ} {b : ChainRow k → Bool} {j : ℕ}
  {l : ChainRow k → ℤ} {q : ChainRow k → ℚ}

/-- Simultaneous rational localization around distinct real times. -/
theorem separated_rat {ι : Type*} [Finite ι] {u : ι → ℝ} (hu : Function.Injective u)
    {ε : ℝ} (he : 0 < ε) :
    ∃ a b : ι → ℚ, (∀ i, u i ∈ Ioo (a i:ℝ) (b i)) ∧
      (Pairwise fun i j => Disjoint (Ioo (a i:ℝ) (b i)) (Ioo (a j:ℝ) (b j))) ∧
      ∀ i x, x ∈ Ioo (a i:ℝ) (b i) → |x-u i| < ε := by
  have hsep : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → δ < |u i - u j|/2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hp := abs_pos.mpr (sub_ne_zero.mpr (hu.ne hij))
    filter_upwards [(gt_mem_nhds (half_pos hp)).filter_mono nhdsWithin_le_nhds]
      with δ hd _ using hd
  have hm : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo (0:ℝ) ε := Ioo_mem_nhdsGT he
  obtain ⟨δ,h1,h2⟩ := (hsep.and hm).exists
  choose a ha using fun i => exists_rat_btwn (sub_lt_self (u i) h2.1)
  choose b hb using fun i => exists_rat_btwn (lt_add_of_pos_right (u i) h2.1)
  have hδ (i) (x : ℝ) (hx : x ∈ Ioo (a i:ℝ) (b i)) : |x - u i| < δ := by
    rw [abs_lt]
    constructor <;> linarith [hx.1,hx.2,(ha i).1,(hb i).2]
  refine ⟨a,b,fun i => ⟨(ha i).2,(hb i).1⟩,?_,fun i x hx => (hδ i x hx).trans h2.2⟩
  intro i j hij
  rw [disjoint_left]
  intro x hi hj
  have hs := hδ i x hi
  rw [abs_sub_comm] at hs
  linarith [hδ j x hj, h1 i j hij,abs_sub_le (u i) x (u j)]

/-- Persistence of every interior configuration, allowing arbitrarily
small movements of the times. The radius may depend on the configuration
and on the requested accuracy. -/
def chainPersistence (k : ℕ) (X : Path) : Prop :=
  ∀ u : ChainRow k → unitInterval, midpointTimes u → Function.Injective u →
    (∀ i, (u i).val ∈ Ioo (0:ℝ) 1) → (∀ i, X (u i) = 0) →
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ v : Path, smallShift η v →
    ∃ t : ChainRow k → unitInterval, midpointTimes t ∧ Function.Injective t ∧
      (∀ i, (t i).val ∈ Ioo (0:ℝ) 1) ∧ (∀ i, |(t i).val - (u i).val| < ε) ∧
      ∀ i, X (t i) = v (t i)

/-- A single null set suffices for all hitting configurations of a fixed
length by using rational disjoint windows. -/
theorem robust_approx
    (hl : ∀ U : ChainRow k → Set ℝ, (∀ i, IsOpen (U i)) →
      (Pairwise fun i j => Disjoint (U i) (U j)) →
      ∀ᵐ ω ∂P, ∀ u : ChainRow k → unitInterval, midpointTimes u →
      (∀ i, (u i).val ∈ U i ∩ Ioo 0 1) → (∀ i, Y ω (u i) = 0) → Y ω ∈ globalChain U) :
    ∀ᵐ ω ∂P, chainPersistence k (Y ω) := by
  let V := fun (a b : ChainRow k → ℚ) i => Ioo (a i:ℝ) (b i)
  have h1 : ∀ᵐ ω ∂P, ∀ a b, (Pairwise fun i j => Disjoint (V a b i) (V a b j)) →
      ∀ u : ChainRow k → unitInterval, midpointTimes u →
      (∀ i, (u i).val ∈ V a b i ∩ Ioo 0 1) → (∀ i, Y ω (u i) = 0) →
        Y ω ∈ globalChain (V a b) := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    by_cases hd : Pairwise fun i j => Disjoint (V a b i) (V a b j)
    · filter_upwards [hl (V a b) (fun _ => isOpen_Ioo) hd] with ω hω _ using hω
    exact Eventually.of_forall fun _ h => (hd h).elim
  filter_upwards [h1] with ω hw
  intro u hm hu hi hz ε he
  obtain ⟨a,b,hx,hd,hdist⟩ := separated_rat (Subtype.val_injective.comp hu) he
  obtain ⟨η,hη,ht⟩ := globalChain_hit (hw a b hd u hm (fun i => ⟨hx i,hi i⟩) hz)
  refine ⟨η,hη,fun v hv => ?_⟩
  obtain ⟨t,hm',ht',heq⟩ := ht v hv
  refine ⟨t,hm',?_,fun i => (ht' i).2,fun i => hdist i _ (ht' i).1,heq⟩
  intro i j hij
  by_contra hne
  have hi' := (ht' i).1
  rw [hij] at hi'
  exact disjoint_left.mp (hd hne) hi' (ht' j).1

end OracleCount.PseudoRegular
