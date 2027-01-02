module
public import Penalised.FastFlankBudget
import Mathlib.Tactic

/-! Pass all four groups to the finite Gaussian correlation inequality. See oracle/notes/response-tubes.md, Finite Gaussian score bound. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankWitness
open Real Set RefreshFrame RefreshSupport PressureGrid FlankWave FlankTree FlankBasis MeasureTheory RefreshPilot RefreshPlan RefreshBlind SurvivalReject FlankRoute PressureGaussian FlankPlan RefreshNormal SurvivalDyadic SurvivalPilot FlankSite Filter Topology FlankChecks FlankCovers RigidityRates FlankBudget
open scoped Classical

variable {m n N L K J : ℕ} {G : Grid m} {T : System m n K} {M t p u C V : ℝ}
  {H : Scale G t M J} {A : Layout G T L N t M} {E : Set (Vec m)}

def large (L m : ℕ) : Finset (FlankRoute.Group (Fin L) m) :=
  Finset.univ.image Sum.inl

theorem horizon (A : Layout G T L N t M) (h : Conditions G p t M N K E) :
    (L:ℝ) * len p = m * G.step := by
  rw [len,← h.length,CombMesh.step,← mul_assoc,← mul_assoc,← Nat.cast_mul,← Nat.cast_mul,
    ← A.blocks,← A.mesh]

theorem witness (ht : Tests A H) (h : Conditions G p t M N K E) (hs : FlankBudget.Size p M u C V N K J)
    (hr : (12*√(band p))^2 ≤ p^(-(2*exponent))) (hb : PilotBounds A p)
    (hg : ((L*3+m:ℕ):ℝ) ≤ p^(40:ℝ)) :
    RefreshPowers.Witness G p exponent u t := by
  have hp : 1 ≤ p := by linarith [h.control.large]
  have hh := mul_pos (Nat.cast_pos.mpr G.size) G.pos
  have hlen : 0 < len p := by unfold len; linarith [RigidityScale.large h.control.large]
  refine ⟨_,inferInstanceAs (Fintype (FlankRoute.Group (Fin L) m)),A.plan,limits A p E,T.R,
    large L m,len p,m*G.step,?_,fun j => (FlankChecks.checked A h j).1⟩
  refine ⟨hlen,hh,h.control.experiment.dimension,?_,?_,fun j => (FlankChecks.checked A h j).2,
    ?_,?_,?_⟩
  · simpa only [FlankRoute.Group,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using hg
  · have hc : (large L m).card ≤ L*3 := by
      simpa [large] using (Finset.card_image_le (s := Finset.univ (α := Fin L × Fin 3))
        (f := Sum.inl (β := Fin m)))
    have hu : ((large L m).card:ℝ) ≤ L*3 := by exact_mod_cast hc
    linarith only [mul_le_mul_of_nonneg_right hu hlen.le,horizon A h]
  · intro j hj
    obtain ⟨⟨k,a⟩,_,rfl⟩ := Finset.mem_image.mp hj
    change |FlankTotal.cost p / (m*G.step)| ≤ u / (m*G.step)
    rw [abs_of_nonneg (div_nonneg h.control.nonneg hh.le)]
    exact div_le_div_of_nonneg_right hs.cap hh.le
  · intro j hj
    obtain ⟨⟨k,a⟩,_,rfl⟩ := Finset.mem_image.mp hj
    exact FlankBudget.weight ht hp hs hr hb E k a
  rintro (j|i) hj
  · exact (hj (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)).elim
  exact (discarded A h i).2.2

end OracleCount.Penalised.Extreme.Fast.FlankWitness
