module
public import HaarRisk.KmtAdapter
import PaperLib.Probability.Concentration.TusnadyDyadicCoupling

/-! The Hungarian construction of Komlós, Major and Tusnády, as proved in Google DeepMind's
PaperLib, supplies the coupling assumed by the empirical theorems of this library. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

theorem exists_classicalKMT : ∃ A K c : ℝ, 0 < A ∧ 0 < K ∧ 0 < c ∧ ClassicalKMT A K c := by
  obtain ⟨A,hA,K,hK,c,hc,Ω,m,P,hP,U,W,hi,hU,hW,ht⟩ := tusnady_empirical_bridge_coupling
  refine ⟨A,K,c,hA,hK,hc,fun n hn => ⟨Ω,m,P,hP,U,W n,hi,hU,hW n,fun x hx => ?_⟩⟩
  have he : ∀ (q : RatUnit) ω, rawBridge (W n) q.val ω =
      brownianBridge 1 (W n) ⟨(q.val:ℝ),q.property.1⟩ ω := by
    intro q ω
    have hq : clamp (q.val:ℝ) = ⟨(q.val:ℝ),q.property.1⟩ :=
      NNReal.coe_injective (clamp_of_mem q.property)
    have hq1 : (⟨(q.val:ℝ),q.property.1⟩ : ℝ≥0) ≤ 1 := hq ▸ min_le_right _ _
    rw [brownianBridge_of_le zero_lt_one hq1,rawBridge,hq,NNReal.coe_one,div_one]
  simp only [ratDev,he]
  exact ht n hn x hx

/-- The uniform KMT coupling exists. No hypothesis remains. -/
theorem exists_uniformKMT : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ UniformKMT C c := by
  obtain ⟨A,K,c,hA,_,hc,h⟩ := exists_classicalKMT
  exact ⟨max A K,c,hA.le.trans (le_max_left _ _),hc,h.uniform⟩

end OracleCount.HaarRisk
