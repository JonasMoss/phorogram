module
public import Penalised.FastFlankTotal
import Mathlib.Tactic

/-! A uniform count bound for every pair of grids agreeing off a possibly random block. No independence or common coarse sums are needed. See oracle/notes/response-tubes.md, Total count comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankGaussian
open Real Set MeasureTheory ProbabilityTheory Filter Topology PressureGrid PressureGaussian PressureSlope RigidityTheorem RigidityWinner RefreshNormal FlankLocal FlankTotal
open scoped Classical

variable {m : ℕ} {G : Grid m} {z w : Vec m} {l r t p a b : ℝ}

/-- Mesh indices refer to the right endpoint of each increment. -/
def Off (G : Grid m) (l r : ℝ) (z w : Vec m) : Prop :=
  ∀ i : Fin m, ((i.val:ℝ)+1)*G.step ∉ Ioc l r → z i = w i

theorem same (h : ∀ i : Fin m, ((i.val:ℝ)+1)*G.step ∈ Ioc a b → z i = w i) (t : ℝ) :
    Same (path G (t • z)) (path G (t • w)) a b := by
  intro u v hu huv hv
  suffices hs : path G (t • z) v - path G (t • z) u =
      path G (t • w) v - path G (t • w) u by rw [LongResponse.Interlace.edge,
        LongResponse.Interlace.edge,hs]
  unfold path
  simp only [add_sub_add_comm,← mul_sub,← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : ((i.val:ℝ)+1)*G.step ≤ u
  · simp [hi,hi.trans huv.le]
  by_cases hj : ((i.val:ℝ)+1)*G.step ≤ v
  · simp [hi,hj,h i ⟨hu.trans_lt (not_le.mp hi),hj.trans hv⟩]
  simp [hi,hj]

theorem exterior (h : Off G l r z w) (t : ℝ) :
    Exterior G (t • z) (t • w) l r :=
  ⟨same (fun i hi => h i fun h' => h'.1.not_ge hi.2) t,
   same (fun i hi => h i fun h' => hi.1.not_ge h'.2) t⟩

theorem block (hp : 125 ≤ p) (hl : 0 ≤ l) (hr : r ≤ m*G.step)
    (he : r-l = (RigidityScale.length p:ℝ)) : Window G p l r :=
  ⟨hl,by linarith [RigidityScale.large hp],hr,by linarith [RigidityScale.large hp]⟩

theorem simultaneous :
    ∀ᶠ p : ℝ in atTop, ∀ {m : ℕ} {G : Grid m}, Experiment G p →
      ∃ E : Set (Vec m), MeasurableSet E ∧ (joint (Fin m)).real E ≤ p^(-226:ℝ) ∧
      ∀ z ∉ E, ∀ w ∉ E, ∀ t ∈ Icc (pos (p+2)) (pos (p-1)), ∀ l r : ℝ,
        Window G p l r → Off G l r z w →
        |((select G (t • z)).card:ℝ) - (select G (t • w)).card| ≤ FlankTotal.cost p := by
  filter_upwards [RigidityWinner.eventual] with p h m G hg
  obtain ⟨E,hE,he,hw⟩ := h hg
  exact ⟨E,hE,he,fun z hz w hw' t ht _ _ hl ho =>
    FlankTotal.count hg.full (hw z hz t ht) (hw w hw' t ht) hl (exterior ho t)⟩

theorem coupled :
    ∀ᶠ p : ℝ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {m : ℕ} {G : Grid m} {X Y : Ω → Vec m},
      Experiment G p → MeasurePreserving X μ (joint (Fin m)) →
      MeasurePreserving Y μ (joint (Fin m)) →
      ∃ E : Set Ω, MeasurableSet E ∧ μ.real E ≤ 2*p^(-226:ℝ) ∧
      ∀ ω ∉ E, ∀ t ∈ Icc (pos (p+2)) (pos (p-1)), ∀ l r : ℝ,
        Window G p l r → Off G l r (X ω) (Y ω) →
        |((select G (t • X ω)).card:ℝ) - (select G (t • Y ω)).card| ≤ FlankTotal.cost p := by
  filter_upwards [simultaneous] with p h Ω _ μ _ m G X Y hg hX hY
  obtain ⟨E,hE,he,hw⟩ := h hg
  refine ⟨X ⁻¹' E ∪ Y ⁻¹' E,(hX.measurable hE).union (hY.measurable hE),
    (measureReal_union_le _ _).trans ?_,fun ω hω => hw _ (fun hx => hω (Or.inl hx))
      _ (fun hy => hω (Or.inr hy))⟩
  rw [hX.measureReal_preimage hE.nullMeasurableSet,hY.measureReal_preimage hE.nullMeasurableSet]
  linarith

end OracleCount.Penalised.Extreme.Fast.FlankGaussian
