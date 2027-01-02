module
public import Penalised.FastRigidityShift
import Mathlib.Tactic

/-! A downward comb raises the constrained score of its label and leaves sufficiently separated labels unchanged. Only values at possible cuts enter. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityComb
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid SurvivalMenu RigidityHeight RigidityLabels RigidityClass RigidityShift
open scoped Classical

variable {m : ℕ} {G : Grid m} {x y d b w v : ℝ} {U Y Z : ℝ → ℝ}

/-- Unnormalized downward path shift, with tapering allowed at the segment ends. -/
structure Comb (x y d b w : ℝ) (U : ℝ → ℝ) : Prop where
  pos : 0 ≤ d
  nonneg : ∀ u, 0 ≤ U u
  outside : ∀ u ∉ Ioo x y, U u = 0
  plateau : ∀ u ∈ Icc (x+2) (y-2), Near b u w → d ≤ U u
  support : ∀ u ∈ Ioo x y, U u ≠ 0 → Near (9*b) u w

theorem gain (hf : Full G) (c : Candidate G x y b w) (hx : 0 ≤ x) (hy : y ≤ m*G.step)
    (hl : 4 ≤ y-x) (hc : Comb x y d b w U) (hs : ∀ u, Y u - Z u = U u) :
    (y-x-8)*d ≤ objective Z c - objective Y c := by
  obtain ⟨hd,hn,hw⟩ := data hf c
  have h₀ := hc.outside 0 (fun h => hx.not_gt h.1)
  have hH := hc.outside (m*G.step) (fun h => hy.not_gt h.2)
  unfold objective
  rw [RigidityShift.identity hd h₀ hH hs]
  let B := insideBins c.bins (x+2) (y-2)
  have hB : y-x-8 ≤ ∑ e ∈ B, (e.2-e.1) := by
    have ha := RigidityTrim.trimmed hd (x := x+2) (y := y-2)
      (by linarith) (by linarith) (by linarith)
    unfold B
    linarith only [(abs_le.mp ha).2]
  refine (mul_le_mul_of_nonneg_right hB hc.pos).trans ?_
  rw [Finset.sum_mul]
  refine le_trans (b := ∑ e ∈ B, changeAt c.heights U e) (Finset.sum_le_sum ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) ?_)
  · intro e he
    obtain ⟨he,h₁,h₂⟩ := Finset.mem_filter.mp he
    have he' := (hd.1.proper _ he).2.1
    obtain ⟨ha,hb⟩ := RigidityShift.endpoints hd he
    have hl' := hc.plateau e.1 ⟨h₁,he'.le.trans h₂⟩ (hw e.1 (by constructor <;> linarith) ha)
    have hr' := hc.plateau e.2 ⟨h₁.trans he'.le,h₂⟩ (hw e.2 (by constructor <;> linarith) hb)
    obtain ⟨hlc,hrc⟩ := coefficients hn c.allowed he
    unfold changeAt
    linarith only [mul_le_mul_of_nonneg_right (hd.2 _ he).2 hc.pos,
      mul_le_mul hlc.1 hl' hc.pos (by linarith [hlc.1]),
      mul_le_mul hrc.1 hr' hc.pos (by linarith [hrc.1])]
  intro e he _
  obtain ⟨h₁,h₂⟩ := coefficients hn c.allowed he
  exact add_nonneg (mul_nonneg (by linarith [h₁.1]) (hc.nonneg _))
    (mul_nonneg (by linarith [h₂.1]) (hc.nonneg _))

theorem fixed (hf : Full G) (c : Candidate G x y b v) (hc : Comb x y d b w U)
    (hv : ¬ Near (10*b) v w) (hs : ∀ u, Y u - Z u = U u) : objective Z c = objective Y c := by
  obtain ⟨hd,_,hw⟩ := data hf c
  have same (u) (hu : IsKnot c.bins u) : Z u = Y u := by
    suffices U u = 0 from (sub_eq_zero.mp ((hs u).trans this)).symm
    by_contra h
    have h' : u ∈ Ioo x y := Classical.byContradiction fun h' => h (hc.outside _ h')
    apply hv
    rw [show 10*b = b+9*b by ring]
    exact (hw _ ⟨h'.1.le,h'.2.le⟩ hu).symm.add (hc.support u h' h)
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h₁,h₂⟩ := RigidityShift.endpoints hd he
  rw [same e.1 h₁,same e.2 h₂]

theorem comparison (hf : Full G) (ha : (menu G x y b w).Nonempty)
    (hb : (menu G x y b v).Nonempty) (hx : 0 ≤ x) (hy : y ≤ m*G.step)
    (hl : 4 ≤ y-x) (hc : Comb x y d b w U) (hv : ¬ Near (10*b) v w)
    (hs : ∀ u, Y u - Z u = U u) :
    value ha Y + (y-x-8)*d ≤ value ha Z ∧ value hb Y = value hb Z := by
  refine ⟨by linarith only [RigidityShift.compare hf ha (fun c => gain hf c hx hy hl hc hs)],?_⟩
  obtain ⟨c,h⟩ := (attained hf hb Y).2
  obtain ⟨c',h'⟩ := (attained hf hb Z).2
  rw [← h,← h']
  exact le_antisymm (by rw [← fixed hf c hc hv hs,h']; exact (attained hf hb Z).1 c)
    (by rw [fixed hf c' hc hv hs,h]; exact (attained hf hb Y).1 c')

end OracleCount.Penalised.Extreme.Fast.RigidityComb
