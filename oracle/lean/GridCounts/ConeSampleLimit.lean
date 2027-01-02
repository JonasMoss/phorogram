module
public import GridCounts.ConeTickClock
public import GridCounts.ConePoissonLimit
public import GridCounts.ConeInterpolate
import Mathlib.Tactic

/-! # A functional limit preserving the actual Poisson counts at every tested site

For oracle/notes/ratio-one-general.md, §3, Lemma 1. There is no mesh
condition or bound on the number of sites. The interpolating path uses
only counts in the original window. The comparison walk can extend
one extra unit of intensity to the right.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

local notation "Path" => C(unitInterval, ℝ)

def sampleLaw (P : Measure ℝ) [IsProbabilityMeasure P] (N : ℕ) : ProbabilityMeasure Batch :=
  (poissonSample P N).toProbabilityMeasure

def windowCounts (P : Measure ℝ) (N : ℕ → ℕ) (x : ℕ → unitInterval → ℝ)
    (c : ℕ → ℝ) (n : ℕ) (w : Batch) (t : unitInterval) :=
  centeredCount P (N n) (c n) (x n 0) (x n t) w

theorem measurable_windowCounts (P : Measure ℝ) (N : ℕ → ℕ)
    (x : ℕ → unitInterval → ℝ) (c : ℕ → ℝ) (n : ℕ) :
    Measurable (windowCounts P N x c n) := by
  apply Measurable.of_eval
  intro t
  exact measurable_const.mul (((measurable_from_nat : Measurable (fun i : ℕ => (i:ℝ))).comp
    (measurable_countIn measurableSet_Ioc)).sub measurable_const)

namespace WindowClock
variable {P : Measure ℝ} [IsProbabilityMeasure P] [NullSingletonClass P]
  {N : ℕ → ℕ} {x : ℕ → unitInterval → ℝ} {c : ℕ → ℝ} {D : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
  (h : WindowClock P N x c D)
include h

theorem walk_approx (hw : IsBrownianReal W Q) :
    ∃ X : ℕ → Batch → Path, (∀ n, Measurable (X n)) ∧
      Tendsto (fun n => (sampleLaw P (N n)).map (X n)) atTop (𝓝 (windowProb hw D)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ w, bracketed δ (X n w) (windowCounts P N x c n w) := by
  let m := ticks P N x
  let good (n : ℕ) (q : ℕ → ℝ) := Monotone q ∧ q 0 = x n 0 ∧
    (∀ i ≤ m n, (N n:ℝ)*P.real (Ioc (x n 0) (q i)) = i) ∧
    ∀ i < m n, (N n:ℝ)*P.real (Ioc (q i) (q (i+1))) = 1
  have he : ∀ᶠ n in atTop, ∃ q, good n q := by
    filter_upwards [h.room] with n hn
    obtain ⟨r,hr,hu⟩ := hn
    obtain ⟨q,hq,h0,_,ha,hb⟩ := unit_count_grid hr ((ticks_bounds P N x n).2.trans hu)
    exact ⟨q,hq,h0,ha,hb⟩
  obtain ⟨k,hk⟩ := eventually_atTop.mp he
  choose q hq using fun n => hk (max n k) (le_max_right ..)
  have hg : ∀ᶠ n in atTop, good n (q n) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    simpa only [max_eq_left hn] using hq n
  refine ⟨fun n => tickWalk (q n) (m n) (c n),
    fun n => (measurable_countWalk (m n) (q n)).const_smul (c n * √(m n:ℝ)),?_,?_⟩
  · refine (poisson_walk_limit hw h.pos h.ticks_tendsto h.nonneg h.tick_variance).congr' ?_
    filter_upwards [hg] with n hn
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
    change (poissonStepsLaw.map (donskerWalk (m n) poissonStep)).map
      (fun f => (c n * √(m n:ℝ)) • f) = (poissonSample P (N n)).map _
    rw [← countWalk_law hn.1 hn.2.2.2, Measure.map_map (by fun_prop) (measurable_countWalk _ _)]
    rfl
  · intro δ hd
    filter_upwards [hg,h.nonneg,h.order,h.tick_times δ hd,
      h.jump.eventually (gt_mem_nhds (half_pos hd))] with n hn hc ho ht hj w t
    have hm : meanCount P N x n t < m n := by
      apply lt_of_le_of_lt _ (ticks_bounds P N x n).1
      exact mul_le_mul_of_nonneg_left
        (measureReal_mono (Ioc_subset_Ioc_right (ho (show t ≤ 1 from t.property.2))))
        (Nat.cast_nonneg _)
    obtain ⟨i,j,hi,hj',h₁,h₂,hl,hu⟩ := count_bracket hn.1 hn.2.1 hn.2.2.1 hc hm w
    have herr : 2*c n ≤ δ := by linarith
    exact ⟨meshPoint (m n) i,meshPoint (m n) j,ht t i hi h₁,ht t j hj' h₂,
      (sub_le_sub_left herr _).trans hl,hu.trans (by gcongr)⟩

/-- A measurable continuous path agrees exactly with the compensated counts
on any prescribed finite array and converges in law in the uniform topology. -/
theorem poisson_limit (hw : IsBrownianReal W Q) {K : ℕ → Set unitInterval}
    (hK : ∀ n, (K n).Finite) :
    ∃ Y : ℕ → Batch → Path, (∀ n, Measurable (Y n)) ∧
      (∀ n w, EqOn (Y n w) (windowCounts P N x c n w) (K n)) ∧
      Tendsto (fun n => (sampleLaw P (N n)).map (Y n)) atTop (𝓝 (windowProb hw D)) := by
  choose I hI he hi using fun n => exists_local_interpolation (K n) (hK n)
    (show 0 < (1:ℝ)/((n:ℝ)+1) by positivity)
  let Y n := I n ∘ windowCounts P N x c n
  have hy (n) : Measurable (Y n) := (hI n).comp (measurable_windowCounts ..)
  refine ⟨Y,hy,fun n w => he n _,?_⟩
  obtain ⟨X,hx,hl,hb⟩ := h.walk_approx hw
  apply bracketed_limit hx hy hl
  intro δ hd
  filter_upwards [hb _ (half_pos hd),tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (half_pos hd))] with n hn hn' w
  rw [← add_halves δ]
  apply (hn w).trans
  intro t
  obtain ⟨s,r,hs,hr,h₁,h₂⟩ := hi n (windowCounts P N x c n w) t
  exact ⟨s,r,hs.trans hn'.le,hr.trans hn'.le,
    (sub_le_self _ (half_pos hd).le).trans h₁,h₂.trans (le_add_of_nonneg_right (half_pos hd).le)⟩

end WindowClock
end OracleCount.GridCone
