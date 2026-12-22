module

public import Count.Process
public import Count.SignTail

/-! Choose a coarse cutoff before the path, the curve and the jump size.
A fixed shift is used only at the final level. -/

open MeasureTheory Set Real OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε y C B δ : ℝ} {τ : Ω → Finset ℝ} {g : Rules}

theorem MeshLaws.piecewise_event (h : MeshLaws P ε τ)
    (hy : 1 ≤ y) (hC : 1 ≤ C) (hg : ∀ j, FewBreaks (g j)) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 12 * exp (-y) ∧
      ∀ w ∈ G, DyadicEstimates (preState ε (τ w)) (τ w) g C ε y := by
  have hp (j) : FewBreaks (previous g j) := by
    cases j with
    | zero => exact fewBreaks_of_continuous continuous_const
    | succ j => exact hg j
  exact h.simultaneous hy hC (fun j _ c =>
    listed_bernstein_off h.positive h.measurable h.law h.independent h.times (hg j) (hp j) c)

def terminalSign (n : ℕ) (b : ℝ) : Rules :=
  fun j x => if (if j = n then b else 0) < x then 1 else 0

theorem terminalSign_admissible {n : ℕ} {b : ℝ} (hC : 1 ≤ C) (hb : |b| ≤ C * width n) :
    Admissible (terminalSign n b) C n where
  band j _ := by
    apply (RuleBand.shifted (if j = n then b else 0)).mono
    split
    · subst j; exact hb
    · rw [abs_zero]
      exact mul_nonneg (zero_le_one.trans hC) (width_pos j).le
  meas j _ := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const

theorem MeshLaws.sign_event (h : MeshLaws P ε τ) (hy : 1 ≤ y) (hC : 1 ≤ C)
    (n : ℕ) (b : ℝ) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 12 * exp (-y) ∧
      ∀ w ∈ G, DyadicEstimates (preState ε (τ w)) (τ w) (terminalSign n b) C ε y :=
  h.piecewise_event hy hC (fun _ => fewBreaks_sign _)

theorem uniform_chain_tail (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ M : ℕ → ℝ,
      (∀ j < n, |M (j+1) - M j| ≤ B * (1 + ((j+1:ℕ):ℝ))^3 * ((1/2:ℝ)^(1/6:ℝ))^(j+1)) →
      |M n - M m| < δ := by
  let f (j : ℕ) := 8 * B * Tube.chainWeight (j+1)
  have hs : Summable f :=
    ((summable_nat_add_iff 1).mpr Tube.chainWeight_summable).mul_left _
  obtain ⟨m, hm⟩ := Metric.cauchySeq_iff.mp hs.hasSum.tendsto_sum_nat.cauchySeq δ hδ
  refine ⟨m, fun n hn M h => ?_⟩
  have ht : ∑ j ∈ Finset.Ico m n, f j < δ := by
    rw [Finset.sum_Ico_eq_sub _ hn]
    have h' := hm n hn m le_rfl
    rw [Real.dist_eq] at h'
    exact lt_of_le_of_lt (le_abs_self _) h'
  rw [← Finset.sum_Ico_sub M hn]
  apply lt_of_le_of_lt _ ht
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun j hj => (h j (Finset.mem_Ico.mp hj).2).trans ?_
  unfold f Tube.chainWeight
  have h₂ : 1 + ((j+1:ℕ):ℝ) ≤ 2 * ((j+1:ℕ):ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  calc
    _ ≤ B * (2 * ((j+1:ℕ):ℝ))^3 * ((1/2:ℝ)^(1/6:ℝ))^(j+1) := by gcongr
    _ = _ := by ring

/-- The cutoff m is independent of the jump size, the terminal level, the
path and the curve. The time-mass condition is a pathwise implication. -/
theorem shift_cutoff (l : ℕ) (hC : 1 ≤ C) (hy : 1 ≤ y) (hB : 1 ≤ B) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ (J : ℕ) (b ε : ℝ) (s : Finset ℝ) (z : ℝ → ℝ),
      m < J+l → ε ≤ C * width (J+l) → |b| ≤ C * width (J+l) →
      DyadicEstimates z s (terminalSign (J+l) b) C ε y → timePeak z J ≤ B →
      ∀ u, HasEnergyOn u 0 1 1 → (∀ t ∈ Icc (0:ℝ) 1, |u t| ≤ width m) →
      ∀ v, Rounded u (J+l) v →
      |realization ε s (fun t => if b < z t - v t then 1 else 0) -
       realization ε s (fun t => if 0 < z t then 1 else 0)| < δ := by
  have hC0 := zero_le_one.trans hC
  have hB0 := zero_le_one.trans hB
  have hk : 0 ≤ incrementConstant C (roundingCost l) := by
    unfold incrementConstant cellConstant roundingCost; positivity
  obtain ⟨m,hm⟩ := uniform_chain_tail
    (show 0 ≤ incrementConstant C (roundingCost l) * y^2 * B^(5/6:ℝ) by positivity) hδ
  refine ⟨m, ?_⟩
  intro J b ε s z hmn he hb h hq u hu hsmall v hv
  obtain ⟨w,hw⟩ := rounded_chain hu
  let a (j : ℕ) := if j = J+l then v else if j = m then (fun _ => (0:ℝ)) else w j
  have ha (j : ℕ) (_ : j ≤ J+l) : Rounded u j (a j) := by
    unfold a
    split
    · subst j; exact hv
    · split
      · subst j; exact rounded_zero hsmall
      · exact hw j
  have hi := (h J l he (terminalSign_admissible hC hb) u hu a ha).2
  have hh := hm (J+l) hmn.le (chainValue ε s (terminalSign (J+l) b) a z) (by
    intro j hj
    refine (hi j hj).trans ?_
    have hq0 := zero_le_one.trans (timePeak_bounds z J).1
    gcongr)
  have hf : evaluated (terminalSign (J+l) b) a z (J+l) =
      (fun t => if b < z t - v t then (1:ℝ) else 0) := by
    funext t
    simp [evaluated, terminalSign, a]
  have hi₀ : evaluated (terminalSign (J+l) b) a z m =
      (fun t => if 0 < z t then (1:ℝ) else 0) := by
    funext t
    simp [evaluated, terminalSign, a, hmn.ne]
  rwa [chainValue, chainValue, hf, hi₀] at hh

/-- At fixed constants the same cutoff works for every eligible Poisson
model. The single event per model and shift covers every small curve and
every valid terminal approximation, including choices made from the data. -/
theorem simultaneous_shift (l : ℕ) (hC : 1 ≤ C) (hy : 1 ≤ y) (hB : 1 ≤ B) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ (J : ℕ) (b ε : ℝ) (τ : Ω → Finset ℝ),
      m < J+l → ε ≤ C * width (J+l) → |b| ≤ C * width (J+l) → MeshLaws P ε τ →
      ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 12 * exp (-y) ∧
        ∀ w ∈ G, timePeak (preState ε (τ w)) J ≤ B →
        ∀ u, HasEnergyOn u 0 1 1 → (∀ t ∈ Icc (0:ℝ) 1, |u t| ≤ width m) →
        ∀ v, Rounded u (J+l) v →
        |realization ε (τ w) (fun t => if b < preState ε (τ w) t - v t then 1 else 0) -
         realization ε (τ w) (fun t => if 0 < preState ε (τ w) t then 1 else 0)| < δ := by
  obtain ⟨m,hm⟩ := shift_cutoff l hC hy hB hδ
  refine ⟨m, ?_⟩
  intro J b ε τ hj he hb h
  obtain ⟨G,hg,hp,hs⟩ := h.sign_event hy hC (J+l) b
  exact ⟨G,hg,hp,fun w hw => hm J b ε (τ w) _ hj he hb (hs w hw)⟩

end OracleCount
