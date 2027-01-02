module

public import RegularSecond.Aggregate.Benchmark

public import GeneralPilot.CV

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

variable {n : ℕ}

theorem distance_meas (m : ℕ) {g : (Fin n → ℝ) → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g)) :
    Measurable fun X => distance m X (g X) := by
  have hcount : Measurable (Function.uncurry (count (n := n) (1 / m) 0)) :=
    measurable_from_prod_countable_left fun j => measurable_count _ _ _ j
  have hhist : Measurable (fun z : (Fin n → ℝ) × ℝ => hist (1 / m) 0 z.1 z.2) :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hcount.comp
      (measurable_fst.prodMk ((measurable_bin (1 / m) 0).comp measurable_snd)))).div_const _
  simp only [distance, ii_eq]
  exact (((hhist.sub hg).pow_const 2).stronglyMeasurable.integral_prod_right'
    (ν := unitVol)).measurable

theorem weight_meas (n : ℕ) (c : ℝ) : Measurable (fun X => globalWeight n X c) := by
  let J := cells n c
  have hd (i : Fin n) : Measurable (fun X : Fin n → ℝ => hatKernel J (X i) (X i)) :=
    by simpa only [Function.comp_def, Function.uncurry] using
      (hatKernel_cont J).measurable.comp (show Measurable (fun X : Fin n → ℝ => (X i,X i)) by fun_prop)
  have hp (i : Fin n) : Measurable (fun X : Fin n → ℝ => splinePilot J X (X i)) :=
    by simpa only [Function.comp_def, id_eq, splinePilot] using
      (linPilot_meas (n := n) (hatKernel_cont J).measurable).comp (show Measurable (fun X : Fin n → ℝ => (X,X i)) by fun_prop)
  unfold globalWeight
  dsimp only
  have h1 := Finset.measurable_sum Finset.univ (fun i _ => hd i)
  have h2 := Finset.measurable_sum Finset.univ (fun i _ => hp i)
  unfold J at h1 h2
  fun_prop

theorem local_meas (h : ℝ → ℝ) (hh : Continuous h) (k m : ℕ) :
    Measurable (fun X : Fin n → ℝ => component h (localWeight h k) ⟨n,X⟩ m) := by
  have h1 : Measurable (fun X : Fin n → ℝ => emp ⟨n,X⟩ h) := by
    exact (Finset.measurable_sum (f := fun i (X : Fin n → ℝ) => h (X i)) Finset.univ
      (fun i _ => hh.measurable.comp (measurable_pi_apply i))).div_const (n:ℝ)
  have h2 : Measurable (fun X : Fin n → ℝ => emp ⟨n,X⟩ fun y => h y ^ 2) := by
    exact (Finset.measurable_sum (f := fun i (X : Fin n → ℝ) => h (X i)^2) Finset.univ
      (fun i _ => (hh.measurable.comp (measurable_pi_apply i)).pow_const 2)).div_const (n:ℝ)
  have h3 : Measurable (fun X : Fin n → ℝ => localWeight h k ⟨n,X⟩) := by
    simp only [localWeight, N]
    refine Measurable.ite (measurableSet_le measurable_const (h1.mul_const _)) ?_ measurable_const
    fun_prop
  refine h3.mul (distance_meas m (g := fun X => model h (emp ⟨n,X⟩ h)) ?_)
  exact measurable_const.add ((h1.comp measurable_fst).mul (hh.measurable.comp measurable_snd))

theorem score_meas (n m : ℕ) : Measurable (empiricalUnit n m) := by
  refine Measurable.add (f := globalScore n m) (g := auxiliary n m) ?_ ?_
  · unfold globalScore mix
    apply Finset.measurable_sum
    intro c _
    apply (weight_meas n c).mul
    exact distance_meas m (g := splinePilot (cells n c))
      (linPilot_meas (n := n) (hatKernel_cont _).measurable)
  · unfold auxiliary
    refine Measurable.add (measurable_const.mul (distance_meas m (g := fun _ _ => 1)
      measurable_const)) ?_
    refine Finset.measurable_sum _ fun w _ => ?_
    dsimp only
    refine Finset.measurable_sum _ fun j _ => ?_
    have h := local_meas (n := n) _ (hat_feature w (j * max 1 (w / 4))).cont
      (Finset.range (64 / max 1 (w / 4) + 1)).card m
    simp only [component, localWeight, ite_mul, zero_mul] at h
    exact h

/-- The same downward tie break as the Python selector. -/
theorem measurable_winner (hf : UnitDensity f f') :
    ∀ᶠ n : ℕ in atTop, ∃ s : (Fin n → ℝ) → ℕ, Measurable s ∧
      ∀ X, Wins X (s X) ∧ ∀ m, Wins X m → s X ≤ m := by
  classical
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  filter_upwards [ceil_facts hA, near_menu hA, Noise.menu_facts] with n hc hm hp
  have mem (m : ℕ) : m ∈ Noise.menuF n ↔ m ∈ menu n :=
    Noise.mem_menuF.trans ⟨fun h => h.2, fun h => ⟨hp.2 m h, h⟩⟩
  have hne : (Noise.menuF n).Nonempty := ⟨_, (mem _).mpr (hm _ hc.1)⟩
  have hex (X : Fin n → ℝ) : ∃ m, Wins X m := by
    obtain ⟨m, h1, h2⟩ := Finset.exists_min_image _ (fun m => empiricalUnit n m X) hne
    exact ⟨m, (mem m).mp h1, fun k hk => h2 k ((mem _).mpr hk)⟩
  have hmeas (m : ℕ) : MeasurableSet {X : Fin n → ℝ | Wins X m} := by
    by_cases h : m ∈ menu n
    · simp only [Wins, h, true_and, ofPred_forall]
      exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        measurableSet_le (score_meas n m) (score_meas n k)
    · simp [Wins, h]
  exact ⟨fun X => Nat.find (hex X), measurable_find hex hmeas, fun X =>
    ⟨Nat.find_spec (hex X), fun _ h => Nat.find_min' (hex X) h⟩⟩

end OracleCount.RegularSecond.Aggregate
