module

public import EqualSpacing.Hit
import Mathlib.Tactic

/-! # The swept set of an interval

For B = (0,L) the swept set has length at most L + R, and at least L + min(R,L), where
R = max S - min S is the range of the walk. The mean of R is 2 `meanMax`, since S and -S have the
same law. -/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.EqualSpacing

variable {m : ℕ} (g z : Fin m → ℝ)

/-- The maximum of the walk. -/
def top : ℝ := ⨆ k, walk g z k

/-- The range, the maximum of S plus the maximum of -S. -/
def width : ℝ := top g z + top g (-z)

theorem walk_neg (k : Fin (m + 1)) : walk g (-z) k = -walk g z k := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    simp only [walk, Fin.partialSum_succ] at ih ⊢
    rw [ih]; simp; ring

theorem walk_le_top (k : Fin (m + 1)) : walk g z k ≤ top g z :=
  le_ciSup (Set.finite_range _).bddAbove k

theorem exists_top : ∃ k, walk g z k = top g z := exists_eq_ciSup_of_finite

theorem top_nonneg : 0 ≤ top g z := by simpa using walk_le_top g z 0

theorem width_nonneg : 0 ≤ width g z := add_nonneg (top_nonneg g z) (top_nonneg g _)

theorem walk_le_sum : ∀ {m : ℕ} (g z : Fin m → ℝ) (k : Fin (m + 1)),
    walk g z k ≤ ∑ j, √(g j) * |z j|
  | 0, g, z, k => by rw [Fin.fin_one_eq_zero k]; simp
  | m + 1, g, z, k => by
    induction k using Fin.cases with
    | zero => rw [walk_zero]; positivity
    | succ k =>
      rw [walk_succ, Fin.sum_univ_succ]
      exact add_le_add (by gcongr; exact le_abs_self _) (walk_le_sum (Fin.tail g) (Fin.tail z) k)

theorem top_le_sum : top g z ≤ ∑ j, √(g j) * |z j| := ciSup_le (walk_le_sum g z)

@[fun_prop] theorem measurable_top : Measurable (top g) := Measurable.iSup fun k => by fun_prop

@[fun_prop] theorem measurable_width : Measurable (width g) := by unfold width; fun_prop

theorem integrable_abs_step (j : Fin m) :
    Integrable (fun z : Fin m → ℝ => √(g j) * |z j|) (noise m) := by
  have h : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl |>.abs
  have e := measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) j
  exact (e.integrable_comp_of_integrable h).const_mul _

theorem integrable_top : Integrable (top g) (noise m) := by
  refine (integrable_finsetSum univ fun j _ => integrable_abs_step g j).mono'
    (by fun_prop) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (top_nonneg g z)]
  exact top_le_sum g z

theorem noise_neg : MeasurePreserving (fun z : Fin m → ℝ => -z) (noise m) (noise m) :=
  measurePreserving_pi _ _ (f := fun _ x => -x) fun _ =>
    ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩

theorem integrable_width : Integrable (width g) (noise m) :=
  (integrable_top g).add (noise_neg.integrable_comp_of_integrable (integrable_top g))

theorem integral_width : ∫ z, width g z ∂noise m = 2 * meanMax g := by
  have h := noise_neg.integral_comp' (f := MeasurableEquiv.neg (Fin m → ℝ)) (top g)
  have h2 : ∫ z, top g (-z) ∂noise m = ∫ z, top g z ∂noise m := h
  refine (integral_add (integrable_top g)
    (noise_neg.integrable_comp_of_integrable (integrable_top g))).trans ?_
  exact (congrArg _ h2).trans (two_mul _).symm

theorem meanMax_nonneg : 0 ≤ meanMax g := integral_nonneg (top_nonneg g)

/-- The mean maximum grows at most linearly in the number of steps. -/
theorem meanMax_le {G : ℝ} (hG : ∀ j, g j ≤ G) :
    meanMax g ≤ (m + 1) * (√G * ∫ x, |x| ∂gaussianReal 0 1) := by
  have h0 : 0 ≤ ∫ x, |x| ∂gaussianReal 0 1 := integral_nonneg fun _ => abs_nonneg _
  have h1 : ∀ j : Fin m, ∫ z, √(g j) * |z j| ∂noise m = √(g j) * ∫ x, |x| ∂gaussianReal 0 1 :=
    fun j => by
      rw [integral_const_mul]
      congr 1
      exact integral_comp_eval (μ := fun _ : Fin m => gaussianReal 0 1) (i := j)
        (f := fun x : ℝ => |x|) (by fun_prop)
  calc meanMax g ≤ ∫ z, ∑ j, √(g j) * |z j| ∂noise m :=
        integral_mono (integrable_top g)
          (integrable_finsetSum univ fun j _ => integrable_abs_step g j) (top_le_sum g)
    _ = ∑ j, √(g j) * ∫ x, |x| ∂gaussianReal 0 1 := by
        rw [integral_finsetSum _ fun j _ => integrable_abs_step g j]
        exact sum_congr rfl fun j _ => h1 j
    _ ≤ ∑ _j : Fin m, √G * ∫ x, |x| ∂gaussianReal 0 1 := by
        gcongr with j; exact hG j
    _ = m * (√G * ∫ x, |x| ∂gaussianReal 0 1) := by simp
    _ ≤ _ := by gcongr; linarith

/-! ### One path -/

variable {L : ℝ}

theorem swept_subset : {x | ∃ k, x + walk g z k ∈ Set.Ioo 0 L} ⊆
    Set.Ioo (-top g z) (L + top g (-z)) := by
  rintro x ⟨k, h1, h2⟩
  have h3 := walk_le_top g z k
  have h4 := walk_le_top g (-z) k
  rw [walk_neg] at h4
  exact ⟨by linarith, by linarith⟩

theorem swept_path_le (hL : 0 ≤ L) :
    volume.real {x | ∃ k, x + walk g z k ∈ Set.Ioo 0 L} ≤ L + width g z := by
  refine (measureReal_mono (swept_subset g z) (by finiteness)).trans_eq ?_
  rw [Real.volume_real_Ioo_of_le]
  · rw [width]; ring
  · linarith [top_nonneg g z, top_nonneg g (-z)]

theorem le_swept_path (hL : 0 ≤ L) :
    L + min (width g z) L ≤ volume.real {x | ∃ k, x + walk g z k ∈ Set.Ioo 0 L} := by
  obtain ⟨k, hk⟩ := exists_top g z
  obtain ⟨l, hl⟩ := exists_top g (-z)
  rw [walk_neg] at hl
  have hw := width_nonneg g z
  set a := top g z
  set b := top g (-z)
  have hab : width g z = a + b := rfl
  have h1 : Set.Ioo (-a) (L - a) ∪ Set.Ioo (max (L - a) b) (L + b) ⊆
      {x | ∃ k, x + walk g z k ∈ Set.Ioo 0 L} := by
    rintro x (hx | hx)
    · exact ⟨k, by rw [hk]; linarith [hx.1], by rw [hk]; linarith [hx.2]⟩
    · have := (max_lt_iff.1 hx.1).2
      exact ⟨l, by linarith, by linarith [hx.2]⟩
  have h2 : Disjoint (Set.Ioo (-a) (L - a)) (Set.Ioo (max (L - a) b) (L + b)) :=
    Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, (max_lt_iff.1 hx'.1).1]
  refine le_trans (le_of_eq ?_) (measureReal_mono h1
    (ne_top_of_le_ne_top (by finiteness) (measure_mono (swept_subset g z))))
  rw [measureReal_union h2 measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith),
    Real.volume_real_Ioo_of_le (max_le (by linarith) (by linarith)), hab]
  rcases le_total (L - a) b with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]; ring
  · rw [max_eq_left h, min_eq_left (by linarith)]; ring

/-! ### The mean -/

theorem integrable_swept (hL : 0 ≤ L) :
    Integrable (fun z => volume.real {x | ∃ k, x + walk g z k ∈ Set.Ioo 0 L}) (noise m) := by
  have h : Measurable fun z => volume.real {x | ∃ k, x + walk g z k ∈ Set.Ioo 0 L} :=
    (measurable_measure_prodMk_right (measurableSet_visit measurableSet_Ioo g)).ennreal_toReal
  refine ((integrable_const L).add (integrable_width g)).mono' h.aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact swept_path_le g z hL

theorem meanSwept_interval_le (hL : 0 ≤ L) :
    meanSwept (Set.Ioo 0 L) g ≤ L + 2 * meanMax g := by
  refine (integral_mono (integrable_swept g hL) ((integrable_const L).add (integrable_width g))
    fun z => swept_path_le g z hL).trans_eq ?_
  refine (integral_add (integrable_const L) (integrable_width g)).trans ?_
  rw [integral_width]; simp

theorem integrable_min (hL : 0 ≤ L) : Integrable (fun z => min (width g z) L) (noise m) := by
  refine (integrable_width g).mono' (by fun_prop) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (le_min (width_nonneg g z) hL)]
  exact min_le_left _ _

theorem le_meanSwept_interval (hL : 0 ≤ L) :
    L + ∫ z, min (width g z) L ∂noise m ≤ meanSwept (Set.Ioo 0 L) g := by
  refine le_trans (le_of_eq ?_) (integral_mono ((integrable_const L).add (integrable_min g hL))
    (integrable_swept g hL) fun z => le_swept_path g z hL)
  refine Eq.trans ?_ (integral_add (integrable_const L) (integrable_min g hL)).symm
  simp

theorem min_bounds (hL : 0 ≤ L) : 0 ≤ ∫ z, min (width g z) L ∂noise m ∧
    ∫ z, min (width g z) L ∂noise m ≤ 2 * meanMax g := by
  refine ⟨integral_nonneg fun z => le_min (width_nonneg g z) hL, ?_⟩
  rw [← integral_width]
  exact integral_mono (integrable_min g hL) (integrable_width g) fun z => min_le_left _ _

theorem tendsto_min :
    Tendsto (fun N : ℕ => ∫ z, min (width g z) N ∂noise m) atTop (𝓝 (2 * meanMax g)) := by
  rw [← integral_width]
  refine tendsto_integral_of_dominated_convergence (width g) (fun N => by fun_prop)
    (integrable_width g) (fun N => .of_forall fun z => ?_) (.of_forall fun z => ?_)
  · rw [Real.norm_of_nonneg (le_min (width_nonneg g z) N.cast_nonneg)]
    exact min_le_left _ _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈width g z⌉₊] with N hN
    exact (min_eq_left (Nat.ceil_le.1 hN)).symm

end OracleCount.EqualSpacing
