module

public import SharpCount.Shift
public import SharpRisk.Model
public import Mathlib.MeasureTheory.Group.IntegralConvolution

/-! # Gaussian walks that stay in given sets

The walk starts at x and makes the steps a 0 g 0, a 1 g 1, … with independent standard normal g.

* `stay n a D x`: the probability that the walk is in D k for all k ≤ n (`stay_eq`).
* `stay_append`: two stretches of the walk, one after the other.
* `barrier`: a function that grows in the mean along the walk, is at most 1, and is at most 0
  outside D, is a lower bound for this probability. This is Lemma 4 of
  `oracle/notes/wip/mesh-lower.md`. The steps may have any widths.
* `heat h s`: the mean of h after a normal step of variance s, and its semigroup property. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk

/-- The standard normal law. -/
abbrev nor : Measure ℝ := gaussianReal 0 1

/-- The probability that the walk from x with steps a k g k is in D k for all k ≤ n. -/
def stay : ℕ → (ℕ → ℝ) → (ℕ → Set ℝ) → ℝ → ℝ
  | 0, _, D, x => (D 0).indicator (fun _ => 1) x
  | n+1, a, D, x => (D 0).indicator (fun x =>
      ∫ z, stay n (fun k => a (k+1)) (fun k => D (k+1)) (x + a 0 * z) ∂nor) x

variable {n m : ℕ} {a : ℕ → ℝ} {D D' : ℕ → Set ℝ} {x : ℝ}

theorem stay_meas (n : ℕ) (a : ℕ → ℝ) (hD : ∀ k, MeasurableSet (D k)) :
    Measurable (stay n a D) := by
  induction n generalizing a D with
  | zero => exact measurable_const.indicator (hD 0)
  | succ n ih =>
    have h1 := ih (fun k => a (k+1)) (D := fun k => D (k+1)) fun k => hD (k+1)
    refine Measurable.indicator ?_ (hD 0)
    have h2 : StronglyMeasurable (Function.uncurry fun (x z : ℝ) =>
        stay n (fun k => a (k+1)) (fun k => D (k+1)) (x + a 0 * z)) :=
      (h1.comp (by fun_prop)).stronglyMeasurable
    exact h2.integral_prod_right.measurable

theorem stay_nonneg (n : ℕ) (a : ℕ → ℝ) (D : ℕ → Set ℝ) (x : ℝ) : 0 ≤ stay n a D x := by
  induction n generalizing a D x with
  | zero => exact indicator_nonneg (fun _ _ => zero_le_one) _
  | succ n ih => exact indicator_nonneg (fun _ _ => integral_nonneg fun _ => ih _ _ _) _

theorem stay_le_one (n : ℕ) (a : ℕ → ℝ) (hD : ∀ k, MeasurableSet (D k)) (x : ℝ) :
    stay n a D x ≤ 1 := by
  induction n generalizing a D x with
  | zero => exact indicator_le_self' (fun _ _ => zero_le_one) _
  | succ n ih =>
    refine indicator_le' (fun _ _ => ?_) (fun _ _ => zero_le_one) x
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => stay_nonneg _ _ _ _)
      (integrable_const 1) (ae_of_all _ fun _ => ih _ (fun k => hD (k+1)) _)).trans_eq ?_
    simp

theorem stay_int (n : ℕ) (a : ℕ → ℝ) (hD : ∀ k, MeasurableSet (D k)) (x b : ℝ) :
    Integrable (fun z => stay n a D (x + b * z)) nor := by
  refine (integrable_const (1:ℝ)).mono'
    ((stay_meas n a hD).comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (stay_nonneg _ _ _ _)]
  exact stay_le_one n a hD _

theorem stay_mem (h : x ∉ D 0) : stay n a D x = 0 := by
  cases n <;> simp [stay, h]

theorem stay_succ (h : x ∈ D 0) : stay (n+1) a D x =
    ∫ z, stay n (fun k => a (k+1)) (fun k => D (k+1)) (x + a 0 * z) ∂nor := by
  rw [stay, indicator_of_mem h]

theorem stay_mono (hD : ∀ k, MeasurableSet (D k)) (hD' : ∀ k, MeasurableSet (D' k))
    (h : ∀ k ≤ n, D k ⊆ D' k) (x : ℝ) : stay n a D x ≤ stay n a D' x := by
  induction n generalizing a D D' x with
  | zero => exact indicator_le_indicator_of_subset (h 0 le_rfl) (fun _ => zero_le_one) x
  | succ n ih =>
    by_cases hx : x ∈ D 0
    · rw [stay_succ hx, stay_succ (h 0 (Nat.zero_le _) hx)]
      exact integral_mono (stay_int _ _ (fun k => hD (k+1)) _ _)
        (stay_int _ _ (fun k => hD' (k+1)) _ _)
        fun z => ih (fun k => hD (k+1)) (fun k => hD' (k+1)) (fun k hk => h _ (by omega)) _
    · rw [stay_mem hx]; exact stay_nonneg _ _ _ _

/-- Only the first n steps and the first n+1 sets matter. -/
theorem stay_congr {a' : ℕ → ℝ} (ha : ∀ k < n, a k = a' k) (h : ∀ k ≤ n, D k = D' k) (x : ℝ) :
    stay n a D x = stay n a' D' x := by
  induction n generalizing a a' D D' x with
  | zero => simp only [stay, h 0 le_rfl]
  | succ n ih =>
    simp only [stay, h 0 (Nat.zero_le _), ha 0 (Nat.succ_pos _)]
    congr 1
    funext y
    exact integral_congr_ae (ae_of_all _ fun z =>
      ih (fun k hk => ha _ (by omega)) (fun k hk => h _ (by omega)) _)

/-- Two stretches: the first one ends in E, and from E the second one succeeds with probability
at least c. -/
theorem stay_append (hD : ∀ k, MeasurableSet (D k)) {E : Set ℝ} (hE : MeasurableSet E) {c : ℝ}
    (h : ∀ y ∈ E, c ≤ stay n (fun k => a (m+k)) (fun k => D (m+k)) y) (x : ℝ) :
    c * stay m a (fun k => if k = m then E else D k) x ≤ stay (m+n) a D x := by
  induction m generalizing a D x with
  | zero =>
    simp only [Nat.zero_add] at h ⊢
    by_cases hx : x ∈ E
    · simpa [stay, hx] using h x hx
    · simp only [stay, ite_true, indicator_of_notMem hx, mul_zero]
      exact stay_nonneg _ _ _ _
  | succ m ih =>
    have hD' : ∀ k, MeasurableSet (if k = m+1 then E else D k) := fun k => by
      split_ifs; exacts [hE, hD k]
    have h0 : (if 0 = m+1 then E else D 0) = D 0 := ite_eq_right (by omega)
    rw [show m+1+n = m+n+1 by ring]
    by_cases hx : x ∈ D 0
    · rw [stay_succ hx, stay_succ (by rw [h0]; exact hx), ← integral_const_mul]
      refine integral_mono ((stay_int _ _ (fun k => hD' (k+1)) _ _).const_mul c)
        (stay_int _ _ (fun k => hD (k+1)) _ _) fun z => ?_
      refine le_trans (le_of_eq ?_) (ih (fun k => hD (k+1)) (fun y hy => ?_) _)
      · simp only [Nat.add_right_cancel_iff]
      · have := h y hy
        simpa only [show ∀ k, m+1+k = m+k+1 from fun k => by ring] using this
    · rw [stay_mem (by rw [h0]; exact hx), mul_zero]; exact stay_nonneg _ _ _ _

/-- **Lower barriers.** -/
theorem barrier {v : ℕ → ℝ → ℝ} (hD : ∀ k, MeasurableSet (D k))
    (h1 : ∀ y, v n y ≤ 1) (h0 : ∀ k ≤ n, ∀ y, y ∉ D k → v k y ≤ 0)
    (hi : ∀ k < n, ∀ y, Integrable (fun z => v (k+1) (y + a k * z)) nor)
    (hs : ∀ k < n, ∀ y ∈ D k, v k y ≤ ∫ z, v (k+1) (y + a k * z) ∂nor) (x : ℝ) :
    v 0 x ≤ stay n a D x := by
  induction n generalizing a D v x with
  | zero =>
    by_cases hx : x ∈ D 0
    · simpa [stay, hx] using h1 x
    · rw [stay_mem hx]; exact h0 0 le_rfl x hx
  | succ n ih =>
    by_cases hx : x ∈ D 0
    · rw [stay_succ hx]
      refine (hs 0 (Nat.succ_pos _) x hx).trans (integral_mono (hi 0 (Nat.succ_pos _) x)
        (stay_int _ _ (fun k => hD (k+1)) _ _) fun z => ?_)
      exact ih (v := fun k => v (k+1)) (fun k => hD (k+1)) h1 (fun k hk => h0 _ (by omega))
        (fun k hk => hi _ (by omega)) (fun k hk => hs _ (by omega)) _
    · rw [stay_mem hx]; exact h0 0 (Nat.zero_le _) x hx

/-! ### The walk on `gaussLaw` -/

/-- Position of the walk after k steps. -/
def walk (a : ℕ → ℝ) (x : ℝ) (g : ℕ → ℝ) (k : ℕ) : ℝ := x + ∑ l ∈ Finset.range k, a l * g l

theorem walk_zero (a : ℕ → ℝ) (x : ℝ) (g : ℕ → ℝ) : walk a x g 0 = x := by simp [walk]

theorem walk_succ (a : ℕ → ℝ) (x : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    walk a x g (k+1) = walk (fun k => a (k+1)) (x + a 0 * g 0) (fun k => g (k+1)) k := by
  simp only [walk, Finset.sum_range_succ', add_assoc]
  congr 1; ring

theorem walk_meas (a : ℕ → ℝ) (x : ℝ) (k : ℕ) : Measurable fun g => walk a x g k := by
  unfold walk; fun_prop

/-- The event that the walk is in D k for all k ≤ n. -/
def stayEv (n : ℕ) (a : ℕ → ℝ) (D : ℕ → Set ℝ) (x : ℝ) : Set (ℕ → ℝ) :=
  {g | ∀ k ≤ n, walk a x g k ∈ D k}

theorem stayEv_meas (n : ℕ) (a : ℕ → ℝ) (hD : ∀ k, MeasurableSet (D k)) (x : ℝ) :
    MeasurableSet (stayEv n a D x) := by
  have : stayEv n a D x = ⋂ k, ⋂ (_ : k ≤ n), (fun g => walk a x g k) ⁻¹' D k := by
    ext g; simp [stayEv]
  rw [this]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => walk_meas a x k (hD k)

theorem stay_eq (n : ℕ) (a : ℕ → ℝ) (hD : ∀ k, MeasurableSet (D k)) (x : ℝ) :
    gaussLaw.real (stayEv n a D x) = stay n a D x := by
  induction n generalizing a D x with
  | zero =>
    by_cases hx : x ∈ D 0
    · have : stayEv 0 a D x = univ := by ext g; simp [stayEv, walk_zero, hx]
      rw [this]; simp [stay, hx]
    · have : stayEv 0 a D x = ∅ := by ext g; simp [stayEv, walk_zero, hx]
      rw [this]; simp [stay, hx]
  | succ n ih =>
    by_cases hx : x ∈ D 0
    · rw [stay_succ hx]
      have hm := stayEv_meas (n+1) a hD x
      have hD1 : ∀ k, MeasurableSet (D (k+1)) := fun k => hD (k+1)
      have e (z : ℝ) (g : ℕ → ℝ) : Function.update g 0 z ∈ stayEv (n+1) a D x ↔
          (fun k => g (1+k)) ∈ stayEv n (fun k => a (k+1)) (fun k => D (k+1)) (x + a 0 * z) := by
        have e2 (k : ℕ) : walk a x (Function.update g 0 z) (k+1) =
            walk (fun k => a (k+1)) (x + a 0 * z) (fun k => g (1+k)) k := by
          rw [walk_succ, Function.update_self]
          congr 1
          funext k; rw [Function.update_of_ne (Nat.succ_ne_zero k), add_comm]
        simp only [stayEv, mem_ofPred_eq]
        constructor
        · intro h k hk; rw [← e2]; exact h (k+1) (by omega)
        · intro h k hk
          rcases k with _ | k
          · rw [walk_zero]; exact hx
          · rw [e2]; exact h k (by omega)
      have h1 := _root_.OracleCount.SharpCount.Mesh.gauss_update 0
      have hu := _root_.OracleCount.SharpCount.Mesh.update_measurable 0
      rw [measureReal_def, ← h1, Measure.map_apply hu hm, Measure.prod_apply (hu hm),
        ← integral_toReal]
      · refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only
        rw [← ih _ hD1, measureReal_def]
        have h3 : Prod.mk z ⁻¹' ((fun p : ℝ × (ℕ → ℝ) => Function.update p.2 0 p.1) ⁻¹'
            stayEv (n+1) a D x) = (fun (g : ℕ → ℝ) k => g (1+k)) ⁻¹'
              stayEv n (fun k => a (k+1)) (fun k => D (k+1)) (x + a 0 * z) := by
          ext g; exact e z g
        rw [h3, ← Measure.map_apply (by fun_prop) (stayEv_meas n _ hD1 _), gaussLaw_shift 1]
      · exact (measurable_measure_prodMk_left (hu hm)).aemeasurable
      · exact ae_of_all _ fun z => measure_lt_top _ _
    · have : stayEv (n+1) a D x = ∅ := by
        ext g
        simp only [stayEv, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
        exact ⟨0, Nat.zero_le _, by rw [walk_zero]; exact hx⟩
      rw [this, stay_mem hx]; simp

/-! ### Normal averages -/

/-- Mean of h after a normal step of variance s. -/
def heat (h : ℝ → ℝ) (s : ℝ≥0) (z : ℝ) : ℝ := ∫ y, h (z + y) ∂gaussianReal 0 s

theorem heat_zero (h : ℝ → ℝ) (z : ℝ) : heat h 0 z = h z := by simp [heat]

/-- The square of a step, as a variance. -/
def sqn (a : ℝ) : ℝ≥0 := NNReal.mk (a^2) (sq_nonneg a)

theorem sqn_coe (a : ℝ) : (sqn a : ℝ) = a^2 := rfl

theorem nor_scale (a : ℝ) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ z, F (a * z) ∂nor = ∫ y, F y ∂gaussianReal 0 (sqn a) := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) a
  rw [mul_zero, mul_one] at h
  rw [sqn, ← h, integral_map (by fun_prop) hF.aestronglyMeasurable]

theorem heat_meas {h : ℝ → ℝ} (hh : Measurable h) (s : ℝ≥0) : Measurable (heat h s) := by
  have h2 : StronglyMeasurable (Function.uncurry fun (z y : ℝ) => h (z + y)) :=
    (hh.comp (by fun_prop)).stronglyMeasurable
  exact h2.integral_prod_right.measurable

theorem heat_abs {h : ℝ → ℝ} {K : ℝ} (hK : ∀ y, |h y| ≤ K) (s : ℝ≥0) (z : ℝ) :
    |heat h s z| ≤ K := by
  have := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 s) (f := fun y => h (z + y))
    (ae_of_all _ fun y => hK (z+y))
  simpa [heat] using this

/-- Two normal steps are one. -/
theorem heat_step {h : ℝ → ℝ} (hh : Measurable h) {K : ℝ} (hK : ∀ y, |h y| ≤ K) (a : ℝ)
    (s : ℝ≥0) (z : ℝ) :
    ∫ u, heat h s (z + a * u) ∂nor = heat h ((sqn a) + s) z := by
  rw [nor_scale a (F := fun y => heat h s (z + y)) ((heat_meas hh s).comp (by fun_prop))]
  have h1 := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := (sqn a)) (v₂ := s)
  rw [add_zero] at h1
  unfold heat
  rw [← h1, integral_conv]
  · simp only [add_assoc]
  · refine (integrable_const K).mono' (hh.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun y => hK _)

end OracleCount.MeshExcess
