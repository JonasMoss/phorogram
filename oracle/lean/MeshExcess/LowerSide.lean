module

public import MeshExcess.LowerTube
public import MeshExcess.LowerCost

/-! # One side of the peak has probability at least c √r

The path starts at the peak and its first step has variance r. The walk passes four stages
(section 5 of `oracle/notes/wip/mesh-lower.md`).

1. The first step ends between √r and 2√r.
2. Up to a small fixed time the walk stays above a steep line. This costs a factor √r.
3. The walk follows a curve f: up to 6, then down to -1/5, then flat.
4. The walk stays in a cone.

The result is `side_prob`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk

/-- The condition on the height after k steps. -/
def sideD (a : ℕ → ℝ) (k : ℕ) : Set ℝ :=
  {y | (k = 1 → y ≤ 2 * √(a 0 ^ 2)) ∧ (k ≠ 0 → Shape (a 0 ^ 2) (clock a k) y)}

theorem shape_meas (r d : ℝ) : MeasurableSet {y | Shape r d y} := by
  unfold Shape
  have m1 (P : Prop) (s : Set ℝ) (h : MeasurableSet s) : MeasurableSet {y | P → y ∈ s} := by
    by_cases hP : P <;> simp [hP, h]
  have m2 (c : ℝ) : MeasurableSet {y : ℝ | c ≤ y} := measurableSet_le measurable_const measurable_id
  have m3 (c e : ℝ) : MeasurableSet {y : ℝ | |y + e| ≤ c} :=
    measurableSet_le (by fun_prop) measurable_const
  refine (m1 _ _ (m2 _)).inter ((m1 _ _ (m1 _ _ (m2 _))).inter
    ((m1 _ _ (m1 _ _ (m2 _))).inter (m1 _ _ (m3 _ _))))

theorem sideD_meas (a : ℕ → ℝ) (k : ℕ) : MeasurableSet (sideD a k) := by
  have h1 : MeasurableSet {y : ℝ | k = 1 → y ≤ 2 * √(a 0 ^ 2)} := by
    by_cases h : k = 1
    · simp only [h, true_imp_iff]; exact measurableSet_Iic
    · simp [h]
  have h2 : MeasurableSet {y : ℝ | k ≠ 0 → Shape (a 0 ^ 2) (clock a k) y} := by
    by_cases h : k = 0
    · simp [h]
    · simpa [h] using shape_meas _ _
  exact h1.inter h2

theorem stay_shift (n : ℕ) (a : ℕ → ℝ) (D : ℕ → Set ℝ) (x c : ℝ) :
    stay n a D (x + c) = stay n a (fun k => {y | y + c ∈ D k}) x := by
  induction n generalizing a D x with
  | zero => simp only [stay, indicator, mem_ofPred_eq]
  | succ n ih =>
    simp only [stay, indicator, mem_ofPred_eq]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [← ih, add_right_comm]

/-- Probability of a first step between 1 and 2 deviations. -/
def stepC : ℝ := nor.real (Icc 1 2)

theorem stepC_pos : 0 < stepC := by
  have h : nor (Icc 1 2) ≠ 0 := by
    intro h
    have h2 : (volume : Measure ℝ) ≪ nor := gaussianReal_absolutelyContinuous' 0 one_ne_zero
    have := h2 h
    simp at this
  exact ENNReal.toReal_pos h (measure_ne_top _ _)

/-! ### The curve -/

/-- The curve of stage 3, from height h at time s. -/
def curve (h s t : ℝ) : ℝ :=
  max (-(1/5)) (min (min (h + 16000*(t - s)) 6) (6 - 6200*(t - (1 - 1/1000))))

theorem curve_lip (h s t t' : ℝ) : |curve h s t' - curve h s t| ≤ 16000 * |t' - t| := by
  unfold curve
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (le_of_eq ?_) (by simp))
    rw [show h + 16000*(t' - s) - (h + 16000*(t - s)) = 16000 * (t' - t) by ring, abs_mul]
    norm_num
  · rw [show 6 - 6200*(t' - (1 - 1/1000)) - (6 - 6200*(t - (1 - 1/1000))) =
      -6200 * (t' - t) by ring, abs_mul]
    have := abs_nonneg (t' - t)
    norm_num; linarith

theorem curve_start {h s : ℝ} (h0 : 0 ≤ h) (h6 : h ≤ 6) (hs : s ≤ 1/2) : curve h s s = h := by
  unfold curve
  rw [sub_self, mul_zero, add_zero, min_eq_left h6, min_eq_left (by linarith),
    max_eq_right (by linarith)]

theorem curve_late {h s t : ℝ} (ht : 1 ≤ t) :
    curve h s t = -(1/5) := by
  unfold curve
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- Near the curve the walk has the right shape. -/
theorem curve_shape {r h s t y : ℝ} (hr1 : √r ≤ 1/10^5) (h1 : √r/2 + 40*s + 1/10^4 ≤ h)
    (hs2 : s ≤ 1/2000) (hst : s ≤ t) (hy : |y - curve h s t| ≤ 1/10^6) :
    Shape r t y := by
  have hq := Real.sqrt_nonneg r
  rw [abs_le] at hy
  have low {c : ℝ} (hc : c ≤ h + 16000*(t - s)) (hc6 : c ≤ 6)
      (hc' : c ≤ 6 - 6200*(t - (1 - 1/1000))) : c ≤ curve h s t :=
    (le_min (le_min hc hc6) hc').trans (le_max_right _ _)
  refine ⟨fun ht => ?_, fun ht ht' => ?_, fun _ _ => ?_, fun ht => ?_⟩
  · have := low (c := √r/2 + 40*t + 1/10^4) (by linarith) (by linarith) (by linarith)
    linarith
  · have := low (c := 6) (by linarith) le_rfl (by linarith)
    linarith
  · have : -(1/5) ≤ curve h s t := le_max_left _ _
    linarith
  · rw [curve_late ht] at hy
    have : 0 ≤ max (t - 20) 0 := le_max_right _ _
    rw [abs_le]; constructor <;> linarith

/-! ### The stages -/

theorem stage_one {a : ℕ → ℝ} (h0 : 0 < a 0) :
    stepC ≤ stay 1 a (fun k => if k = 1 then Icc (a 0) (2 * a 0) else sideD a k) 0 := by
  have h1 : (0:ℝ) ∈ (fun k => if k = 1 then Icc (a 0) (2 * a 0) else sideD a k) 0 := by
    simp [sideD]
  refine le_of_le_of_eq ?_ (stay_succ (n := 0) h1).symm
  have e : (fun z : ℝ => stay 0 (fun k => a (k+1))
      (fun k => (fun k => if k = 1 then Icc (a 0) (2 * a 0) else sideD a k) (k+1)) (0 + a 0 * z)) =
      (Icc 1 2).indicator 1 := by
    funext z
    have : 0 + a 0 * z ∈ Icc (a 0) (2 * a 0) ↔ z ∈ Icc (1:ℝ) 2 := by
      simp only [mem_Icc, zero_add]
      constructor
      · rintro ⟨h2, h3⟩; constructor <;> nlinarith
      · rintro ⟨h2, h3⟩; constructor <;> nlinarith
    simp only [stay, zero_add, ite_true, indicator] at this ⊢
    simp only [this, Pi.one_apply]
  simp only [zero_add] at e ⊢
  rw [e, integral_indicator_one measurableSet_Icc]
  exact le_rfl

/-- In `stay_mono` the first point is known. -/
theorem stay_mono' {n : ℕ} {a : ℕ → ℝ} {D D' : ℕ → Set ℝ} {x : ℝ} (hD : ∀ k, MeasurableSet (D k))
    (hD' : ∀ k, MeasurableSet (D' k)) (h0 : x ∈ D' 0) (h : ∀ k ≤ n, k ≠ 0 → D k ⊆ D' k) :
    stay n a D x ≤ stay n a D' x := by
  cases n with
  | zero =>
    simp only [stay, indicator_of_mem h0]
    exact (ind_bounds _ _).2
  | succ n =>
    by_cases hx : x ∈ D 0
    · rw [stay_succ hx, stay_succ h0]
      exact integral_mono (stay_int _ _ (fun k => hD (k+1)) _ _)
        (stay_int _ _ (fun k => hD' (k+1)) _ _)
        fun z => stay_mono (fun k => hD (k+1)) (fun k => hD' (k+1))
          (fun k hk => h _ (by omega) (by omega)) _
    · rw [stay_mem hx]; exact stay_nonneg _ _ _ _

/-- More conditions, less probability. -/
theorem stay_anti (m n : ℕ) (a : ℕ → ℝ) {D : ℕ → Set ℝ} (hD : ∀ k, MeasurableSet (D k)) (x : ℝ) :
    stay (m+n) a D x ≤ stay m a D x := by
  induction m generalizing a D x with
  | zero =>
    by_cases hx : x ∈ D 0
    · simp only [stay, indicator_of_mem hx]; exact stay_le_one _ _ hD _
    · rw [stay_mem hx]; exact stay_nonneg _ _ _ _
  | succ m ih =>
    rw [show m+1+n = m+n+1 by ring]
    by_cases hx : x ∈ D 0
    · rw [stay_succ hx, stay_succ hx]
      exact integral_mono (stay_int _ _ (fun k => hD (k+1)) _ _)
        (stay_int _ _ (fun k => hD (k+1)) _ _) fun z => ih _ (fun k => hD (k+1)) _
    · rw [stay_mem hx]; exact stay_nonneg _ _ _ _

/-- Heights after stage 2, at time s. -/
def endTwo (r0 s : ℝ) : Set ℝ := Icc (r0/2 + 40*s + 1/1000) 1

theorem endTwo_meas (r0 s : ℝ) : MeasurableSet (endTwo r0 s) := measurableSet_Icc

/-- Heights after stage 3. -/
def endThree : Set ℝ := {y | |y + 1/5| ≤ 1/10^6}

theorem endThree_meas : MeasurableSet endThree := measurableSet_le (by fun_prop) measurable_const

theorem stage_two {a : ℕ → ℝ} {q : ℕ} (h0 : 0 < a 0) (h1 : a 0 ≤ 1/10^5)
    (h2 : a 0 ^ 2 + 1/10^6 ≤ clock a (1+q)) (h3 : clock a (1+q) ≤ a 0 ^ 2 + 2/10^6) {y : ℝ}
    (hy : y ∈ Icc (a 0) (2 * a 0)) :
    Real.exp (-1) * lineC * a 0 ≤ stay q (fun k => a (1+k))
      (fun k => if 1+k = 1+q then endTwo (a 0) (clock a (1+q)) else sideD a (1+k)) y := by
  have c1 : clock a 1 = a 0 ^ 2 := by simp [clock]
  have hs (k : ℕ) : clock (fun l => a (1+l)) k = clock a (1+k) - a 0 ^ 2 := by
    rw [clock_shift, c1]
  set τ := clock (fun l => a (1+l)) q with hτ
  have hτ' := hs q
  rw [← hτ] at hτ'
  have t1 : 1/10^6 ≤ τ := by linarith
  have t2 : τ ≤ 2/10^6 := by linarith
  have t0 : 0 < τ := by linarith
  have q1 : 1/1000 ≤ √τ := Real.le_sqrt_of_sq_le (by linarith)
  have q2 : √τ ≤ 2/1000 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hsq : a 0 ^ 2 ≤ 1/10^5 * a 0 := by nlinarith
  have hroot : √(a 0 ^ 2) = a 0 := Real.sqrt_sq h0.le
  obtain ⟨y1, y2⟩ := hy
  set c := a 0/2 + 40 * a 0 ^ 2 with hc
  have hx1 : a 0/4 ≤ y - c := by linarith
  have line := stay_line (n := q) (a := fun l => a (1+l)) (b := 40) (x := y - c) (by norm_num)
    hτ.symm t0 (by linarith) (by linarith [sq_nonneg (a 0)])
  have m0 (k : ℕ) : MeasurableSet (if 1+k = 1+q then endTwo (a 0) (clock a (1+q)) else
      sideD a (1+k)) := by
    split_ifs; exacts [measurableSet_Icc, sideD_meas _ _]
  have q0 : q ≠ 0 := by
    rintro rfl
    rw [add_zero, c1] at h2; linarith
  rw [show y = (y - c) + c by ring, stay_shift]
  refine le_trans (le_trans ?_ line) (stay_mono' (fun k => ?_) (fun k => ?_) ?_
    fun k hk hk0 z hz => ?_)
  · rw [mul_assoc]
    refine mul_le_mul (Real.exp_le_exp.2 (by linarith)) ?_ (by have := lineC_pos; positivity)
      (Real.exp_pos _).le
    refine mul_le_mul_of_nonneg_left ?_ lineC_pos.le
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  · split_ifs
    · exact (measurable_id.sub_const _) measurableSet_Icc
    · exact measurableSet_lt measurable_const measurable_id
  · exact (measurable_id.add_const c) (m0 k)
  · have : ¬ 1 + 0 = 1 + q := by omega
    simp only [this, ite_false, mem_ofPred_eq, sideD, sub_add_cancel, add_zero]
    refine ⟨fun _ => by rw [hroot]; exact y2, fun _ => ⟨fun _ => ?_, fun h => ?_, fun h => ?_,
      fun h => ?_⟩⟩ <;> rw [c1] at *
    · rw [hroot]; linarith
    all_goals linarith
  · simp only [mem_ofPred_eq]
    by_cases hkq : k = q
    · subst hkq
      simp only [ite_true, mem_ofPred_eq, endTwo, mem_Icc] at hz ⊢
      constructor <;> linarith [hz.1, hz.2]
    · have : ¬ 1 + k = 1 + q := by omega
      simp only [hkq, this, ite_false, mem_ofPred_eq, hs k] at hz ⊢
      have h4 : clock a (1+k) ≤ clock a (1+q) := clock_mono a (by omega)
      refine ⟨fun h => absurd h (by omega), fun _ => ⟨fun _ => ?_, fun h => ?_, fun h => ?_,
        fun h => ?_⟩⟩
      · rw [hroot]; linarith
      all_goals linarith

theorem stage_three : ∃ μ > 0, ∃ c > 0, ∀ {a : ℕ → ℝ} {n q : ℕ}, 0 < a 0 → a 0 ≤ 1/10^5 →
    1 < n → (∀ k < n+q, a k ^ 2 ≤ μ) → clock a n ≤ 1/2000 → 21 ≤ clock a (n+q) →
    clock a (n+q) ≤ 22 → ∀ y ∈ endTwo (a 0) (clock a n), c ≤ stay q (fun k => a (n+k))
      (fun k => if n+k = n+q then endThree else sideD a (n+k)) y := by
  obtain ⟨μ, hμ, c, hc, H⟩ := stay_tube (ρ := 1/10^6) (Λ := 16000) (T := 22) (by norm_num)
    (by norm_num)
  refine ⟨μ, hμ, c, hc, fun {a n q} h0 h1 hn ha h2 h3 h4 y hy => ?_⟩
  have hs0 := clock_nonneg a n
  have hroot : √(a 0 ^ 2) = a 0 := Real.sqrt_sq h0.le
  have h5 := H (n := q) (a := fun k => a (n+k)) (f := fun k => curve y (clock a n) (clock a (n+k)))
    (x := y) (fun k hk => ha _ (by omega)) (by rw [clock_shift]; linarith)
    (fun i j hij _ => ?_) ?_
  · refine h5.trans (stay_mono (fun k => ?_) (fun k => ?_) (fun k hk z hz => ?_) y)
    · exact measurableSet_le (by fun_prop) measurable_const
    · split_ifs; exacts [endThree_meas, sideD_meas _ _]
    · have hz' : |z - curve y (clock a n) (clock a (n+k))| ≤ 1/10^6 := hz
      by_cases hk : n + k = n + q
      · simp only [hk, ite_true]
        rw [hk, curve_late (by linarith), sub_neg_eq_add] at hz'
        exact hz'
      · simp only [hk, ite_false]
        refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
        refine curve_shape (h := y) (s := clock a n) (by rw [hroot]; exact h1) ?_ h2
          (clock_mono a (by omega)) hz'
        rw [hroot]; linarith [hy.1]
  · rw [clock_shift, clock_shift, sub_sub_sub_cancel_right]
    refine (curve_lip _ _ _ _).trans_eq ?_
    rw [abs_of_nonneg (sub_nonneg.2 (clock_mono a (by omega)))]
  · simp only [add_zero]
    rw [curve_start (by linarith [hy.1]) (by linarith [hy.2]) (by linarith)]
    norm_num

theorem stage_four {a : ℕ → ℝ} {n : ℕ} (hn : 1 < n) (h : 21 ≤ clock a n) (q : ℕ) :
    ∀ y ∈ endThree, 1/4 ≤ stay q (fun k => a (n+k)) (fun k => sideD a (n+k)) y := by
  intro y hy
  refine (stay_cone q (fun k => a (n+k)) y).trans (stay_mono (fun k => ?_)
    (fun k => sideD_meas _ _) (fun k _ z hz => ?_) y)
  · exact measurableSet_le (by fun_prop) measurable_const
  · have hz' : |z - y| ≤ 1 + clock (fun k => a (n+k)) k := hz
    have h1 : clock a n ≤ clock a (n+k) := clock_mono a (by omega)
    have hy' : |y + 1/5| ≤ 1/10^6 := hy
    rw [clock_shift] at hz'
    refine ⟨fun h => absurd h (by omega), fun _ => ⟨fun _ => ?_, fun _ _ => ?_, fun _ _ => ?_,
      fun _ => ?_⟩⟩
    · linarith
    · linarith
    · linarith
    · have h2 : clock a (n+k) - 20 ≤ max (clock a (n+k) - 20) 0 := le_max_left _ _
      rw [abs_le] at *
      constructor <;> linarith [hz'.1, hz'.2, hy'.1, hy'.2]

/-- The first time after z. -/
theorem first_time {a : ℕ → ℝ} {n : ℕ} {μ z : ℝ} (ha : ∀ k < n, a k ^ 2 ≤ μ) (hz : 0 < z)
    (h : z ≤ clock a n) : ∃ m ≤ n, z ≤ clock a m ∧ clock a m ≤ z + μ := by
  induction n with
  | zero => rw [clock_zero] at h; linarith
  | succ n ih =>
    by_cases h1 : z ≤ clock a n
    · obtain ⟨m, h2, h3⟩ := ih (fun k hk => ha k (by omega)) h1
      exact ⟨m, by omega, h3⟩
    · refine ⟨n+1, le_rfl, h, ?_⟩
      rw [clock_succ]; linarith [ha n (by omega), not_le.1 h1]

/-- One side of the peak, for a long walk. -/
theorem side_long : ∃ μ > 0, μ ≤ 1/10^10 ∧ ∃ c > 0, ∀ {a : ℕ → ℝ} {n : ℕ}, 0 < a 0 →
    (∀ k < n, a k ^ 2 ≤ μ) → 21 ≤ clock a n → c * a 0 ≤ stay n a (sideD a) 0 := by
  obtain ⟨μ', hμ', c, hc, H⟩ := stage_three
  refine ⟨min μ' (1/10^10), lt_min hμ' (by norm_num), min_le_right _ _,
    1/4 * (c * (Real.exp (-1) * lineC * stepC)),
    by have := lineC_pos; have := stepC_pos; positivity, fun {a n} h0 ha hn => ?_⟩
  have hn0 : 0 < n := by
    by_contra h
    rw [show n = 0 by omega, clock_zero] at hn; linarith
  have ha' (k : ℕ) (hk : k < n) : a k ^ 2 ≤ 1/10^10 := (ha k hk).trans (min_le_right _ _)
  have h1 : a 0 ≤ 1/10^5 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    refine (ha' 0 hn0).trans (by norm_num)
  have h2 := ha' 0 hn0
  have h3 : 0 < a 0 ^ 2 := by positivity
  have c1 : clock a 1 = a 0 ^ 2 := by simp [clock]
  obtain ⟨n1, hn1, k1, k2⟩ := first_time (z := a 0 ^ 2 + 1/10^6) ha' (by linarith) (by linarith)
  obtain ⟨n2, hn2, k3, k4⟩ := first_time (z := 21) ha' (by norm_num) hn
  have l1 : 1 < n1 := (clock_mono a).reflect_lt
    (by rw [c1]; linarith)
  have l2 : n1 < n2 := (clock_mono a).reflect_lt
    (by linarith)
  obtain ⟨q1, rfl⟩ := Nat.exists_eq_add_of_le l1.le
  obtain ⟨q2, rfl⟩ := Nat.exists_eq_add_of_le l2.le
  obtain ⟨q3, rfl⟩ := Nat.exists_eq_add_of_le hn2
  have m1 (m : ℕ) (E : Set ℝ) (hE : MeasurableSet E) (k : ℕ) :
      MeasurableSet (if k = m then E else sideD a k) := by
    split_ifs; exacts [hE, sideD_meas _ _]
  have s4 := stay_append (n := q3) (m := 1+q1+q2) (a := a) (sideD_meas a) endThree_meas
    (stage_four (l1.trans l2) k3 q3) 0
  have s3 := stay_append (n := q2) (m := 1+q1) (a := a) (m1 (1+q1+q2) _ endThree_meas)
    (E := endTwo (a 0) (clock a (1+q1))) (endTwo_meas _ _)
    (H h0 h1 l1 (fun k hk => (ha k (by omega)).trans (min_le_left _ _)) (by linarith) k3
      (by linarith)) 0
  have s2 := stay_append (n := q1) (m := 1) (a := a)
    (m1 (1+q1) _ (endTwo_meas (a 0) (clock a (1+q1))))
    (E := Icc (a 0) (2 * a 0)) measurableSet_Icc
    (fun y hy => stage_two h0 h1 k1 (by linarith) hy) 0
  have s1 := stage_one (a := a) h0
  have e2 : stay 1 a (fun k => if k = 1 then Icc (a 0) (2 * a 0) else sideD a k) 0 =
      stay 1 a (fun k => if k = 1 then Icc (a 0) (2 * a 0) else
        if k = 1+q1 then endTwo (a 0) (clock a (1+q1)) else sideD a k) 0 := by
    refine stay_congr (fun _ _ => rfl) (fun k hk => ?_) _
    by_cases h : k = 1
    · simp only [h, ite_true]
    · simp only [h, ite_false, show ¬ k = 1+q1 by omega]
  have e3 : stay (1+q1) a (fun k => if k = 1+q1 then endTwo (a 0) (clock a (1+q1)) else
        sideD a k) 0 =
      stay (1+q1) a (fun k => if k = 1+q1 then endTwo (a 0) (clock a (1+q1)) else
        if k = 1+q1+q2 then endThree else sideD a k) 0 := by
    refine stay_congr (fun _ _ => rfl) (fun k hk => ?_) _
    by_cases h : k = 1+q1
    · simp only [h, ite_true]
    · simp only [h, ite_false, show ¬ k = 1+q1+q2 by omega]
  rw [← e2] at s2
  rw [← e3] at s3
  have hL := lineC_pos
  calc _ = 1/4 * (c * (Real.exp (-1) * lineC * a 0 * stepC)) := by ring
    _ ≤ 1/4 * (c * _) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc.le) (by norm_num)
      exact (mul_le_mul_of_nonneg_left s1 (by positivity)).trans s2
    _ ≤ _ := (mul_le_mul_of_nonneg_left s3 (by norm_num)).trans s4

/-- **One side of the peak.** The walk may be stopped at any time. -/
theorem side_prob : ∃ μ > 0, μ ≤ 1/10^10 ∧ ∃ c > 0, ∀ {a : ℕ → ℝ} {n : ℕ}, 0 < n → 0 < a 0 →
    (∀ k < n, a k ^ 2 ≤ μ) → c * a 0 ≤ stay n a (sideD a) 0 := by
  obtain ⟨μ, hμ, hμ', c, hc, H⟩ := side_long
  refine ⟨μ, hμ, hμ', c, hc, fun {a n} hn h0 ha => ?_⟩
  let a' (k : ℕ) : ℝ := if k < n then a k else √μ
  have h1 : a' 0 = a 0 := ite_eq_left hn
  have h2 (k : ℕ) : a' k ^ 2 ≤ μ := by
    simp only [a']; split_ifs with h
    · exact ha k h
    · exact (Real.sq_sqrt hμ.le).le
  have h3 (k : ℕ) (hk : k ≤ n) : clock a' k = clock a k := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    simp only [a', hl.trans_le hk, ite_true]
  have h4 (m : ℕ) : m * μ ≤ clock a' (n+m) := by
    induction m with
    | zero => simpa using clock_nonneg a' n
    | succ m ih =>
      have h5 : a' (n+m) ^ 2 = μ := by
        simp only [a', show ¬ n+m < n by omega, ite_false]; exact Real.sq_sqrt hμ.le
      rw [← add_assoc, clock_succ, h5]; push_cast; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (21/μ)
  rw [div_lt_iff₀ hμ] at hm
  have h6 := H (a := a') (n := n+m) (by rwa [h1]) (fun k _ => h2 k) (hm.le.trans (h4 m))
  rw [h1] at h6
  refine (h6.trans (stay_anti n m a' (sideD_meas a') 0)).trans_eq (stay_congr (fun k hk => ?_)
    (fun k hk => ?_) 0)
  · simp only [a', hk, ite_true]
  · simp only [sideD, h1, h3 k hk]

end OracleCount.MeshExcess
