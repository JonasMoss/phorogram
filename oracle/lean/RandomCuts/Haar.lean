import RandomCuts.Bump
import BrownianRange.Resid

/-! # The noise at the cuts of a tree is independent

Cut an interval at one point, cut the two pieces at one point each, and so on. Every cut has a noise
variable `zed`, whose square is the rise of the noise term. For fixed cuts and a Brownian path, the
variables of all nodes are independent and standard normal. -/

open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener wiener_brownian)
open BrownianRange (Lin eval_L2 eval_cov gam family_law)
variable {w : ℝ → ℝ} {a c u s : ℝ}

/-- The normalized noise of a cut of (a,c) at u. -/
def zed (w : ℝ → ℝ) (a c u : ℝ) : ℝ :=
  ((w u - w a)*(c-u) - (w c - w u)*(u-a))/√((u-a)*(c-u)*(c-a))

theorem zed_sq (h1 : a < u) (h2 : u < c) : zed w a c u ^ 2 = bump w a c u := by
  have p1 := sub_pos.mpr h1
  have p2 := sub_pos.mpr h2
  have p3 : 0 < c-a := by linarith
  rw [zed, div_pow, Real.sq_sqrt (by positivity)]
  unfold bump
  field_simp
  ring

/-- One cut fraction at every node, all inside. -/
def In (V : Tree ℝ) : Prop := ∀ v, V v ∈ Ioo (0:ℝ) 1

theorem In.below {V : Tree ℝ} (h : In V) (b : Bool) : In (below b V) := fun v => h (b :: v)

/-- The noise at the node v when (a,c) is cut again and again at the fractions in V. -/
def noiseAt (w : ℝ → ℝ) : List Bool → Tree ℝ → ℝ → ℝ → ℝ
  | [], V, a, c => zed w a c (place a c (V []))
  | false :: v, V, a, c => noiseAt w v (below false V) a (place a c (V []))
  | true :: v, V, a, c => noiseAt w v (below true V) (place a c (V [])) c

theorem zed_lin (ha : 0 ≤ a) (h1 : a < u) (h2 : u < c) : Lin fun W => zed W a c u := by
  have e : (fun W : Path => zed W a c u) = fun W : Path =>
      ((c-a)/√((u-a)*(c-u)*(c-a))) * W u + ((-(c-u)/√((u-a)*(c-u)*(c-a))) * W a +
        (-(u-a)/√((u-a)*(c-u)*(c-a))) * W c) := by
    ext W; unfold zed; ring
  rw [e]
  have hu := ha.trans h1.le
  exact ((Lin.eval hu).mul _).add (((Lin.eval ha).mul _).add ((Lin.eval (hu.trans h2.le)).mul _))

theorem noise_lin : ∀ (v : List Bool) {V : Tree ℝ} {a c : ℝ}, In V → 0 ≤ a → a < c →
    Lin fun W => noiseAt W v V a c
  | [], V, a, c, hV, ha, h => by
    have hp := place_mem h (hV [])
    exact zed_lin ha hp.1 hp.2
  | false :: v, V, a, c, hV, ha, h => noise_lin v (hV.below false) ha (place_mem h (hV [])).1
  | true :: v, V, a, c, hV, ha, h => by
    have hp := place_mem h (hV [])
    exact noise_lin v (hV.below true) (ha.trans hp.1.le) hp.2

/-- A mean of a product with a cut variable. -/
theorem zed_mul {X : Path → ℝ} (hX : MemLp X 2 wiener) (ha : 0 ≤ a) (h1 : a < u) (h2 : u < c) :
    ∫ W : Path, X W * zed W a c u ∂wiener = ((∫ W : Path, X W * W u ∂wiener)*(c-a) -
      (∫ W : Path, X W * W a ∂wiener)*(c-u) - (∫ W : Path, X W * W c ∂wiener)*(u-a))/
        √((u-a)*(c-u)*(c-a)) := by
  have hu := ha.trans h1.le
  have i1 : Integrable (fun W : Path => X W * W u) wiener := hX.integrable_mul (eval_L2 hu)
  have i2 : Integrable (fun W : Path => X W * W a) wiener := hX.integrable_mul (eval_L2 ha)
  have i3 : Integrable (fun W : Path => X W * W c) wiener := hX.integrable_mul (eval_L2 (hu.trans h2.le))
  have e : (fun W : Path => X W * zed W a c u) = fun W : Path =>
      (X W * W u * (c-a) - X W * W a * (c-u) - X W * W c * (u-a))/√((u-a)*(c-u)*(c-a)) := by
    ext W; unfold zed; ring
  have j1 := integral_sub (i1.mul_const (c-a)) (i2.mul_const (c-u))
  have j2 := integral_sub ((i1.mul_const (c-a)).sub (i2.mul_const (c-u))) (i3.mul_const (u-a))
  simp only [Pi.sub_apply] at j2
  rw [e, integral_div, j2, j1, integral_mul_const, integral_mul_const, integral_mul_const]

/-- The noise below a bin is orthogonal to the path outside the bin. -/
theorem noise_out : ∀ (v : List Bool) {V : Tree ℝ} {a c s : ℝ}, In V → 0 ≤ a → a < c → 0 ≤ s →
    (s ≤ a ∨ c ≤ s) → ∫ W : Path, W s * noiseAt W v V a c ∂wiener = 0
  | [], V, a, c, s, hV, ha, h, hs, hsc => by
    have hp := place_mem h (hV [])
    have hu := ha.trans hp.1.le
    have hc := hu.trans hp.2.le
    change ∫ W : Path, W s * zed W a c (place a c (V [])) ∂wiener = 0
    rw [zed_mul (eval_L2 hs) ha hp.1 hp.2, eval_cov hs ha, eval_cov hs hu, eval_cov hs hc]
    rcases hsc with h' | h'
    · rw [min_eq_left h', min_eq_left (h'.trans hp.1.le), min_eq_left (h'.trans h.le)]; ring
    · rw [min_eq_right h', min_eq_right (hp.2.le.trans h'), min_eq_right (h.le.trans h')]; ring
  | false :: v, V, a, c, s, hV, ha, h, hs, hsc => by
    have hp := place_mem h (hV [])
    exact noise_out v (hV.below false) ha hp.1 hs (hsc.imp id hp.2.le.trans)
  | true :: v, V, a, c, s, hV, ha, h, hs, hsc => by
    have hp := place_mem h (hV [])
    exact noise_out v (hV.below true) (ha.trans hp.1.le) hp.2 hs (hsc.imp (fun h => h.trans hp.1.le) id)

/-- What is orthogonal to the path inside a bin is orthogonal to the noise below it. -/
theorem noise_in {X : Path → ℝ} (hX : MemLp X 2 wiener) : ∀ (v : List Bool) {V : Tree ℝ} {a c : ℝ}, In V →
    0 ≤ a → a < c → (∀ s ∈ Icc a c, ∫ W : Path, X W * W s ∂wiener = 0) →
    ∫ W : Path, X W * noiseAt W v V a c ∂wiener = 0
  | [], V, a, c, hV, ha, h, H => by
    have hp := place_mem h (hV [])
    change ∫ W : Path, X W * zed W a c (place a c (V [])) ∂wiener = 0
    rw [zed_mul hX ha hp.1 hp.2, H _ (left_mem_Icc.mpr h.le), H _ (right_mem_Icc.mpr h.le), H _ ⟨hp.1.le, hp.2.le⟩]
    simp
  | false :: v, V, a, c, hV, ha, h, H => by
    have hp := place_mem h (hV [])
    exact noise_in hX v (hV.below false) ha hp.1 fun s hs => H s ⟨hs.1, hs.2.trans hp.2.le⟩
  | true :: v, V, a, c, hV, ha, h, H => by
    have hp := place_mem h (hV [])
    exact noise_in hX v (hV.below true) (ha.trans hp.1.le) hp.2 fun s hs => H s ⟨hp.1.le.trans hs.1, hs.2⟩

theorem swap (X Y : Path → ℝ) : ∫ W, X W * Y W ∂wiener = ∫ W, Y W * X W ∂wiener := by simp only [mul_comm]

/-- The noise at the root is orthogonal to the noise below. -/
theorem noise_root {v : List Bool} {b : Bool} {V : Tree ℝ} (hV : In V) (ha : 0 ≤ a) (h : a < c) :
    ∫ W : Path, noiseAt W (b :: v) V a c * noiseAt W [] V a c ∂wiener = 0 := by
  have hp := place_mem h (hV [])
  have hu := ha.trans hp.1.le
  have hc := hu.trans hp.2.le
  have hX := (noise_lin (b :: v) hV ha h).L2
  change ∫ W : Path, noiseAt W (b :: v) V a c * zed W a c (place a c (V [])) ∂wiener = 0
  have H (s : ℝ) (hs : s = a ∨ s = place a c (V []) ∨ s = c) :
      ∫ W : Path, noiseAt W (b :: v) V a c * W s ∂wiener = 0 := by
    have hs0 : 0 ≤ s := by rcases hs with rfl | rfl | rfl <;> assumption
    rw [swap]
    cases b
    · refine noise_out v (hV.below false) ha hp.1 hs0 ?_
      rcases hs with rfl | rfl | rfl
      exacts [Or.inl le_rfl, Or.inr le_rfl, Or.inr hp.2.le]
    · refine noise_out v (hV.below true) hu hp.2 hs0 ?_
      rcases hs with rfl | rfl | rfl
      exacts [Or.inl hp.1.le, Or.inl le_rfl, Or.inr le_rfl]
  rw [zed_mul hX ha hp.1 hp.2, H _ (Or.inl rfl), H _ (Or.inr (Or.inl rfl)), H _ (Or.inr (Or.inr rfl))]
  simp

/-- The noise variables of different nodes are orthogonal. -/
theorem noise_orth : ∀ (v v' : List Bool) {V : Tree ℝ} {a c : ℝ}, In V → 0 ≤ a → a < c → v ≠ v' →
    ∫ W : Path, noiseAt W v V a c * noiseAt W v' V a c ∂wiener = 0
  | [], [], _, _, _, _, _, _, hn => absurd rfl hn
  | [], b :: v', V, a, c, hV, ha, h, _ => by rw [swap]; exact noise_root hV ha h
  | b :: v, [], V, a, c, hV, ha, h, _ => noise_root hV ha h
  | false :: v, false :: v', V, a, c, hV, ha, h, hn =>
    noise_orth v v' (hV.below false) ha (place_mem h (hV [])).1 fun e => hn (by rw [e])
  | true :: v, true :: v', V, a, c, hV, ha, h, hn => by
    have hp := place_mem h (hV [])
    exact noise_orth v v' (hV.below true) (ha.trans hp.1.le) hp.2 fun e => hn (by rw [e])
  | false :: v, true :: v', V, a, c, hV, ha, h, _ => by
    have hp := place_mem h (hV [])
    refine noise_in (noise_lin v (hV.below false) ha hp.1).L2 v' (hV.below true) (ha.trans hp.1.le) hp.2
      fun s hs => ?_
    rw [swap]
    exact noise_out v (hV.below false) ha hp.1 ((ha.trans hp.1.le).trans hs.1) (Or.inr hs.1)
  | true :: v, false :: v', V, a, c, hV, ha, h, _ => by
    have hp := place_mem h (hV [])
    refine noise_in (noise_lin v (hV.below true) (ha.trans hp.1.le) hp.2).L2 v' (hV.below false) ha hp.1
      fun s hs => ?_
    rw [swap]
    exact noise_out v (hV.below true) (ha.trans hp.1.le) hp.2 (ha.trans hs.1) (Or.inl hs.2)

theorem noise_one : ∀ (v : List Bool) {V : Tree ℝ} {a c : ℝ}, In V → 0 ≤ a → a < c →
    ∫ W : Path, noiseAt W v V a c * noiseAt W v V a c ∂wiener = 1
  | [], V, a, c, hV, ha, h => by
    have hp := place_mem h (hV [])
    rw [← (bump_mean ha hp.1 hp.2).2]
    refine integral_congr_ae (ae_of_all _ fun W => ?_)
    change zed W a c _ * zed W a c _ = _
    rw [← pow_two, zed_sq hp.1 hp.2]
  | false :: v, V, a, c, hV, ha, h => noise_one v (hV.below false) ha (place_mem h (hV [])).1
  | true :: v, V, a, c, hV, ha, h => by
    have hp := place_mem h (hV [])
    exact noise_one v (hV.below true) (ha.trans hp.1.le) hp.2

/-- **For fixed cuts the noise variables of all nodes are independent and standard normal.** -/
theorem noise_law {V : Tree ℝ} (hV : In V) (ha : 0 ≤ a) (h : a < c) :
    MeasurePreserving (fun (W : Path) v => noiseAt W v V a c) wiener PricedTree.noise := by
  classical
  have hm : Measurable fun (W : Path) v => noiseAt W v V a c :=
    Measurable.of_eval fun v => (noise_lin v hV ha h).meas
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have law := family_law (Y := fun (v : s) W => noiseAt W v V a c) (S := 1) (fun v => noise_lin v hV ha h)
    fun v v' => by
      by_cases e : v = v'
      · rw [e, Matrix.one_apply_eq]; exact noise_one _ hV ha h
      · rw [Matrix.one_apply_ne e]; exact noise_orth _ _ hV ha h fun e' => e (Subtype.ext e')
  have hm' : Measurable fun W : Path => (toLp 2 fun v : s => noiseAt W v V a c : EuclideanSpace ℝ s) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun v => (noise_lin v hV ha h).meas)
  have e1 : wiener.map (fun (W : Path) (v : s) => noiseAt W v V a c) = Measure.pi fun _ => gaussianReal 0 1 := by
    have g : gam (1 : Matrix s s ℝ) = stdGaussian (EuclideanSpace ℝ s) := by
      convert multivariateGaussian_zero_one
    have h1 := congrArg (Measure.map (ofLp : EuclideanSpace ℝ s → s → ℝ)) law
    rw [Measure.map_map (by fun_prop) hm', g, ← map_pi_eq_stdGaussian,
      Measure.map_map (by fun_prop) (by fun_prop)] at h1
    simpa [Function.comp_def] using h1
  have hs : MeasurableSet (Set.pi univ fun v : s => t v) := MeasurableSet.univ_pi fun v => ht v v.2
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet ht)]
  have e2 : (fun (W : Path) v => noiseAt W v V a c) ⁻¹' Set.pi s t =
      (fun (W : Path) (v : s) => noiseAt W v V a c) ⁻¹' Set.pi univ fun v : s => t v := by
    ext W; simp [Set.mem_pi]
  rw [e2, ← Measure.map_apply (Measurable.of_eval fun v => (noise_lin _ hV ha h).meas) hs, e1, Measure.pi_pi]
  exact Finset.prod_coe_sort s fun v => gaussianReal 0 1 (t v)

end OracleCount.RandomCuts
