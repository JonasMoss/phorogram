import Survey.Oracle
import TautString
import TautString.Shortest
import TautRange.Digits
import StringEnds.Examples
import LocalMinimax.Theorem

/-! # The taut string

The main statements of oracle/entries/taut-string.md. The string is a path in the tube of radius ε
around the empirical distribution function that turns only at the walls. It is the shortest path in the tube, which is
the usual definition. The bins of the string and the usual heights are a
histogram.

* `string_exists`, `string_minimizes`: there is one string, and it is a penalized least squares fit.
* `string_shortest`, `shortest_iff`, `string_convex`: it is the shortest path in the tube, and no other path is.
* `string_risk`: its risk is G J(f) n^(-2/3), also if the radius depends on the sample.
* `string_constant`: what G is, and 0.6635 < G < 0.6645.
* `string_rule`: one rule for all densities, compared with the two oracles.
* `string_fails`: what goes wrong outside the conditions.
* `local_bound`: no estimator has the constant C uniformly near a density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace Survey
open OracleCount OracleCount.GeneralPilot
variable {n : ℕ} {f : ℝ → ℝ} {X : Sample n} {B : Bins} {v : ℝ × ℝ → ℝ} {ε : ℝ}

/-! ## The string -/

/-- The share of observations that are at most `x`. -/
def upTo (X : Sample n) (x : ℝ) : ℝ := (∑ i, if X i ≤ x then (1:ℝ) else 0) / n

/-- The share of observations below `x`. -/
def below (X : Sample n) (x : ℝ) : ℝ := (∑ i, if X i < x then (1:ℝ) else 0) / n

/-- The function with the value `v e` on each bin `e`. -/
def steps (B : Bins) (v : ℝ × ℝ → ℝ) (x : ℝ) : ℝ := ∑ e ∈ B, (Ico e.1 e.2).indicator (fun _ => v e) x

/-- The path that starts at 0 and has the slope `v e` on each bin `e`. -/
def path (B : Bins) (v : ℝ × ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, steps B v t

/-- The path with bins `B` and slopes `v` is the string of radius ε. It runs from 0 to 1 inside the tube
around the empirical distribution function. It turns up only where it touches the upper wall, and it turns
down only where it touches the lower wall. -/
structure IsString (X : Sample n) (ε : ℝ) (B : Bins) (v : ℝ × ℝ → ℝ) : Prop where
  partition : IsPartition B
  last : path B v 1 = 1
  low : ∀ x ∈ Ioo (0:ℝ) 1, upTo X x - ε ≤ path B v x
  high : ∀ x ∈ Ioo (0:ℝ) 1, path B v x ≤ below X x + ε
  turn : ∀ e ∈ B, ∀ e' ∈ B, e.2 = e'.1 →
    (v e < v e' ∧ path B v e.2 = below X e.2 + ε) ∨ (v e' < v e ∧ path B v e.2 = upTo X e.2 - ε)

/-- The number of observations in the bin `e`. An observation at an edge belongs to the bin where the
string is steeper. -/
def tallCount (X : Sample n) (B : Bins) (v : ℝ × ℝ → ℝ) (e : ℝ × ℝ) : ℝ := by
  classical exact ∑ i, if X i ∈ Icc e.1 e.2 ∧ ∀ e' ∈ B, X i ∈ Icc e'.1 e'.2 → v e' ≤ v e then (1:ℝ) else 0

/-- The histogram of the string: its bins, with the usual heights. -/
def stringHist (X : Sample n) (B : Bins) (v : ℝ × ℝ → ℝ) : ℝ → ℝ :=
  steps B fun e => tallCount X B v e / n / (e.2 - e.1)

/-- The observations are distinct and inside (0,1). Almost every sample from a density is like this. -/
def Distinct (X : Sample n) : Prop := Function.Injective X ∧ ∀ i, X i ∈ Ioo (0:ℝ) 1

/-- [0,1] is a finite union of intervals on which f is monotone. -/
def PiecewiseMonotone (f : ℝ → ℝ) : Prop :=
  ∃ (k : ℕ) (t : ℕ → ℝ), Monotone t ∧ t 0 = 0 ∧ t k = 1 ∧
    ∀ i < k, MonotoneOn f (Icc (t i) (t (i+1))) ∨ AntitoneOn f (Icc (t i) (t (i+1)))

/-- The condition on the radius: n^(2/3) ε(n) → ∞ and ε(n) = O(n^(-1/2)). -/
structure Radius (ε : ℕ → ℝ) : Prop where
  large : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ε n) atTop atTop
  small : ∃ c : ℝ, ∀ᶠ n : ℕ in atTop, ε n ≤ c * (n:ℝ)^(-(1/2):ℝ)

/-- The constant of the string. `string_constant` says what it is. -/
def G : ℝ := TautString.tautG

theorem isString_iff : IsString X ε B v ↔ TautString.IsString X ε B v :=
  ⟨fun h => ⟨isPartition_iff.mp h.partition, h.last, h.low, h.high, h.turn⟩,
    fun h => ⟨isPartition_iff.mpr h.part, h.last, h.low, h.high, h.turn⟩⟩

theorem radius_iff {ε : ℕ → ℝ} : Radius ε ↔ TautString.Radius ε :=
  ⟨fun h => ⟨h.large, h.small⟩, fun h => ⟨h.large, h.small⟩⟩

theorem samples_distinct (hf : Density f) (n : ℕ) : ∀ᵐ X ∂samples f n, Distinct X := by
  rw [samples_eq]; exact TautString.good_ae hf.h1 n

/-- **There is exactly one string**, for distinct observations in (0,1) and ε ≥ 1/(2n). -/
theorem string_exists (hn : 0 < n) (hX : Distinct X) (hε : 1/n ≤ 2*ε) :
    ∃ B v, IsString X ε B v ∧
      ∀ D u, IsString X ε D u → path D u = path B v ∧ D = B ∧ ∀ e ∈ B, u e = v e := by
  obtain ⟨B, v, h⟩ := TautString.string_exists' hn hX.1 hX.2 hε
  have h0 : 0 ≤ ε := by linarith [show (0:ℝ) ≤ 1/n by positivity]
  refine ⟨B, v, isString_iff.mpr h, fun D u h1 => ?_⟩
  obtain ⟨h2, h3, h4⟩ := TautString.string_unique h (isString_iff.mp h1) hX.2 hn h0
  exact ⟨h2.symm, h3.symm, fun e he => (h4 e he).symm⟩

/-- `R` runs from (0,0) to (1,1) inside the tube of radius ε. It may be any such function on [0,1]. -/
structure InTube (X : Sample n) (ε : ℝ) (R : ℝ → ℝ) : Prop where
  first : R 0 = 0
  last : R 1 = 1
  low : ∀ x ∈ Ioo (0:ℝ) 1, upTo X x - ε ≤ R x
  high : ∀ x ∈ Ioo (0:ℝ) 1, R x ≤ below X x + ε

/-- The length of the graph of `R` over [0,1]: the supremum of the lengths of its inscribed polygons. -/
def length (R : ℝ → ℝ) : ℝ≥0∞ :=
  eVariationOn (fun x => (!₂[x, R x] : EuclideanSpace ℝ (Fin 2))) (Icc 0 1)

theorem inTube_iff {R : ℝ → ℝ} : InTube X ε R ↔ TautString.InTube X ε R :=
  ⟨fun h => ⟨h.first, h.last, h.low, h.high⟩, fun h => ⟨h.first, h.last, h.low, h.high⟩⟩

theorem IsString.inTube (h : IsString X ε B v) : InTube X ε (path B v) :=
  inTube_iff.mpr (isString_iff.mp h).inTube

/-- **The string is shorter than every other path in the tube.** Its length is finite. -/
theorem string_shortest (h : IsString X ε B v) : length (path B v) < ⊤ ∧ ∀ R, InTube X ε R →
    (∃ x ∈ Icc (0:ℝ) 1, R x ≠ path B v x) → length (path B v) < length R := by
  have h1 := isString_iff.mp h
  refine ⟨(h1.shortest (inTube_iff.mp h.inTube)).1.lt_top, fun R hR ⟨x, hx, hne⟩ => ?_⟩
  by_contra hle
  exact hne ((h1.shortest (inTube_iff.mp hR)).2.2 (not_lt.mp hle) x hx)

/-- **The usual definition and ours agree.** Let the observations be distinct and in (0,1), and ε ≥ 1/(2n). A path in
the tube is a shortest one if and only if it is the string. -/
theorem shortest_iff (hn : 0 < n) (hX : Distinct X) (hε : 1/n ≤ 2*ε) (R : ℝ → ℝ) :
    (InTube X ε R ∧ ∀ Q, InTube X ε Q → length R ≤ length Q) ↔
      ∃ B v, IsString X ε B v ∧ ∀ x ∈ Icc (0:ℝ) 1, R x = path B v x := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨B, v, h, -⟩ := string_exists hn hX hε
    refine ⟨B, v, h, ?_⟩
    by_contra! h3
    exact ((string_shortest h).2 R h1 h3).not_ge (h2 _ h.inTube)
  · rintro ⟨B, v, h, hR⟩
    have hp := h.inTube
    have e : length R = length (path B v) := eVariationOn.congr fun x hx => by simp only [hR x hx]
    refine ⟨⟨?_, ?_, fun x hx => ?_, fun x hx => ?_⟩, fun Q hQ => ?_⟩
    · rw [hR 0 (by simp)]; exact hp.first
    · rw [hR 1 (by simp)]; exact hp.last
    · rw [hR x ⟨hx.1.le, hx.2.le⟩]; exact hp.low x hx
    · rw [hR x ⟨hx.1.le, hx.2.le⟩]; exact hp.high x hx
    · rw [e]; exact ((isString_iff.mp h).shortest (inTube_iff.mp hQ)).2.1

/-- **The string has the least ∫ φ(R') for every strictly convex φ**, among the absolutely continuous paths R in the
tube. With φ(s) = √(1+s²) this is the length, and with φ(s) = s² the energy. We ask that φ(R') is integrable. If it is
not, its integral is +∞, because φ is above a linear function. -/
theorem string_convex (h : IsString X ε B v) {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ univ φ) {R : ℝ → ℝ}
    (hR : InTube X ε R) (hc : AbsolutelyContinuousOnInterval R 0 1)
    (hi : IntervalIntegrable (fun x => φ (deriv R x)) volume 0 1) (hne : ∃ x ∈ Icc (0:ℝ) 1, R x ≠ path B v x) :
    ∫ x in (0:ℝ)..1, φ (steps B v x) < ∫ x in (0:ℝ)..1, φ (deriv R x) := by
  by_contra hle
  obtain ⟨x, hx, hne⟩ := hne
  exact hne (((isString_iff.mp h).convex (inTube_iff.mp hR) hφ.convexOn hc hi).2 hφ (not_lt.mp hle) x hx)

/-- **The string is a penalized fit.** Its slope s minimizes ½ ∫ g² - (1/n) ∑ g(X_i) + ε TV(g) over all g
of bounded variation. Every other g is worse by ½ ∫ (g - s)² at least. Here g(X_i) is the larger of the
two one-sided limits, and TV is the total variation on (0,1). -/
theorem string_minimizes (hn : 0 < n) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hε : 0 ≤ ε)
    (h : IsString X ε B v) {g : ℝ → ℝ} (hg : BoundedVariationOn g (Icc 0 1)) :
    let cost (g : ℝ → ℝ) : ℝ := (1/2) * (∫ x in (0:ℝ)..1, g x^2) -
      (∑ i, max (g.leftLim (X i)) (g.rightLim (X i))) / n + ε * (eVariationOn g (Ioo 0 1)).toReal
    cost (steps B v) + (1/2) * ∫ x in (0:ℝ)..1, (g x - steps B v x)^2 ≤ cost g :=
  TautString.string_minimizes (isString_iff.mp h) hX hn hε hg

/-! ## The risk -/

/-- **The risk of the string** (Theorem 1). Let f in H¹[0,1] be a piecewise monotone density. Let the
radius r(X) be any measurable function of the sample between two sequences that satisfy `Radius`. Then
the histogram of the string has the risk G J(f) n^(-2/3), and the loss itself has this size, in mean. The
same holds for the slope of the string. For a fixed radius take lo = hi. -/
theorem string_risk (hf : Density f) (hp : PiecewiseMonotone f) {lo hi : ℕ → ℝ} (hl : Radius lo)
    (hh : Radius hi) {r : ∀ n, Sample n → ℝ} (hm : ∀ n, Measurable (r n))
    (hr : ∀ᶠ n in atTop, ∀ᵐ X ∂samples f n, r n X ∈ Icc (lo n) (hi n))
    {B : ∀ n, Sample n → Bins} {v : ∀ n, Sample n → ℝ × ℝ → ℝ}
    (hs : ∀ᶠ n in atTop, ∀ᵐ X ∂samples f n, IsString X (r n X) (B n X) (v n X)) :
    (HasRisk f (fun n X => loss f (stringHist X (B n X) (v n X))) (G * J f) ∧
      Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ) * loss f (stringHist X (B n X) (v n X)) - G * J f|
        ∂samples f n) atTop (𝓝 0)) ∧
    (HasRisk f (fun n X => loss f (steps (B n X) (v n X))) (G * J f) ∧
      Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ) * loss f (steps (B n X) (v n X)) - G * J f|
        ∂samples f n) atTop (𝓝 0)) := by
  simp only [samples_eq, isString_iff] at hr hs
  have hl := radius_iff.mp hl
  have hh := radius_iff.mp hh
  have key := TautString.any_tube_l1 hf.h1 hp hl hh hm hr B v hs
  obtain ⟨S, H, m1, m2, h⟩ := TautString.exists_rule_of (r := fun n X => max (lo n) (r n X))
    (fun n => measurable_const.max (hm n))
    (hl.enough.mono fun n h X => h.trans (by gcongr; exact le_max_left _ _))
  have h1 : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, r n X ∈ Icc (lo n) (hi n) ∧
      TautString.IsString X (r n X) (B n X) (v n X) ∧
      TautString.stepFn (B n X) (v n X) = S n X ∧
      TautString.tautHist X (B n X) (v n X) = H n X := by
    filter_upwards [hs, h, hr] with n h2 h3 h4
    filter_upwards [h2, TautString.good_ae hf.h1 n, h4] with X h5 h6 h7
    have h8 := (h3 X h6).2 (B n X) (v n X)
    rw [max_eq_right h7.1] at h8
    exact ⟨h7, h5, h8 h5⟩
  have hS : TautString.HistOf f lo hi S H := h1.mono fun n h2 => ⟨m1 n, m2 n, h2.mono
    fun X ⟨a, b, c, d⟩ => ⟨r n X, a, _, _, b, fun x => congrFun c x, fun x => congrFun d x⟩⟩
  simp only [hasRisk_iff, samples_eq]
  exact ⟨⟨TautString.loss_risk hf.h1 hp hl hh hS (.inr rfl)
      (U := fun n X => TautString.tautHist X (B n X) (v n X))
      (h1.mono fun n h2 => h2.mono fun X h3 => h3.2.2.2), key.1⟩,
    ⟨TautString.loss_risk hf.h1 hp hl hh hS (.inl rfl)
      (U := fun n X => TautString.stepFn (B n X) (v n X))
      (h1.mono fun n h2 => h2.mono fun X h3 => h3.2.2.1), key.2⟩⟩

/-- **The constant** (Theorem 2). Let W be a two-sided Brownian motion, with the independent sides
W₁(t) = W(t) and W₂(t) = W(-t). Almost surely W(t) - t² has exactly one largest point Z. Its variance
gives G = 4^(2/3) Var Z. And 0.6635 < G < 0.6645. -/
theorem string_constant :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W₁ W₂ : ℝ≥0 → Ω → ℝ),
      IsBrownianReal W₁ P → IsBrownianReal W₂ P →
      IndepFun (fun ω t => W₁ t ω) (fun ω t => W₂ t ω) P →
      let W (t : ℝ) (ω : Ω) : ℝ := W₁ t.toNNReal ω + W₂ (-t).toNNReal ω
      (∀ᵐ ω ∂P, ∃! z, ∀ t, W t ω - t^2 ≤ W z ω - z^2) ∧
      ∀ Z : Ω → ℝ, (∀ᵐ ω ∂P, ∀ t, W t ω - t^2 ≤ W (Z ω) ω - (Z ω)^2) →
        MemLp Z 2 P ∧ G = 4^(2/3:ℝ) * Var[Z; P]) ∧
    0.6635 < G ∧ G < 0.6645 :=
  ⟨fun _ _ _ _ _ _ h1 h2 h3 => ⟨TautString.argmax_unique h1 h2 h3,
    fun _ hZ => TautString.chernoff_constant h1 h2 h3 hZ⟩, TautRange.tautG_digits⟩

/-- **One rule, and the two oracles** (Corollary 4). For every radius there is one measurable function H of
the sample and the place that is the histogram of the string at every sample with distinct observations,
if n is large. It has the risk G J(f) n^(-2/3) for every piecewise monotone density in H¹[0,1]. If f is
not uniform and n is large, then its risk is more than 2.04 times that of the oracle, and less than 0.81
times that of every partition fixed before the data. -/
theorem string_rule {ε : ℕ → ℝ} (hε : Radius ε) : ∃ H : ∀ n, Sample n → ℝ → ℝ,
    (∀ n, Measurable (Function.uncurry (H n))) ∧
    (∀ᶠ n in atTop, ∀ X : Sample n, Distinct X →
      ∃ B v, IsString X (ε n) B v ∧ stringHist X B v = H n X) ∧
    ∀ f, Density f → PiecewiseMonotone f →
      HasRisk f (fun n X => loss f (H n X)) (G * J f) ∧
      (NotUniform f → ∀ᶠ n in atTop,
        2.04 * ∫ X, oracle f X ∂samples f n < ∫ X, loss f (H n X) ∂samples f n ∧
        ∫ X, loss f (H n X) ∂samples f n < 0.81 * fixedRisk f n) := by
  have hε := radius_iff.mp hε
  obtain ⟨S, H, h1, h2, h3⟩ := TautString.exists_rule hε
  refine ⟨H, h2, h3.mono fun n h X hX => ?_, fun f hf hp => ?_⟩
  · obtain ⟨⟨B, v, h4⟩, h5⟩ := h X hX
    exact ⟨B, v, isString_iff.mpr h4, (h5 B v h4).2⟩
  have hS : TautString.HistOf f ε ε S H := h3.mono fun n h => ⟨h1 n, h2 n,
    (TautString.good_ae hf.h1 n).mono fun X hX => by
      obtain ⟨⟨B, v, h4⟩, h5⟩ := h X hX
      exact ⟨ε n, ⟨le_rfl, le_rfl⟩, B, v, h4, fun x => congrFun (h5 B v h4).1 x,
        fun x => congrFun (h5 B v h4).2 x⟩⟩
  have hr : HasRisk f (fun n X => loss f (H n X)) (G * J f) :=
    hasRisk_iff.mpr (TautString.loss_risk hf.h1 hp hε hε hS (.inr rfl) (U := H)
      (.of_forall fun _ => ae_of_all _ fun _ => rfl))
  refine ⟨hr, fun hu => ?_⟩
  have hJ : 0 < J f := Information.J_pos hf.h1 hu
  have a1 : 2.04 * (C * J f) < G * J f := by
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right TautRange.tautG_ratio.1 hJ
  have a2 : G * J f < 0.81 * ((3/4)^(2/3:ℝ) * J f) := by
    rw [← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ hJ
    rw [← TautRange.classicalK_eq]
    exact TautRange.tautG_ratio.2
  filter_upwards [((oracle_loss hf).1.2.const_mul 2.04).eventually_lt hr.2 a1,
    hr.2.eventually_lt ((fixed_bins hf).1.const_mul 0.81) a2, eventually_gt_atTop 0] with n b1 b2 hn
  have hn' : (0:ℝ) < (n:ℝ)^(2/3:ℝ) := by positivity
  exact ⟨lt_of_mul_lt_mul_left (by linarith) hn'.le, lt_of_mul_lt_mul_left (by linarith) hn'.le⟩

/-! ## The conditions -/

/-- n^(2/3) times the risk of every string of radius n^(-γ) tends to infinity. -/
def StringFails (f : ℝ → ℝ) (γ : ℝ) : Prop :=
  ∀ (B : ∀ n, Sample n → Bins) (v : ∀ n, Sample n → ℝ × ℝ → ℝ),
    (∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂samples f n, IsString X ((n:ℝ)^(-γ)) (B n X) (v n X)) →
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
      ∫⁻ X, ENNReal.ofReal (loss f (stringHist X (B n X) (v n X))) ∂samples f n) atTop (𝓝 ⊤)

/-- **Neither the radius nor H¹ can be relaxed much.** The density (2-γ)(1-x)^(1-γ) is monotone and in
H¹[0,1], and the string of radius n^(-γ) fails, for 0 < γ < 1/2. The density (1+β)(1-x)^β is monotone
and has a finite J, and the string of radius n^(-1/2) fails, for 0 < β < 1/2. That the second density is not in
H¹[0,1] is easy to see and is not part of the statement. -/
theorem string_fails :
    (∀ γ : ℝ, 0 < γ → γ < 1/2 → ∃ f, (f = fun x => (1 + (1-γ)) * (1-x)^(1-γ)) ∧ Density f ∧
      PiecewiseMonotone f ∧ StringFails f γ) ∧
    ∀ β : ℝ, 0 < β → β < 1/2 → ∃ f, (f = fun x => (1+β) * (1-x)^β) ∧ PiecewiseMonotone f ∧
      IntervalIntegrable (fun x => (f x * |deriv f x|)^(2/3:ℝ)) volume 0 1 ∧ StringFails f (1/2) := by
  have h (f : ℝ → ℝ) (γ : ℝ) (h : StringEnds.Fails f γ) : StringFails f γ := fun B v hs => by
    simp only [samples_eq, isString_iff] at hs ⊢
    exact (h B v hs).1
  refine ⟨fun γ h0 h1 => ⟨_, rfl, ?_⟩, fun β h0 h1 => ⟨_, rfl, ?_⟩⟩
  · obtain ⟨h2, h3, h4⟩ := StringEnds.wide_tube h0 h1
    exact ⟨density_iff.mpr h2, h3, h _ _ h4⟩
  · obtain ⟨h2, h3, h4⟩ := StringEnds.steep_end h0 h1
    exact ⟨h2, h3, h _ _ h4⟩

/-! ## A bound for all estimators -/

/-- `g` is a positive density in H¹[0,1] within `r` of `f`. On every interval on which `f` is
nondecreasing so is `g`, and on every interval on which `f` is nonincreasing so is `g`. -/
structure NearDensity (f : ℝ → ℝ) (r : ℝ) (g : ℝ → ℝ) : Prop where
  density : Density g
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < g x
  close : ∀ x ∈ Icc (0:ℝ) 1, |g x - f x| ≤ r
  mono : ∀ S ⊆ Icc (0:ℝ) 1, S.OrdConnected → MonotoneOn f S → MonotoneOn g S
  anti : ∀ S ⊆ Icc (0:ℝ) 1, S.OrdConnected → AntitoneOn f S → AntitoneOn g S

/-- **No estimator has the constant C near f** (Theorem 6). Let f be a positive density on [0,1] with a
continuous derivative. There is A such that for all large n every estimator has a density g within
A n^(-1/3) of f at which its risk is at least 0.34 J(f) n^(-2/3). If f is not uniform, this is more than
1.04 C J(f) n^(-2/3). An estimator is any measurable function of the sample and the place. -/
theorem local_bound (hf : Density f) (hc : ContDiffOn ℝ 1 f (Icc 0 1))
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) :
    (∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Sample n → ℝ → ℝ, Measurable (Function.uncurry h) →
      ∃ g, NearDensity f (A * (n:ℝ)^(-(1/3):ℝ)) g ∧ ENNReal.ofReal (0.34 * J f) ≤
        ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
          ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((h X x - g x)^2)) ∂samples g n) ∧
    (NotUniform f → 1.04 * (C * J f) < 0.34 * J f) := by
  refine ⟨?_, fun hu => ?_⟩
  swap
  · rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith [show C < 0.32509 from BrownianRange.sharpC_between.2])
      (Information.J_pos hf.h1 hu)
  obtain ⟨A, hA, h⟩ := LocalMinimax.local_minimax hc hpos hf.mass
  refine ⟨A, hA, h.mono fun n h1 e he => ?_⟩
  obtain ⟨g, h2, h3⟩ := h1 e he
  refine ⟨g, ⟨density_iff.mpr h2.h1, h2.pos, h2.close, h2.mono, h2.anti⟩, ?_⟩
  rw [samples_eq, unit_eq]
  exact h3

end Survey
