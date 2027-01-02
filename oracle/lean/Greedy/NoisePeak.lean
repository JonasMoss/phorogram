import Greedy.NoiseReflect

/-!
# A two-sided peak that is calm on one side

At a fixed time k the path before k, read backwards, and the path after k are independent Brownian
motions. `peak_prob`: both stay below a line a + θj up to time N, and one of them is calm, with
probability at most 2 q^J s², where s bounds the chance of staying below the line and q < 1 is the
factor per block from `calm_below`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace GrownNoise

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- The path after k. -/
def after (X : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) (j : ℕ) : ℝ := X (k+j : ℕ) ω - X k ω

/-- The path before k, read backwards. It is constant after the first k steps. -/
def before (X : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) (j : ℕ) : ℝ := X (k-j : ℕ) ω - X k ω

/-- A Brownian motion that runs backwards from c to 0 and then goes on after c. -/
theorem reversed (h : IsPreBrownianReal X P) (c : ℝ≥0) :
    IsPreBrownianReal (fun t ω => X (c - t) ω + X (max t c) ω - 2 * X c ω) P := by
  classical
  have hp := h.isGaussianProcess.isProbabilityMeasure
  have m2 (u : ℝ≥0) : MemLp (X u) 2 P := (h.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
  have m3 : MemLp (fun ω => 2 * X c ω) 2 P := (m2 c).const_mul _
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun t => ?_) (fun s t hst => ?_)
  · refine h.isGaussianProcess.of_isGaussianProcess fun t => ⟨{c - t, max t c, c},
      { toFun x := x ⟨c - t, by simp⟩ + x ⟨max t c, by simp⟩ - 2 * x ⟨c, by simp⟩
        map_add' x y := by simp only [Pi.add_apply]; ring
        map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
      fun ω => rfl⟩
  · have i1 (u : ℝ≥0) : Integrable (fun ω => X u ω) P := h.integrable_eval u
    have i2 (u : ℝ≥0) : ∫ ω, X u ω ∂P = 0 := h.integral_eval u
    have i3 : Integrable (fun ω => X (c - t) ω + X (max t c) ω) P := (i1 _).add (i1 _)
    rw [integral_sub i3 ((i1 _).const_mul _), integral_add (i1 _) (i1 _),
      integral_const_mul, i2, i2, i2]
    simp
  · have e (t : ℝ≥0) : (fun ω => X (c - t) ω + X (max t c) ω - 2 * X c ω) =
        X (c - t) + X (max t c) - fun ω => 2 * X c ω := rfl
    have m4 (t : ℝ≥0) : MemLp (X (c - t) + X (max t c)) 2 P := (m2 _).add (m2 _)
    rw [e, e, covariance_sub_left (m4 s) m3 ((m4 t).sub m3), covariance_sub_right (m4 s) (m4 t) m3,
      covariance_sub_right m3 (m4 t) m3, covariance_const_mul_right, covariance_const_mul_left,
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_add_left (m2 _) (m2 _) (m4 t), covariance_add_right (m2 _) (m2 _) (m2 _),
      covariance_add_right (m2 _) (m2 _) (m2 _), covariance_add_right (m2 _) (m2 _) (m2 _),
      covariance_add_left (m2 _) (m2 _) (m2 _)]
    simp only [h.covariance_eval, min_self]
    have hst' : (s:ℝ) ≤ t := hst
    rcases le_total t c with htc | htc
    · have hsc := hst.trans htc
      have a1 : c - t ≤ c - s := tsub_le_tsub_left hst c
      simp only [max_eq_right htc, max_eq_right hsc, min_eq_right a1,
        min_eq_left (tsub_le_self : c - s ≤ c), min_eq_right (tsub_le_self : c - t ≤ c), min_self]
      rw [NNReal.coe_sub htc, NNReal.coe_sub hsc]
      ring
    · simp only [tsub_eq_zero_of_le htc, max_eq_left htc, min_eq_right (zero_le : 0 ≤ c),
        min_eq_right (zero_le : 0 ≤ c - s), min_eq_left htc]
      rcases le_total s c with hsc | hsc
      · simp only [max_eq_right hsc, min_eq_left ((tsub_le_self : c - s ≤ c).trans htc),
          min_eq_left (tsub_le_self : c - s ≤ c), min_eq_left htc, min_self,
          min_eq_right (zero_le : 0 ≤ c)]
        rw [NNReal.coe_sub hsc, NNReal.coe_zero]
        ring
      · simp only [tsub_eq_zero_of_le hsc, max_eq_left hsc, min_eq_left hst, min_eq_right hsc,
          zero_min, min_zero, NNReal.coe_zero]
        ring

theorem after_brownian (h : IsPreBrownianReal X P) (k : ℕ) {Q : Set (ℕ → ℝ)} :
    IsPreBrownianReal (fun t ω => X (k+t) ω - X k ω) P ∧
      {ω | after X k ω ∈ Q} = {ω | walk (fun t ω => X (k+t) ω - X k ω) ω ∈ Q} := by
  refine ⟨h.shift k, ?_⟩
  have : after X k = walk (fun t ω => X (k+t) ω - X k ω) := by
    funext ω j; simp [after, walk]
  rw [this]

/-- Q only looks at the first N steps. -/
def Early (N : ℕ) (Q : Set (ℕ → ℝ)) : Prop := ∀ x y : ℕ → ℝ, (∀ j ≤ N, x j = y j) → x ∈ Q → y ∈ Q

theorem below_early (N : ℕ) (a θ : ℝ) : Early N (Below N a θ) :=
  fun x y h hx j h1 h2 => by rw [← h j h2]; exact hx j h1 h2

theorem calm_early {N j₀ J : ℕ} (hJ : j₀*4^J ≤ N) (c : ℝ) : Early N (Calm j₀ J c) :=
  fun x y h hx i hi => by
    rw [← h _ ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hi)).trans hJ)]
    exact hx i hi

theorem before_brownian (h : IsPreBrownianReal X P) {k N : ℕ} (hN : N ≤ k) {Q : Set (ℕ → ℝ)}
    (hQ : Early N Q) : ∃ Y : ℝ≥0 → Ω → ℝ, IsPreBrownianReal Y P ∧
      {ω | before X k ω ∈ Q} = {ω | walk Y ω ∈ Q} := by
  refine ⟨_, reversed h k, ?_⟩
  have e (ω : Ω) (j : ℕ) (hj : j ≤ N) : before X k ω j =
      walk (fun t ω => X (k - t) ω + X (max t k) ω - 2 * X k ω) ω j := by
    have h1 : (j:ℝ≥0) ≤ k := by exact_mod_cast hj.trans hN
    simp only [before, walk, max_eq_right h1, Nat.cast_tsub]
    ring
  ext ω
  exact ⟨hQ _ _ (e ω), hQ _ _ fun j hj => (e ω j hj).symm⟩

theorem sides_indep (h : IsPreBrownianReal X P) (k : ℕ) : IndepFun (after X k) (before X k) P := by
  have h1 := h.indepFun_shift k
  exact h1.comp (φ := fun x : ℝ≥0 → ℝ => fun j : ℕ => x j)
    (ψ := fun x : Iic (k:ℝ≥0) → ℝ => fun j : ℕ => x ⟨(k-j : ℕ), by simp⟩ - x ⟨k, by simp⟩)
    (by fun_prop) (by fun_prop) |>.congr
    (by filter_upwards with ω; funext j; simp [after]) (by filter_upwards with ω; rfl)

theorem calm_measurable (j₀ J : ℕ) (c : ℝ) : MeasurableSet (Calm j₀ J c) := by
  have : Calm j₀ J c = ⋂ i ∈ Finset.range (J+1),
      {x : ℕ → ℝ | |x (j₀*4^i)| ≤ c * √((j₀*4^i : ℕ):ℝ)} := by
    ext x; simp [Calm]
  rw [this]
  exact Finset.measurableSet_biInter _ fun i _ => measurableSet_le
    (f := fun x : ℕ → ℝ => |x (j₀*4^i)|) (by fun_prop) measurable_const

/-- Both sides stay below the line, and one side is calm. -/
def Peak (N j₀ J : ℕ) (a θ c : ℝ) (l r : ℕ → ℝ) : Prop :=
  l ∈ Below N a θ ∧ r ∈ Below N a θ ∧ (l ∈ Calm j₀ J c ∨ r ∈ Calm j₀ J c)

theorem peak_prob (h : IsPreBrownianReal X P) {N j₀ J k : ℕ} (hN : N ≤ k) (hj₀ : 0 < j₀)
    (hJ : j₀*4^J ≤ N) {a θ c s : ℝ} (hc : 0 ≤ c)
    (hs : ∀ Y : ℝ≥0 → Ω → ℝ, IsPreBrownianReal Y P →
      P.real {ω | walk Y ω ∈ Below N a θ} ≤ s) :
    P.real {ω | Peak N j₀ J a θ c (before X k ω) (after X k ω)} ≤
      2 * ((1 - γ.real (Iio (-(2*c))))^J * s^2) := by
  have hp := h.isGaussianProcess.isProbabilityMeasure
  set q := (1 - γ.real (Iio (-(2*c))))^J
  have hq : 0 ≤ q := pow_nonneg (by linarith [measureReal_le_one (μ := γ) (s := Iio (-(2*c)))]) _
  have hs0 : 0 ≤ s := measureReal_nonneg.trans (hs X h)
  have mB := below_measurable N a θ
  have mC := calm_measurable j₀ J c
  have one (Y : ℝ≥0 → Ω → ℝ) (hY : IsPreBrownianReal Y P) :
      P.real {ω | walk Y ω ∈ Below N a θ ∩ Calm j₀ J c} ≤ q * s :=
    (calm_below hY hj₀ hc).trans (mul_le_mul_of_nonneg_left (hs Y hY) hq)
  have ind {A B : Set (ℕ → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
      P.real {ω | before X k ω ∈ A ∧ after X k ω ∈ B} =
        P.real {ω | before X k ω ∈ A} * P.real {ω | after X k ω ∈ B} := by
    have := (sides_indep h k).symm.measure_inter_preimage_eq_mul A B hA hB
    rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul]
    exact congrArg _ this
  have L1 : P.real {ω | before X k ω ∈ Below N a θ} ≤ s := by
    obtain ⟨Y, hY, e⟩ := before_brownian h hN (below_early N a θ)
    rw [e]; exact hs Y hY
  have L2 : P.real {ω | before X k ω ∈ Below N a θ ∩ Calm j₀ J c} ≤ q * s := by
    obtain ⟨Y, hY, e⟩ := before_brownian h hN (Q := Below N a θ ∩ Calm j₀ J c)
      fun x y hxy hx => ⟨below_early N a θ x y hxy hx.1, calm_early hJ c x y hxy hx.2⟩
    rw [e]; exact one Y hY
  have R1 : P.real {ω | after X k ω ∈ Below N a θ} ≤ s := by
    rw [(after_brownian h k).2]; exact hs _ (after_brownian h k (Q := univ)).1
  have R2 : P.real {ω | after X k ω ∈ Below N a θ ∩ Calm j₀ J c} ≤ q * s := by
    rw [(after_brownian h k).2]; exact one _ (after_brownian h k (Q := univ)).1
  have hsub : {ω | Peak N j₀ J a θ c (before X k ω) (after X k ω)} ⊆
      {ω | before X k ω ∈ Below N a θ ∩ Calm j₀ J c ∧ after X k ω ∈ Below N a θ} ∪
      {ω | before X k ω ∈ Below N a θ ∧ after X k ω ∈ Below N a θ ∩ Calm j₀ J c} := by
    rintro ω ⟨h1, h2, h3 | h3⟩
    · exact .inl ⟨⟨h1, h3⟩, h2⟩
    · exact .inr ⟨h1, h2, h3⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  rw [ind (mB.inter mC) mB, ind mB (mB.inter mC)]
  have h1 := mul_le_mul L2 R1 measureReal_nonneg (by positivity)
  have h2 := mul_le_mul L1 R2 measureReal_nonneg hs0
  linarith

end GrownNoise
