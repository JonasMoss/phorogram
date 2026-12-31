import Greedy.NoiseSpike
import Greedy.NoiseEvents

/-!
# Rough cells of a sample

τ is the sequence of centred counts, in cells of u steps. `Rough`: near the start of cell k the counts
move by more than V times the square root of the distance. `RoughPeak`: they do so, and the cell also
holds a two-sided peak. `rough_prob` and `rough_peak_prob` bound the probabilities for one cell of a
uniform sample, by the coupling with Brownian motion (`near_prob`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace GrownNoise
open OracleCount

/-- Distance in steps. -/
def gap (i k : ℕ) : ℕ := (i-k) + (k-i)

theorem gap_add (k j : ℕ) : gap (k+j) k = j := by unfold gap; omega
theorem gap_sub {k j : ℕ} (h : j ≤ k) : gap (k-j) k = j := by unfold gap; omega
theorem gap_cases (i k : ℕ) : i = k + gap i k ∨ i = k - gap i k ∧ gap i k ≤ k := by
  unfold gap; omega

/-- Close to step k the path moves by more than V√(max(distance, u)). -/
def Rough (n u : ℕ) (V : ℝ) (t : ℕ) (τ : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ i ≤ n, gap i k ≤ t ∧ V*√(max (gap i k) u : ℕ) < |τ i - τ k|

/-- Step k is a peak for all steps up to the distance N. -/
def Top (n N : ℕ) (a θ : ℝ) (τ : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i ≤ n, gap i k ≤ N → σ*(τ i - τ k) ≤ a + θ*gap i k

/-- A step with a peak that is rough, or with a large movement within one cell. -/
def RoughPeak (n u J J' : ℕ) (x θ V : ℝ) (τ : ℕ → ℝ) (k : ℕ) : Prop :=
  2^J'*u ≤ k ∧ k + 4*(2^J*u) ≤ n ∧ ((∃ i ≤ u, (x+1)*√u < |τ (k+i) - τ k|) ∨
    Top n (4*(2^J*u)) ((x+3)*√u) θ τ k ∧ Rough n u V (2^J'*u) τ k)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

theorem after_jumps (h : IsPreBrownianReal X P) {u : ℕ} (hu : 0 < u) (k J : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    P.real {ω | after X k ω ∈ Jumps u J v} ≤ (J+1)*(4*Real.exp (-v^2/8)) := by
  have hp := h.isGaussianProcess.isProbabilityMeasure
  have one (s m : ℕ) (hm : 0 < m) : P.real {ω | after X k ω ∈ Jump s m v} ≤
      4*Real.exp (-v^2/8) := by
    refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans
      ((after_large h (k+s) hm hv).trans ?_)
    · obtain ⟨j, hj, h1⟩ := hω
      refine ⟨j, hj, ?_⟩
      simp only [after, walk] at h1 ⊢
      rw [← add_assoc] at h1
      rwa [sub_sub_sub_cancel_right] at h1
    · gcongr 4*?_
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg v])
  have e : {ω | after X k ω ∈ Jumps u J v} ⊆ {ω | after X k ω ∈ Jump 0 u v} ∪
      ⋃ i ∈ Finset.range J, {ω | after X k ω ∈ Jump (2^i*u) (2^i*u) v} := by
    rintro ω (h2 | h2)
    · exact .inl h2
    · obtain ⟨i, hi, h2⟩ := mem_iUnion₂.mp h2
      exact .inr (mem_iUnion₂.mpr ⟨i, hi, h2⟩)
  refine (measureReal_mono e (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add (one 0 u hu) ((measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun i _ => one (2^i*u) (2^i*u) (by positivity)))).trans (le_of_eq ?_)))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem before_jumps (h : IsPreBrownianReal X P) {u : ℕ} (hu : 0 < u) (k J : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    P.real {ω | before X k ω ∈ Jumps u J v} ≤ (J+1)*(4*Real.exp (-v^2/8)) := by
  have hp := h.isGaussianProcess.isProbabilityMeasure
  have one (s m : ℕ) (hm : 0 < m) : P.real {ω | before X k ω ∈ Jump s m v} ≤
      4*Real.exp (-v^2/8) := by
    refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans
      ((after_large h (k-(s+m)) hm (b := v/2) (by positivity)).trans (le_of_eq ?_))
    · obtain ⟨j, hj, h1⟩ := hω
      by_contra hn
      simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hn
      have a1 := hn (k-(s+j) - (k-(s+m))) (by omega)
      have a2 := hn (k-s - (k-(s+m))) (by omega)
      rw [show k-(s+m) + (k-(s+j) - (k-(s+m))) = k-(s+j) by omega] at a1
      rw [show k-(s+m) + (k-s - (k-(s+m))) = k-s by omega] at a2
      simp only [before, walk] at h1 a1 a2
      rw [sub_sub_sub_cancel_right] at h1
      have a3 := abs_sub_le (X (k-(s+j) : ℕ) ω) (X (k-(s+m) : ℕ) ω) (X (k-s : ℕ) ω)
      rw [abs_sub_comm (X (k-(s+m) : ℕ) ω)] at a3
      linarith
    · congr 2; ring
  have e : {ω | before X k ω ∈ Jumps u J v} ⊆ {ω | before X k ω ∈ Jump 0 u v} ∪
      ⋃ i ∈ Finset.range J, {ω | before X k ω ∈ Jump (2^i*u) (2^i*u) v} := by
    rintro ω (h2 | h2)
    · exact .inl h2
    · obtain ⟨i, hi, h2⟩ := mem_iUnion₂.mp h2
      exact .inr (mem_iUnion₂.mpr ⟨i, hi, h2⟩)
  refine (measureReal_mono e (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add (one 0 u hu) ((measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun i _ => one (2^i*u) (2^i*u) (by positivity)))).trans (le_of_eq ?_)))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

omit [MeasurableSpace Ω] in
/-- A rough place of a path has a jump on one side. -/
theorem Rough.jumps {n u J t k : ℕ} {V : ℝ} {ω : Ω} (h : Rough n u V t (walk X ω) k) (hu : 0 < u)
    (hV : 0 ≤ V) (ht : t ≤ 2^J*u) :
    before X k ω ∈ Jumps u J (V/4) ∨ after X k ω ∈ Jumps u J (V/4) := by
  obtain ⟨i, -, h1, h2⟩ := h
  by_contra hn
  rw [not_or] at hn
  rcases gap_cases i k with e | ⟨e, -⟩
  · have := no_jumps hu (show 0 ≤ V/4 by positivity) (by simp [after]) hn.2 (h1.trans ht)
    have e2 : after X k ω (gap i k) = walk X ω i - walk X ω k := by
      simp only [after, walk]; rw [← e]
    rw [e2] at this; linarith
  · have := no_jumps hu (show 0 ≤ V/4 by positivity) (by simp [before]) hn.1 (h1.trans ht)
    have e2 : before X k ω (gap i k) = walk X ω i - walk X ω k := by
      simp only [before, walk]; rw [← e]
    rw [e2] at this; linarith

/-! ### From counts to Brownian motion -/

theorem Near.at {n : ℕ} {e : ℕ → ℝ} {τ x : ℕ → ℝ} (h : Near n e τ x) {i k : ℕ} (hi : i ≤ n)
    (hk : k ≤ n) : |(τ i - τ k) - (x i - x k)| ≤ e (gap i k) := by
  rcases gap_cases i k with g | ⟨g, g2⟩
  · have := h k (gap i k) (by omega)
    rwa [← g] at this
  · have := h i (gap i k) (by omega)
    rw [show i + gap i k = k by omega, ← abs_neg] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; ring

theorem Rough.near {n u t k : ℕ} {V D θ : ℝ} {τ x : ℕ → ℝ} (h : Rough n u V t τ k)
    (hn : Near n (fun v => D + θ*v) τ x) (hk : k ≤ n) (hθ : 0 ≤ θ) (h1 : D ≤ V/4*√u)
    (h2 : θ*√t ≤ V/4) : Rough n u (V/2) t x k := by
  obtain ⟨i, hi, hg, h3⟩ := h
  refine ⟨i, hi, hg, ?_⟩
  have h4 := hn.at hi hk
  have h5 := abs_sub_abs_le_abs_sub (τ i - τ k) (x i - x k)
  set m := max (gap i k) u
  have hV : 0 ≤ V/4 := (by positivity : 0 ≤ θ*√t).trans h2
  have a1 : √(u:ℝ) ≤ √(m:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast le_max_right _ _)
  have a2 : V/4*√u ≤ V/4*√m := by gcongr
  have a3 : θ*(gap i k : ℕ) ≤ V/4*√m := by
    have b1 : √(gap i k : ℝ) ≤ √(m:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast le_max_left _ _)
    have b2 : √(gap i k : ℝ) ≤ √(t:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hg)
    calc θ*(gap i k : ℕ) = θ*√(gap i k : ℝ)*√(gap i k : ℝ) := by
          rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      _ ≤ θ*√t*√m := by gcongr
      _ ≤ _ := by gcongr
  linarith

/-- The counts of a uniform sample and a Brownian path, up to D log n and a small slope. -/
theorem near_prob : ∃ (D : ℝ) (N : ℕ), 0 < D ∧ ∀ n : ℕ, N ≤ n → ∀ Q : (ℕ → ℝ) → Prop,
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ),
      IsPreBrownianReal X P ∧ ∀ (S : Set Ω), (∀ ω, ∀ τ, Q τ →
        Near n (fun v => D*Real.log n + √(8*Real.log n/n)*v) τ (walk X ω) → ω ∈ S) →
        (iidLaw uniformTime n).real {u | Q (tal u)} ≤ P.real S + 1/(n:ℝ)^3 := by
  obtain ⟨A, K', c, hA, hK, hc, HC⟩ := coupling
  refine ⟨2*(A+4/c), max 3 ⌈K'+4⌉₊, by positivity, fun n hn Q => ?_⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hnK : K'+4 ≤ n := Nat.ceil_le.mp ((le_max_right _ _).trans hn)
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  obtain ⟨Ω, mΩ, P, hP, V, X, d, hV, hd⟩ := HC n hn0
  have hX := hV.brownian
  refine ⟨Ω, mΩ, P, X, hX, fun S hS => ?_⟩
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn'
  have hss : √(n:ℝ)*√n = n := Real.mul_self_sqrt hn'.le
  set b := √(8*Real.log n)
  have p4 := hd (4/c*Real.log n) (by positivity)
  have p3 := path_large hX hn0 (show 0 ≤ b by positivity)
  have e4 (y : ℝ) (hy : y = -(4*Real.log n)) : Real.exp y = 1/(n:ℝ)^4 := by
    rw [hy, Real.exp_neg, show 4*Real.log (n:ℝ) = Real.log ((n:ℝ)^4) by
      rw [Real.log_pow]; norm_num, Real.exp_log (by positivity), one_div]
  rw [e4 _ (by field_simp)] at p4
  rw [e4 _ (by simp only [b]; rw [Real.sq_sqrt (by positivity)]; ring)] at p3
  rw [← hV.sample.measureReal_preimage (tal_measurable hn0 Q).nullMeasurableSet]
  have hsub : ∀ᵐ ω ∂P, ω ∈ V ⁻¹' {u | Q (tal u)} → ω ∈
      S ∪ ({ω | A * Real.log n + 4/c*Real.log n < d ω} ∪ {ω | ∃ j ≤ n, b * √n < |X j ω|}) := by
    filter_upwards [hV.near] with ω hω hQ
    by_contra hno
    simp only [mem_union, not_or, mem_ofPred_eq, not_lt, not_exists, not_and] at hno
    obtain ⟨n0, n1, n2⟩ := hno
    refine n0 (hS ω _ hQ fun i v hiv => ?_)
    have hXn := n2 n le_rfl
    have a1 := abs_le.mp ((hω (i+v) hiv).trans n1)
    have a2 := abs_le.mp ((hω i (by omega)).trans n1)
    have a3 : |(v:ℝ)/n * X n ω| ≤ √(8*Real.log n/n)*v := by
      rw [abs_mul, abs_of_nonneg (by positivity), Real.sqrt_div (by positivity)]
      calc (v:ℝ)/n*|X n ω| ≤ v/n*(b*√n) := by gcongr
        _ = b/√n*v*((√n*√n)/n) := by field_simp
        _ = _ := by rw [hss, div_self hn'.ne', mul_one]
    have a4 := abs_le.mp a3
    simp only [tal, walk, min_eq_left hiv, min_eq_left (show i ≤ n by omega)]
    have a5 : ((i+v:ℕ):ℝ)/n * X n ω = (i:ℝ)/n * X n ω + (v:ℝ)/n * X n ω := by push_cast; ring
    rw [a5] at a1
    have a6 : 2*(A+4/c)*Real.log n = 2*(A*Real.log n + 4/c*Real.log n) := by ring
    rw [a6, abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a4.1, a4.2]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    ((measureReal_union_le _ _).trans (add_le_add_right ((measureReal_union_le _ _).trans
      ((add_le_add p4 p3).trans ?_)) _))
  rw [show K'*(1/(n:ℝ)^4) + 4*(1/(n:ℝ)^4) = (K'+4)/n^4 by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc (K'+4)*(n:ℝ)^3 ≤ n*n^3 := by gcongr
    _ = _ := by ring

/-- **Rough cells are rare.** -/
theorem rough_prob : ∃ (D : ℝ) (N : ℕ), 0 < D ∧ ∀ n : ℕ, N ≤ n → ∀ (u t J k : ℕ) (V : ℝ), 0 < u →
    k ≤ n → t ≤ 2^J*u → D*Real.log n ≤ V/4*√u → √(8*Real.log n/n)*√t ≤ V/4 →
      (iidLaw uniformTime n).real {y | Rough n u V t (tal y) k} ≤
        8*(J+1)*Real.exp (-(V^2/512)) + 1/(n:ℝ)^3 := by
  obtain ⟨D, N, hD, H⟩ := near_prob
  refine ⟨D, N, hD, fun n hn u t J k V hu hk ht h1 h2 => ?_⟩
  obtain ⟨Ω, mΩ, P, X, hX, H⟩ := H n hn fun τ => Rough n u V t τ k
  have hp := hX.isGaussianProcess.isProbabilityMeasure
  have hV : 0 ≤ V := by
    have := (by positivity : 0 ≤ √(8*Real.log n/n)*√t).trans h2
    linarith
  refine (H ({ω | before X k ω ∈ Jumps u J (V/2/4)} ∪ {ω | after X k ω ∈ Jumps u J (V/2/4)})
    fun ω τ hτ hN => ?_).trans (add_le_add_left ((measureReal_union_le _ _).trans
      ((add_le_add (before_jumps hX hu k J (by positivity))
        (after_jumps hX hu k J (by positivity))).trans (le_of_eq ?_))) _)
  · exact (hτ.near hN hk (Real.sqrt_nonneg _) h1 h2).jumps hu (by positivity) ht
  · rw [show -(V/2/4)^2/8 = -(V^2/512) by ring]; ring

theorem neg_brownian (h : IsPreBrownianReal X P) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsPreBrownianReal (fun t ω => σ * X t ω) P := by
  rcases hσ with rfl | rfl
  · simpa using h
  · convert h.neg using 3; simp

theorem jumps_sign {u J : ℕ} {v σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : ℕ → ℝ} (h : x ∈ Jumps u J v) :
    (fun j => σ * x j) ∈ Jumps u J v := by
  have one {s m : ℕ} (h : x ∈ Jump s m v) : (fun j => σ * x j) ∈ Jump s m v := by
    obtain ⟨j, hj, h⟩ := h
    refine ⟨j, hj, ?_⟩
    rw [← mul_sub, abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul]
    exact h
  rcases h with h | h
  · exact .inl (one h)
  · obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp h
    exact .inr (mem_iUnion₂.mpr ⟨i, hi, one h⟩)

/-- **Rough peaks are much rarer**, by the factor 1/2^J, up to powers of x. -/
theorem rough_peak_prob : ∃ (D : ℝ) (N : ℕ), 0 < D ∧ ∀ n : ℕ, N ≤ n →
    ∀ (u J J' k : ℕ) (V x θ : ℝ), 0 < u → J+2 ≤ J' → 8 ≤ V → 0 ≤ x → 0 ≤ θ →
      D*Real.log n ≤ √u/2 → √(8*Real.log n/n)*√(2^J'*u : ℕ) ≤ V/4 →
      (θ+√(8*Real.log n/n))*√(4*(2^J*u) : ℕ)*(x+5) ≤ 1 →
      ((4*(2^J*u) : ℕ):ℝ)*Real.exp (-((x+5)*√u)^2/2) ≤ tiny (x+5) →
      (iidLaw uniformTime n).real {y | RoughPeak n u J J' x θ V (tal y) k} ≤
        2*((J'+1)*(3240*(x+5)^3*Real.exp (-(V/8-1)^2/2)/2^J + 2740*(x+5)^2*Real.exp (-x^2/2))) +
          4*Real.exp (-x^2/2) + 1/(n:ℝ)^3 := by
  obtain ⟨D, N, hD, H⟩ := near_prob
  refine ⟨D, N, hD, fun n hn u J J' k V x θ hu hJ hV hx hθ h1 h2 h3 h4 => ?_⟩
  obtain ⟨Ω, mΩ, P, X, hX, H⟩ := H n hn fun τ => RoughPeak n u J J' x θ V τ k
  have hp := hX.isGaussianProcess.isProbabilityMeasure
  set θ₁ := √(8*Real.log n/n)
  have hθ₁ : 0 ≤ θ₁ := Real.sqrt_nonneg _
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hru : 0 < √(u:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hruu : √(u:ℝ)*√u = u := Real.mul_self_sqrt (by linarith)
  have hu2 : θ₁*√u ≤ 1/5 := by
    have a1 : √(u:ℝ) ≤ √(4*(2^J*u) : ℕ) := Real.sqrt_le_sqrt (by
      exact_mod_cast (Nat.le_mul_of_pos_left u (show 0 < 2^J by positivity)).trans
        (Nat.le_mul_of_pos_left _ (by norm_num)))
    have a2 : θ₁*√u*5 ≤ (θ+θ₁)*√(4*(2^J*u) : ℕ)*(x+5) := by gcongr <;> linarith
    linarith
  by_cases hk : 2^J'*u ≤ k ∧ k + 4*(2^J*u) ≤ n
  swap
  · have : {y : Fin n → ℝ | RoughPeak n u J J' x θ V (tal y) k} = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hk ⟨h.1, h.2.1⟩
    rw [this, measureReal_empty]; positivity
  obtain ⟨k1, k2⟩ := hk
  let PJ (σ : ℝ) : Set Ω := {ω | PeakJump u J J' ((x+5)*√u) (θ+θ₁) (V/8)
    (before (fun t ω => σ * X t ω) k ω) (after (fun t ω => σ * X t ω) k ω)}
  have pj {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : P.real (PJ σ) ≤
      (J'+1)*(3240*(x+5)^3*Real.exp (-(V/8-1)^2/2)/2^J + 2740*(x+5)^2*Real.exp (-x^2/2)) := by
    refine (peak_jump (neg_brownian hX hσ) hJ k1 hu (ℓ := x+5) (by positivity) (by linarith) le_rfl
      (by linarith) (by positivity) h3 h4).trans ?_
    have : tiny (x+5) ≤ Real.exp (-x^2/2) := Real.exp_le_exp.mpr (by nlinarith)
    gcongr
  have po := after_large hX k hu hx
  have hun : u ≤ 4*(2^J*u) := (Nat.le_mul_of_pos_left u (show 0 < 2^J by positivity)).trans
    (Nat.le_mul_of_pos_left _ (by norm_num))
  refine (H ((PJ 1 ∪ PJ (-1)) ∪ {ω | ∃ j ≤ u, x*√u < |walk X ω (k+j) - walk X ω k|})
    fun ω τ hτ hN => ?_).trans (add_le_add_left ((measureReal_union_le _ _).trans
      ((add_le_add ((measureReal_union_le _ _).trans (add_le_add (pj (.inl rfl)) (pj (.inr rfl))))
        po).trans (le_of_eq (by ring)))) _)
  obtain ⟨-, -, ⟨i, hi, h5⟩ | ⟨⟨σ, hσ, h5⟩, h6⟩⟩ := hτ
  · refine .inr ⟨i, hi, ?_⟩
    have a1 := hN k i (by omega)
    have a2 := abs_sub_abs_le_abs_sub (τ (k+i) - τ k) (walk X ω (k+i) - walk X ω k)
    have a3 : θ₁*i ≤ 1/5*√u := by
      have : (i:ℝ) ≤ u := by exact_mod_cast hi
      calc θ₁*i ≤ θ₁*u := by gcongr
        _ = θ₁*√u*√u := by rw [mul_assoc, hruu]
        _ ≤ _ := by gcongr
    linarith
  · have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have j1 := (h6.near hN (by omega) hθ₁ (h1.trans (by nlinarith)) h2).jumps hu
      (by linarith) le_rfl
    rw [show V/2/4 = V/8 by ring] at j1
    have eb : before (fun t ω => σ * X t ω) k ω = fun j => σ * before X k ω j := by
      funext j; simp only [before]; ring
    have ea : after (fun t ω => σ * X t ω) k ω = fun j => σ * after X k ω j := by
      funext j; simp only [after]; ring
    have low (i : ℕ) (hi : i ≤ n) (hg : gap i k ≤ 4*(2^J*u)) :
        σ*(walk X ω i - walk X ω k) ≤ (x+5)*√u + (θ+θ₁)*gap i k := by
      have a1 := hN.at hi (show k ≤ n by omega)
      have a2 := h5 i hi hg
      have a3 : |σ*((τ i - τ k) - (walk X ω i - walk X ω k))| ≤ D*Real.log n + θ₁*gap i k := by
        rw [abs_mul, hσ1, one_mul]; exact a1
      have := (abs_le.mp a3).1
      linarith
    have key : ω ∈ PJ σ := by
      refine ⟨?_, ?_, ?_⟩
      · rw [eb]
        intro j _ j2
        have hjk : j ≤ k := by
          have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (show 0 < 2 by norm_num) hJ)
          have e : 2^(J+2)*u = 4*(2^J*u) := by ring
          omega
        have := low (k-j) (by omega) (by rwa [gap_sub hjk])
        rwa [gap_sub hjk] at this
      · rw [ea]
        intro j _ j2
        have := low (k+j) (by omega) (by rwa [gap_add])
        rwa [gap_add] at this
      · rw [ea, eb]
        exact j1.imp (jumps_sign hσ) (jumps_sign hσ)
    rcases hσ with rfl | rfl
    · exact .inl (.inl key)
    · exact .inl (.inr key)

end GrownNoise
