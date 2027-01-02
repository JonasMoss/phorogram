module

public import MenuSharp.PatternLoss
import Mathlib.Tactic

/-! # The loss at a peak for a periodic pattern

`pattern_loss`: the mean of `peakMean` over a period is at least K₀(√ḡ - 1) - ε, where ḡ is the mean
gap in coarse cells and K₀ = γ₂/(√2-1). The bounds for T and K do not depend on the pattern, only on
the largest gap. The equal pattern is the best one by `equal_spacing`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

variable {k P G N : ℕ} {B : ℤ → Prop}

/-- Two mean maxima over nearly the same time. -/
theorem tops_far {b A ε : ℝ} (hb : 0 < b) (hA : 0 ≤ A) (hε : 0 < ε) : ∃ m₁ : ℕ, ∀ m ≥ m₁,
    ∀ n : ℕ, (m:ℝ)*b - A ≤ n → peakLoss*(√b-1) - ε ≤ meanTop n - √b*meanTop m := by
  have hs : 0 < √b := Real.sqrt_pos.2 hb
  obtain ⟨ε₁, hε₁, h1⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁*(3+√b) ≤ ε :=
    ⟨ε/(3+√b), by positivity, by rw [div_mul_cancel₀ _ (by positivity)]⟩
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.1 top_limit ε₁ hε₁
  have t1 : Tendsto (fun m : ℕ => (m:ℝ)*b) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hb
  have t2 : Tendsto (fun m : ℕ => A/√((m:ℝ)*b)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp t1)
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 ((t1.eventually_ge_atTop (A+n₁+1)).and
    (t2.eventually_le_const hε₁))
  refine ⟨max m₁ n₁, fun m hm n hn => ?_⟩
  obtain ⟨h2, h3⟩ := hm₁ m (le_of_max_le_left hm)
  have h4 : n₁ ≤ n := by
    have : (n₁:ℝ) ≤ n := by linarith
    exact_mod_cast this
  have h5 := hn₁ n h4
  have h6 := hn₁ m (le_of_max_le_right hm)
  rw [Real.dist_eq, abs_lt] at h5 h6
  have hx : 0 < (m:ℝ)*b := by have : (0:ℝ) ≤ n₁ := Nat.cast_nonneg _; linarith
  have hr : 0 < √((m:ℝ)*b) := Real.sqrt_pos.2 hx
  have h7 : √((m:ℝ)*b) - A/√((m:ℝ)*b) ≤ √(n:ℝ) := by
    rcases le_total (√((m:ℝ)*b) - A/√((m:ℝ)*b)) 0 with h8 | h8
    · exact h8.trans (Real.sqrt_nonneg _)
    · refine Real.le_sqrt_of_sq_le ?_
      have h9 : √((m:ℝ)*b)^2 = m*b := Real.sq_sqrt hx.le
      have h10 : √((m:ℝ)*b)*(A/√((m:ℝ)*b)) = A := by field_simp
      have h11 : 0 ≤ A/√((m:ℝ)*b) := by positivity
      nlinarith
  have h8 : √((m:ℝ)*b) = √(m:ℝ)*√b := Real.sqrt_mul (Nat.cast_nonneg _) _
  have h9 := halfMean_pos
  have h10 := halfMean_le
  have h11 : halfMean*(2*(√(m:ℝ)*√b)) - 2*ε₁ ≤ halfMean*(2*√(n:ℝ)) := by
    rw [h8] at h7 h3
    nlinarith
  have h12 : √b*meanTop m ≤ √b*(halfMean*(2*√(m:ℝ)) - peakLoss + ε₁) :=
    mul_le_mul_of_nonneg_left (by linarith) hs.le
  nlinarith

theorem sum_cells (f : ℕ → ℝ) (k P : ℕ) :
    ∑ c ∈ Finset.range P, ∑ o ∈ Finset.range k, f (k*c+o) = ∑ x ∈ Finset.range (k*P), f x := by
  induction P with
  | zero => simp
  | succ P ih => rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]

theorem per_sum {f : ℕ → ℝ} {Q : ℕ} (hf : ∀ x, f (x+Q) = f x) (a : ℕ) :
    ∑ x ∈ Finset.range Q, f (a+x) = ∑ x ∈ Finset.range Q, f x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun r => f (a+r)) Q
    have h2 := Finset.sum_range_succ' (fun r => f (a+r)) Q
    rw [hf a, h2] at h1
    simp only [add_zero, ← add_assoc] at h1
    rw [← add_right_cancel h1]
    exact Finset.sum_congr rfl fun r _ => by congr 1; ring

/-- The bound for one pattern, with the constants T, C, K. -/
theorem pattern_mean (hB : Pattern k P G N B) {J K : ℕ} {T C ε : ℝ} (hT : 0 < T)
    (hC0 : 0 ≤ C) (hε : 0 < ε)
    (hC : ∀ (k y x a : ℕ), 0 < k → y ≤ k*G → G+1 ≤ a →
      ∫⁻ f, cmean a (fun p => ENNReal.ofReal (lin k p y - noise k f x)^2) ∂gaussLaw ≤
        ENNReal.ofReal C)
    (hK : J + 1 ≤ K) (H : ∀ a b, K ≤ a → K ≤ b → ∀ (Φ : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞),
      Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => Φ q.1 q.2) → (∀ p, Upto' (J+1) (Φ p)) →
      (∀ q, Upto' (J+1) fun p => Φ p q) → (∀ p q, Φ p q ≤ ENNReal.ofReal T) →
        cmean2 a b Φ ≤ cmean2 K K Φ + 2 * ENNReal.ofReal ε) :
    (peakLoss*(√((P:ℝ)/N) - 1) - 5*ε - C/T)*(k*P : ℕ) ≤
      ∑ t ∈ Finset.range (k*P), pm k J K T B (t:ℤ) := by
  have hk := hB.k_pos
  have hP := hB.P_pos
  have hN := hB.N_pos
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hP0 : (0:ℝ) < P := by exact_mod_cast hP
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hs : 0 < √(k:ℝ) := Real.sqrt_pos.2 hk0
  set b : ℝ := (P:ℝ)/N with hb
  have hb0 : 0 < b := by positivity
  -- h with small chances
  obtain ⟨h, hh⟩ : ∃ h, (5*T*P + 2*K*T)*upR h ≤ ε := by
    have h1 := upR_tendsto.const_mul (5*T*P + 2*K*T)
    rw [mul_zero] at h1
    exact (h1.eventually_le_const hε).exists
  obtain ⟨m₁, hm₁⟩ := tops_far hb0 (by positivity : (0:ℝ) ≤ P+1) hε
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℕ, ∀ m ≥ m₂, ((P:ℝ)+1) + (2*(G+1)+2*h+h+K) ≤ m*b :=
    eventually_atTop.1 ((tendsto_natCast_atTop_atTop.atTop_mul_const hb0).eventually_ge_atTop _)
  obtain ⟨m, hm, hbest⟩ := gaps_best hB (mul_pos hε hs) (max m₁ m₂)
  -- one start
  have one (i o : ℕ) (ho : o < k) : peakLoss*(√b-1) - ε + √b*meanTop m -
      (√(k:ℝ))⁻¹ * fromAt B i m ≤ (∑ c ∈ Finset.range P, pm k J K T B
        (((plc B i + o : ℕ):ℤ) + (k*c : ℕ)))/P + (3*ε + C/T) := by
    have hfar := hB.far i m
    let r := plc B (i+m) - (plc B i + o)
    have hdiv : (m:ℝ)*b - P ≤ ((m/N)*P : ℕ) := by
      have h1 : (m:ℝ) ≤ (m/N : ℕ)*N + N := by
        have h2 := Nat.div_add_mod m N
        have h3 := Nat.mod_lt m hN
        have : m ≤ (m/N)*N + N := by rw [mul_comm]; omega
        exact_mod_cast this
      have h2 : (m:ℝ)/N ≤ (m/N : ℕ) + 1 := by rw [div_le_iff₀ hN0]; linarith
      have h3 : (m:ℝ)*b = m/N*P := by rw [hb]; ring
      push_cast; rw [h3]; nlinarith
    have hbig := hm₂ m (le_of_max_le_right hm)
    have h1P : 1 ≤ (m/N)*P := by
      have : (0:ℝ) < ((m/N)*P : ℕ) := by
        have : (0:ℝ) ≤ 2*(G+1)+2*h+h+K := by positivity
        linarith
      exact_mod_cast this
    have hkP : (m/N)*(k*P) = k*((m/N)*P) := by ring
    have hle : k ≤ k*((m/N)*P) := Nat.le_mul_of_pos_right k h1P
    have hz : plc B i + o + r = plc B (i+m) := by simp only [r]; omega
    have hn : (m/N)*P - 1 ≤ r/k := by
      rw [Nat.le_div_iff_mul_le hk, Nat.sub_mul, one_mul, mul_comm ((m/N)*P)]
      simp only [r]; omega
    have hn' : (m:ℝ)*b - (P+1) ≤ (r/k : ℕ) := by
      have : (((m/N)*P : ℕ):ℝ) ≤ (r/k : ℕ) + 1 := by exact_mod_cast (by omega : (m/N)*P ≤ r/k+1)
      linarith
    have hn2 : 2*(G+1)+2*h+h+K ≤ r/k := by
      have : ((2*(G+1)+2*h+h+K : ℕ):ℝ) ≤ (r/k : ℕ) := by push_cast at hbig ⊢; linarith
      exact_mod_cast this
    have h2 := start_loss hB (n := r/k) (h := h) hT hC0 hε.le hC hK H (Nat.le_add_right _ _) hz
      (Nat.mul_div_le r k) (by omega) (by omega) (by omega)
    have h3 := hm₁ m (le_of_max_le_left hm) (r/k) hn'
    linarith
  -- the sum over all starts
  let S := ∑ t ∈ Finset.range (k*P), pm k J K T B (t:ℤ)
  have hper (x : ℕ) : pm k J K T B ((x+k*P : ℕ):ℤ) = pm k J K T B (x:ℤ) := by
    have := hB.pm_per J K T (x:ℤ)
    rw [Nat.cast_add]; exact this
  have inner (i : ℕ) : ∑ o ∈ Finset.range k, ∑ c ∈ Finset.range P, pm k J K T B
      (((plc B i + o : ℕ):ℤ) + (k*c : ℕ)) = S := by
    rw [Finset.sum_comm]
    have h1 := sum_cells (fun x => pm k J K T B ((plc B i + x : ℕ):ℤ)) k P
    have h2 := per_sum (f := fun x => pm k J K T B (x:ℤ)) hper (plc B i)
    refine Eq.trans ?_ (h1.trans h2)
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun o _ => by
      congr 1; push_cast; ring
  have tot : ∑ i ∈ Finset.range N, ∑ o ∈ Finset.range k, (peakLoss*(√b-1) - ε + √b*meanTop m -
      (√(k:ℝ))⁻¹ * fromAt B i m) ≤ ∑ i ∈ Finset.range N, ∑ o ∈ Finset.range k,
        ((∑ c ∈ Finset.range P, pm k J K T B (((plc B i + o : ℕ):ℤ) + (k*c : ℕ)))/P +
          (3*ε + C/T)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun o ho => one i o (Finset.mem_range.1 ho)
  have right : ∑ i ∈ Finset.range N, ∑ o ∈ Finset.range k,
        ((∑ c ∈ Finset.range P, pm k J K T B (((plc B i + o : ℕ):ℤ) + (k*c : ℕ)))/P +
          (3*ε + C/T)) = N*(S/P + k*(3*ε+C/T)) := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, inner, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  have left : ∑ i ∈ Finset.range N, ∑ o ∈ Finset.range k, (peakLoss*(√b-1) - ε + √b*meanTop m -
      (√(k:ℝ))⁻¹ * fromAt B i m) = N*(k*(peakLoss*(√b-1) - ε + √b*meanTop m)) -
        k*(√(k:ℝ))⁻¹ * ∑ i ∈ Finset.range N, fromAt B i m := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
    ring
  rw [left, right] at tot
  have hroot : √((k*P : ℕ)/(N:ℝ)) = √(k:ℝ)*√b := by
    rw [← Real.sqrt_mul hk0.le, hb]; congr 1; push_cast; ring
  rw [hroot, div_le_iff₀ hN0] at hbest
  have h1 : (√(k:ℝ))⁻¹ * ∑ i ∈ Finset.range N, fromAt B i m ≤ (√b*meanTop m + ε)*N := by
    rw [inv_mul_le_iff₀ hs]; linarith
  have h2 : N*(k*(peakLoss*(√b-1) - 5*ε - C/T)) ≤ N*(S/P) := by
    have h3 := mul_le_mul_of_nonneg_left h1 hk0.le
    nlinarith
  have h3 := le_of_mul_le_mul_left h2 hN0
  rw [le_div_iff₀ hP0] at h3
  change _ ≤ S
  push_cast
  linarith

/-- **The loss at a peak for a periodic pattern.** -/
theorem pattern_loss (G : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T, T₀ ≤ T → ∀ J : ℕ,
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → ∀ (k P N : ℕ) (B : ℤ → Prop), Pattern k P G N B →
      (peakLoss*(√((P:ℝ)/N) - 1) - ε)*(k*P : ℕ) ≤
        ∑ t ∈ Finset.range (k*P), pm k J K T B (t:ℤ) := by
  obtain ⟨C, hC, h⟩ := depth_moment G
  let c := C.toReal
  have hc : ENNReal.ofReal c = C := ENNReal.ofReal_toReal hC
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  refine ⟨2*(c+1)/ε, by positivity, fun T hT J => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hCT : c/T ≤ ε/2 := by
    rw [div_le_iff₀ hT0]
    rw [div_le_iff₀ hε] at hT
    linarith
  obtain ⟨K₀, hJ, H⟩ := two_upper (J+1) (T := ENNReal.ofReal T) ENNReal.ofReal_ne_top
    (ε := ENNReal.ofReal (ε/10)) (by simpa using hε)
  refine ⟨K₀, fun K hK k P N B hB => ?_⟩
  have h1 := pattern_mean hB hT0 hc0 (by positivity : 0 < ε/10) (by rw [hc]; exact h)
    (hJ.trans hK) (H K hK)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h1
  linarith

end OracleCount.MenuSharp
