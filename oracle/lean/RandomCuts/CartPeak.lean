import RandomCuts.Cart
import Greedy.NoiseCount

/-! # A cheap cut next to a chosen cut leaves a calm peak

Divide the line into cells of length 1/N. Suppose that every cell inside a bin holds a candidate. The
path has a peak at the chosen cut u, from both sides. If the chosen cut in one of the two parts is
cheap, then the path is also calm on that side. `cheap_peak` says this on the grid, in the form in
which `GrownNoise.peak_rare` bounds the probability. -/

open MeasureTheory Set Filter GrownNoise
noncomputable section
namespace OracleCount.RandomCuts

variable {M : ℕ} {w : ℝ → ℝ} {a c u v l L N : ℝ}

/-- Every cell inside the bin holds a candidate. -/
def Dense (N a c : ℝ) (U : Fin M → ℝ) : Prop :=
  ∀ k : ℕ, a ≤ k/N → (k+1)/N ≤ c → ∃ j, k/N ≤ place a c (U j) ∧ place a c (U j) ≤ (k+1)/N

/-- The path moves little in cell k. -/
def Fine (N : ℝ) (w : ℝ → ℝ) (k : ℕ) : Prop :=
  ∀ t, k/N ≤ t → t ≤ (k+1)/N → |w t - w (k/N)| ≤ 4*√(Real.log N)/√N

/-- A calm two-sided peak at the grid point k. -/
def PeakAt (N : ℝ) (w : ℝ → ℝ) (k : ℕ) : Prop :=
  steps N ≤ k ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Peak (steps N) (first N) (blocks N) (9*√(Real.log N)) (slope N) (calm 3 N)
    (fun j => σ*(w ((k-j : ℕ)/N) - w (k/N))*√N) (fun j => σ*(w ((k+j : ℕ)/N) - w (k/N))*√N)

/-- What the argument needs of N and L. -/
structure Big (N L : ℝ) : Prop where
  N0 : 0 < N
  L0 : 0 < L
  log : 1 ≤ Real.log N
  root : 81*Real.log N ≤ √N
  slope : (200*L)^2 ≤ Real.log N
  cube : L^3 = Real.log (Real.log N)/64
  fits : (steps N+2)/N ≤ L/100
  start : 0 < first N
  scales : first N*4^blocks N ≤ steps N
  upper : (steps N:ℝ) ≤ N/Real.log N

theorem Big.cells (h : Big N L) : L*200*(1/√N) ≤ GrownNoise.slope N := by
  have hN := h.N0
  have hL := h.L0
  rw [GrownNoise.slope, Real.sqrt_div (by linarith [h.log]), mul_one_div]
  gcongr
  rw [mul_comm]; exact Real.le_sqrt_of_sq_le h.slope

theorem root_div (hN : 0 < N) (x : ℝ) : x/N*√N = x/√N := by
  rw [div_mul_eq_mul_div, div_eq_div_iff hN.ne' (Real.sqrt_pos.mpr hN).ne', mul_assoc, Real.mul_self_sqrt hN.le]

/-- The peak on the grid. -/
theorem side_below (h : Big N L) {σ g k : ℝ} {j : ℕ} (hσ : |σ| = 1) (hv : |v-u| ≤ (j+1)/N)
    (hp : σ*(w v - w u) ≤ 200*L*|v-u|) (f1 : |w v - w g| ≤ 4*√(Real.log N)/√N)
    (f2 : |w u - w k| ≤ 4*√(Real.log N)/√N) :
    σ*(w g - w k)*√N ≤ 9*√(Real.log N) + slope N*j := by
  have hN := h.N0
  have hL := h.L0
  have hr : 0 < √N := Real.sqrt_pos.mpr hN
  have hrr : √N*√N = N := Real.mul_self_sqrt hN.le
  have hl := h.log
  have one (x : ℝ) : σ*x ≤ |x| := by rw [← one_mul |x|, ← hσ, ← abs_mul]; exact le_abs_self _
  have e : σ*(w g - w k) = σ*(w v - w u) + σ*(w u - w k) - σ*(w v - w g) := by ring
  have g1 := one (w u - w k)
  have g2 : -(σ*(w v - w g)) ≤ |w v - w g| := by
    have := one (w g - w v); rw [abs_sub_comm] at this; linarith
  have s1 : σ*(w g - w k) ≤ 200*L*((j+1)/N) + 8*√(Real.log N)/√N := by
    have : 200*L*|v-u| ≤ 200*L*((j+1)/N) := by gcongr
    have e2 : 8*√(Real.log N)/√N = 4*√(Real.log N)/√N + 4*√(Real.log N)/√N := by ring
    rw [e, e2]; linarith
  have s2 := mul_le_mul_of_nonneg_right s1 hr.le
  have e3 : (200*L*((j+1)/N) + 8*√(Real.log N)/√N)*√N = L*200*(1/√N)*(j+1) + 8*√(Real.log N) := by
    rw [add_mul, mul_assoc (200*L), root_div hN, div_mul_cancel₀ _ hr.ne']; ring
  rw [e3] at s2
  have s3 := mul_le_mul_of_nonneg_right h.cells (by positivity : (0:ℝ) ≤ j+1)
  have s4 : slope N ≤ √(Real.log N) := by
    refine Real.sqrt_le_sqrt (div_le_self (by linarith) ?_)
    have : 1 ≤ √N := by linarith [h.root]
    nlinarith
  linarith

/-- The calm side on the grid. -/
theorem side_calm (h : Big N L) {σ g k : ℝ} {i : ℕ} (hi : i ≤ blocks N) (hσ : |σ| = 1)
    (hv : |v-u| ≤ ((first N*4^i : ℕ)+1)/N) (hp : |w v - w u| ≤ √(L^3)*√|v-u| + L*|v-u|)
    (f1 : |w v - w g| ≤ 4*√(Real.log N)/√N) (f2 : |w u - w k| ≤ 4*√(Real.log N)/√N) :
    |σ*(w g - w k)*√N| ≤ calm 3 N*√((first N*4^i : ℕ):ℝ) := by
  have hN := h.N0
  have hL := h.L0
  have hr : 0 < √N := Real.sqrt_pos.mpr hN
  have hrr : √N*√N = N := Real.mul_self_sqrt hN.le
  have hl := h.log
  have hl0 : 0 < Real.log N := by linarith
  set j := first N*4^i with hj
  have j1 : √N ≤ j := by
    have a1 : √N ≤ first N := Nat.le_ceil _
    have a2 : first N ≤ j := Nat.le_mul_of_pos_right _ (by positivity)
    exact a1.trans (by exact_mod_cast a2)
  have j2 : (j:ℝ) ≤ N/Real.log N := by
    refine le_trans ?_ h.upper
    exact_mod_cast (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hi)).trans h.scales
  have hsl : 1 ≤ √(Real.log N) := Real.one_le_sqrt.mpr hl
  have j3 : 9*√(Real.log N) ≤ √(j:ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hl0.le]; linarith [h.root]
  have j4 : 1 ≤ √(j:ℝ) := by linarith
  have j5 : √(j:ℝ)^2 = j := Real.sq_sqrt (by positivity)
  have hrt : √((j:ℝ)+1) ≤ √(j:ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have e : σ*(w g - w k)*√N = σ*((w v - w u) + (w u - w k) - (w v - w g))*√N := by ring
  have s1 : |σ*(w g - w k)*√N| ≤ (|w v - w u| + 8*√(Real.log N)/√N)*√N := by
    rw [e, abs_mul, abs_mul, hσ, one_mul, abs_of_pos hr]
    refine mul_le_mul_of_nonneg_right ?_ hr.le
    have e2 : 8*√(Real.log N)/√N = 4*√(Real.log N)/√N + 4*√(Real.log N)/√N := by ring
    have := abs_sub ((w v - w u) + (w u - w k)) (w v - w g)
    have := abs_add_le (w v - w u) (w u - w k)
    rw [e2]; linarith
  have s2 : |w v - w u| ≤ √(L^3)*(√((j:ℝ)+1)/√N) + L*((j+1)/N) := by
    refine hp.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) (by gcongr))
    rw [← Real.sqrt_div (by positivity)]; exact Real.sqrt_le_sqrt hv
  have s3 : (√(L^3)*(√((j:ℝ)+1)/√N) + L*((j+1)/N) + 8*√(Real.log N)/√N)*√N =
      √(L^3)*√((j:ℝ)+1) + L*((j+1)/√N) + 8*√(Real.log N) := by
    rw [add_mul, add_mul, mul_assoc L, root_div hN, div_mul_cancel₀ _ hr.ne', mul_assoc,
      div_mul_cancel₀ _ hr.ne']
  have hcube : √(L^3) = √(Real.log (Real.log N))/8 := by
    rw [h.cube, Real.sqrt_div (Real.log_nonneg hl), show (64:ℝ) = 8^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcl : √(L^3) ≤ √(Real.log N) := by
    rw [hcube]
    have : √(Real.log (Real.log N)) ≤ √(Real.log N) :=
      Real.sqrt_le_sqrt ((Real.log_le_sub_one_of_pos hl0).trans (by linarith))
    linarith [Real.sqrt_nonneg (Real.log (Real.log N))]
  have s4 : L*((j+1)/√N) ≤ √(j:ℝ) := by
    have a1 : L ≤ √(Real.log N)/200 := by
      rw [le_div_iff₀ (by norm_num), mul_comm]; exact Real.le_sqrt_of_sq_le h.slope
    have a2 : √(j:ℝ)*√(Real.log N) ≤ √N := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by rwa [le_div_iff₀ hl0] at j2)
    rw [mul_div_assoc', div_le_iff₀ hr]
    calc L*((j:ℝ)+1) ≤ √(Real.log N)/200*(2*√(j:ℝ)^2) := by
          refine mul_le_mul a1 ?_ (by positivity) (by positivity)
          rw [j5]; nlinarith
      _ = √(j:ℝ)*(√(j:ℝ)*√(Real.log N))/100 := by ring
      _ ≤ √(j:ℝ)*√N/100 := by gcongr
      _ ≤ _ := by linarith [mul_pos (by linarith : 0 < √(j:ℝ)) hr]
  have s5 := mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg (L^3))
  have s6 := s1.trans (mul_le_mul_of_nonneg_right (add_le_add_left s2 _) hr.le)
  rw [s3] at s6
  rw [calm, ← hcube]
  linarith

/-- **A cheap cut next to a chosen cut leaves a calm peak at the chosen cut.** -/
theorem cheap_peak (h : Big N L) {M' : ℕ} {U : Fin M → ℝ} {U' : Fin M' → ℝ} {a' c' : ℝ} {i : Fin M} {i' : Fin M'}
    (hU : ∀ j, U j ∈ Ioo (0:ℝ) 1) (hU' : ∀ j, U' j ∈ Ioo (0:ℝ) 1) (ha : 0 ≤ a) (hac : a < c)
    (hr : c-a ≤ 100*L) (hu : u = place a c (U i)) (h1 : (c-a)/100 ≤ u-a) (h2 : (c-a)/100 ≤ c-u)
    (h1' : L/100 ≤ u-a) (h2' : L/100 ≤ c-u) (hi : Loud w a c U i)
    (hdev : |dev w a c u| ≤ L*(c-a)) (hw : |w c - w a| ≤ L*(c-a)) (hD : Dense N a c U)
    (hside : a' = a ∧ c' = u ∨ a' = u ∧ c' = c) (hr' : c'-a' ≤ L) (hw' : |w c' - w a'| ≤ L*(c'-a'))
    (hD' : Dense N a' c' U') (hi' : Loud w a' c' U' i') (hq : bump w a' c' (place a' c' (U' i')) ≤ L^3/8)
    (hf : ∀ k : ℕ, a ≤ k/N → k/N ≤ c → Fine N w k) : PeakAt N w ⌊u*N⌋₊ := by
  have hN := h.N0
  have hL := h.L0
  have hu1 : a < u := by linarith
  have hu2 : u < c := by linarith
  have ha' : a' < c' := by rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hu0 : 0 ≤ u*N := by have : 0 < u := by linarith
                           positivity
  set k := ⌊u*N⌋₊
  have k1 : (k:ℝ)/N ≤ u := by rw [div_le_iff₀ hN]; exact Nat.floor_le hu0
  have k2 : u ≤ ((k:ℝ)+1)/N := by rw [le_div_iff₀ hN]; exact (Nat.lt_floor_add_one _).le
  have hfit : ((steps N:ℝ)+2)/N ≤ L/100 := h.fits
  have hs0 : (0:ℝ) ≤ (steps N:ℝ)/N := by positivity
  have hN1 : 0 < 1/N := by positivity
  have split2 (x y : ℝ) : (x+y)/N = x/N + y/N := add_div _ _ _
  rw [split2] at hfit k2
  have two : (2:ℝ)/N = 1/N + 1/N := by ring
  rw [two] at hfit
  have hka : a ≤ k/N := by linarith
  have fk := hf k hka (by linarith)
  have f2 : |w u - w (k/N)| ≤ 4*√(Real.log N)/√N := fk u k1 (by rw [split2]; exact k2)
  have hkj {j : ℕ} (hj : j ≤ steps N) : j ≤ k := by
    have : (j:ℝ) < k+1 := by
      have a1 : (j:ℝ)/N ≤ (steps N:ℝ)/N := by gcongr
      have a2 : (j:ℝ)/N < (k+1)/N := by rw [split2]; linarith
      exact (div_lt_div_iff_of_pos_right hN).mp a2
    have : j < k+1 := by exact_mod_cast this
    omega
  have hjN {j : ℕ} (hj : j ≤ steps N) : (j:ℝ)/N ≤ (steps N:ℝ)/N := by gcongr
  -- the sign of the chosen cut
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 ≤ σ*(dev w a c u - (c-a)/2*arch a c u) := by
    rcases le_total 0 (dev w a c u - (c-a)/2*arch a c u) with h | h
    · exact ⟨1, .inl rfl, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith⟩
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have peak (j : Fin M) := loud_peak (w := w) hL hr hu1 hu2 (place_mem hac (hU j)).1 (place_mem hac (hU j)).2
    h1 h2 (hu ▸ hi j) hdev hw hσ hs
  have quiet (j : Fin M') := loud_quiet hL hr' (place_mem ha' (hU' i')).1 (place_mem ha' (hU' i')).2
    (place_mem ha' (hU' j)).1 (place_mem ha' (hU' j)).2 (hi' j) hq
  have right {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ steps N) : a ≤ (k+j : ℕ)/N ∧ ((k+j : ℕ)+1)/N ≤ c ∧ u ≤ (k+j : ℕ)/N := by
    have := hjN hj
    have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj1
    have : 1/N ≤ (j:ℝ)/N := by gcongr
    push_cast
    simp only [split2]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have left {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ steps N) : a ≤ (k-j : ℕ)/N ∧ ((k-j : ℕ)+1)/N ≤ u := by
    have := hjN hj
    have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj1
    have : 1/N ≤ (j:ℝ)/N := by gcongr
    rw [Nat.cast_sub (hkj hj)]
    simp only [split2, sub_div]
    constructor <;> linarith
  have dr {v : ℝ} {j : ℕ} (hv1 : (k+j : ℕ)/N ≤ v) (hv2 : v ≤ ((k+j : ℕ)+1)/N) : |v-u| ≤ (j+1)/N := by
    push_cast at hv1 hv2
    simp only [split2] at hv1 hv2 ⊢
    rw [abs_le]; constructor <;> linarith [show (0:ℝ) ≤ j/N by positivity]
  have dl {v : ℝ} {j : ℕ} (hj : j ≤ steps N) (hv1 : (k-j : ℕ)/N ≤ v) (hv2 : v ≤ ((k-j : ℕ)+1)/N) : |v-u| ≤ (j+1)/N := by
    rw [Nat.cast_sub (hkj hj)] at hv1 hv2
    simp only [split2, sub_div] at hv1 hv2 ⊢
    rw [abs_le]; constructor <;> linarith [show (0:ℝ) ≤ j/N by positivity]
  refine ⟨hkj le_rfl, σ, hσ, fun j hj1 hj => ?_, fun j hj1 hj => ?_, ?_⟩
  · obtain ⟨b1, b2⟩ := left hj1 hj
    obtain ⟨m, m1, m2⟩ := hD _ b1 (by linarith)
    exact side_below h hσa (dl hj m1 m2) (peak m) (hf _ b1 (by linarith) _ m1 m2) f2
  · obtain ⟨b1, b2, b3⟩ := right hj1 hj
    obtain ⟨m, m1, m2⟩ := hD _ b1 b2
    exact side_below h hσa (dr m1 m2) (peak m) (hf _ b1 (by linarith) _ m1 m2) f2
  · have hn {i : ℕ} (hi : i ≤ blocks N) : 1 ≤ first N*4^i ∧ first N*4^i ≤ steps N :=
      ⟨Nat.mul_pos h.start (by positivity),
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hi)).trans h.scales⟩
    rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine .inl fun i hi => ?_
      obtain ⟨n1, n2⟩ := hn hi
      obtain ⟨b1, b2⟩ := left n1 n2
      obtain ⟨m, m1, m2⟩ := hD' _ b1 b2
      have hm := place_mem ha' (hU' m)
      refine side_calm h hi hσa (dl n2 m1 m2) ?_ (hf _ b1 (by linarith) _ m1 m2) f2
      rw [abs_sub_comm (place _ _ _) c', abs_of_pos (sub_pos.mpr hm.2)]
      exact quiet_right (quiet m) hm.1 hm.2 hw'
    · refine .inr fun i hi => ?_
      obtain ⟨n1, n2⟩ := hn hi
      obtain ⟨b1, b2, b3⟩ := right n1 n2
      obtain ⟨m, m1, m2⟩ := hD' _ b3 b2
      have hm := place_mem ha' (hU' m)
      refine side_calm h hi hσa (dr m1 m2) ?_ (hf _ b1 (by linarith) _ m1 m2) f2
      rw [abs_of_pos (sub_pos.mpr hm.1)]
      exact quiet_left (quiet m) hm.1 hm.2 hw'

end OracleCount.RandomCuts
