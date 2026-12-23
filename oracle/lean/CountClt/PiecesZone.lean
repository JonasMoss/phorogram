module

public import CountClt.PiecesShell
public import CountClt.PiecesDefect
public import CountClt.PiecesUniform
import CountClt.PiecesLower
import CountClt.NormalWindows
import CountClt.WaveOuter
import Mathlib.Tactic

/-! # The variance of the count near a critical point

`zone_variance`: the count of the zone of radius ϑ around a critical point has a variance of at most
C ϑ n, where C does not depend on ϑ. The zone of radius ϑ_j is the zone of radius ϑ_{j+1} and two
sides. In units s_j the sides belong to densities with common bounds, so their variances are at most
C ϑ_j n (`side_sd`), and the defects at the two cuts are small (`outer_sd`). This is repeated until
2^j is about n^{1/(4+2α)}. There the zone has so few units that its count is o(√n). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open AlmostSure GeneralPilot

variable {f φ : ℝ → ℝ} {n n' : ℕ} {t s c d x y₁ y₂ z x₀ α : ℝ}
  {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-- The count of [x,z) minus the counts of [x,y₁) and [y₂,z). -/
def gapDefect (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (f : ℝ → ℝ) (n : ℕ) (x y₁ y₂ z : ℝ)
    (w : Batch) : ℝ :=
  seg win f n x z w - seg win f n x y₁ w - seg win f n y₂ z w

theorem gapDefect_field (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) (hcx : c ≤ x)
    (h1 : x ≤ y₁) (h2 : y₁ ≤ y₂) (h3 : y₂ ≤ z) (hzd : z ≤ d) :
    Measurable[countField (Ico c d)] (gapDefect win f n x y₁ y₂ z) := by
  have h {u v : ℝ} (hu : c ≤ u) (hv : v ≤ d) : Measurable[countField (Ico c d)] (seg win f n u v) :=
    (seg_field hw hf hn u v).mono (countField_mono (Ico_subset_Ico hu hv)) le_rfl
  let _ : MeasurableSpace Batch := countField (Ico c d)
  exact ((h hcx hzd).sub (h hcx (by linarith))).sub (h (by linarith) hzd)

theorem gapDefect_memLp (hw : IsWin win) (hf : Continuous f) (hn : 0 < n)
    [IsProbabilityMeasure (densLaw f)] :
    MemLp (gapDefect win f n x y₁ y₂ z) 2 (poissonSample (densLaw f) n) :=
  ((seg_memLp hw hf hn _ _ _ _).sub (seg_memLp hw hf hn _ _ _ _)).sub (seg_memLp hw hf hn _ _ _ _)

/-- **The defect in other units.** -/
theorem Zoomed.defect (h : Zoomed f φ n n' t s c d) (hf : H1Density f) (hφ : H1Density φ)
    (hφc : Continuous φ) (hw : IsWin win) (hcx : c ≤ x) (h1 : x ≤ y₁) (h2 : y₁ ≤ y₂)
    (h3 : y₂ ≤ z) (hzd : z ≤ d)
    (hI : Integrable (fun w => gapDefect win φ n' (t+s*x) (t+s*y₁) (t+s*y₂) (t+s*z) w ^ 4)
      (poissonSample (densLaw φ) n')) :
    Integrable (fun w => gapDefect win f n x y₁ y₂ z w ^ 4) (poissonSample (densLaw f) n) ∧
    ∫ w, gapDefect win f n x y₁ y₂ z w ^ 4 ∂poissonSample (densLaw f) n =
      ∫ w, gapDefect win φ n' (t+s*x) (t+s*y₁) (t+s*y₂) (t+s*z) w ^ 4
        ∂poissonSample (densLaw φ) n' := by
  have mono := (zoom_mono (t := t) h.pos).monotone
  have hs {a b : ℝ} (ha : c ≤ a) (hb : b ≤ d) :
      seg win f n a b = seg win φ n' (t+s*a) (t+s*b) ∘ zoom t s := by
    funext w
    rcases lt_or_ge a b with hab | hab
    · rw [seg_pos hab, Function.comp, seg_pos (zoom_mono h.pos hab), h.win_eq hw ha hab hb]; rfl
    · rw [seg_self hab, Function.comp, seg_self (mono hab)]
  let Φ : Batch → ℝ := fun w => gapDefect win φ n' (t+s*x) (t+s*y₁) (t+s*y₂) (t+s*z) w ^ 4
  have e : (fun w => gapDefect win f n x y₁ y₂ z w ^ 4) = Φ ∘ zoom t s := by
    funext w
    simp only [Φ, gapDefect, Function.comp, hs hcx hzd, hs hcx (show y₁ ≤ d by linarith),
      hs (show c ≤ y₂ by linarith) hzd]
  have m : Measurable[countField (Ico (t+s*c) (t+s*d))] Φ := by
    have := gapDefect_field hw hφc h.size' (mono hcx) (mono h1) (mono h2) (mono h3) (mono hzd)
    let _ : MeasurableSpace Batch := countField (Ico (t+s*c) (t+s*d))
    exact Measurable.pow_const this 4
  have m1 : Measurable Φ := m.mono (countField_le _) le_rfl
  have m2 : Measurable (Φ ∘ zoom t s) := m1.comp (zoom_meas t s)
  have l := h.law hf hφ m
  rw [e]
  constructor
  · have h4 : Integrable id ((poissonSample (densLaw φ) n').map Φ) :=
      (integrable_map_measure aestronglyMeasurable_id m1.aemeasurable).mpr hI
    rw [← l] at h4
    exact (integrable_map_measure aestronglyMeasurable_id m2.aemeasurable).mp h4
  · have h5 := integral_map m2.aemeasurable (μ := poissonSample (densLaw f) n)
      (f := id) aestronglyMeasurable_id
    have h6 := integral_map m1.aemeasurable (μ := poissonSample (densLaw φ) n')
      (f := id) aestronglyMeasurable_id
    rw [l] at h5
    exact h5.symm.trans h6

/-- The standard deviation from the fourth moment. -/
theorem sd_le_of_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {D : ℝ} (hX : MemLp X 2 P) (hI : Integrable (fun w => X w ^ 4) P) (hD : 0 ≤ D)
    (h : ∫ w, X w ^ 4 ∂P ≤ D^4) : √Var[X; P] ≤ D := by
  have h2 : MemLp (fun w => X w ^ 2) 2 P := by
    refine (memLp_two_iff_integrable_sq (hX.aestronglyMeasurable.pow 2)).mpr ?_
    exact hI.congr (ae_of_all _ fun w => by simp only [Pi.pow_apply]; ring)
  have h3 := sq_mean_le h2
  simp only [← pow_mul] at h3
  have h4 : (∫ w, X w ^ 2 ∂P)^2 ≤ (D^2)^2 := by
    rw [← pow_mul]; exact h3.trans h
  have h5 := (pow_le_pow_iff_left₀ (integral_nonneg fun w => sq_nonneg _) (sq_nonneg D)
    two_ne_zero).mp h4
  exact Real.sqrt_le_iff.mpr ⟨hD, (variance_le_expectation_sq hX.aestronglyMeasurable).trans h5⟩

/-- **The defects in a zone.** -/
theorem outer_sd {S κ Λ : ℝ} (hκ : 0 < κ) (hΛ : 1 ≤ Λ) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (g : ℝ → ℝ) (U : Set ℝ), Tame g S → KinkedAt g κ Λ U → ∀ (f : ℝ → ℝ) (n : ℕ) (t s c d : ℝ),
      H1Density f → Continuous f → Zoomed f g n N t s c d → ∀ x y₁ y₂ z ℓ T : ℝ,
      T = (N:ℝ)^(1/3:ℝ) → ℓ = Real.log N ^ 4 → c ≤ x → x ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ z → z ≤ d →
      1 ≤ T*(s*(z-x)) →
      (x = y₁ ∨ ℓ/T ≤ s*(y₁-x) ∧ Icc (t+s*y₁ - ℓ/T) (t+s*y₁) ⊆ U) →
      (y₂ = z ∨ ℓ/T ≤ s*(z-y₂) ∧ Icc (t+s*y₂) (t+s*y₂ + ℓ/T) ⊆ U) → ∀ win, IsWin win →
      √Var[gapDefect win f n x y₁ y₂ z; poissonSample (densLaw f) n] ≤
        K*(T^2*(s*(y₂-y₁)) + ℓ*T) := by
  obtain ⟨C, h⟩ := outer_defect (lo := 1/4) (hi := 7/4) (S := S) (by norm_num) (by norm_num) hκ hΛ
  refine ⟨max C 1, by positivity, ?_⟩
  filter_upwards [h] with N h g U hg hU f n t s c d hd hf hZ x y₁ y₂ z ℓ T hT hℓ hcx h1 h2 h3 hzd
    h4 hL hR win hw
  have := hd.prob
  have mono := (zoom_mono (t := t) hZ.pos).monotone
  have hs := hZ.pos
  obtain ⟨i1, i2⟩ := h g U hg.bounds hg.cont hg.h1 hU (t+s*x) (t+s*y₁) (t+s*y₂) (t+s*z) ℓ T hT hℓ
    (hZ.low'.trans (mono hcx)) (mono h2) ((mono hzd).trans hZ.high')
    (by rw [show t+s*z - (t+s*x) = s*(z-x) by ring]; exact h4)
    (hL.imp (fun e => by rw [e]) fun e => ⟨by linarith [e.1], e.2⟩)
    (hR.imp (fun e => by rw [e]) fun e => ⟨by linarith [e.1], e.2⟩) win hw
  obtain ⟨j1, j2⟩ := hZ.defect hd hg.h1 hg.cont hw hcx h1 h2 h3 hzd i1
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hℓ0 : 0 ≤ ℓ := by rw [hℓ]; positivity
  have hy : 0 ≤ y₂ - y₁ := by linarith
  refine sd_le_of_four (gapDefect_memLp hw hf hZ.size) j1 (by positivity) ?_
  rw [j2, mul_pow]
  refine i2.trans ?_
  rw [show t+s*y₂ - (t+s*y₁) = s*(y₂-y₁) by ring]
  have h5 : C ≤ (max C 1)^4 :=
    (le_max_left C 1).trans (le_self_pow₀ (le_max_right C 1) (by norm_num))
  gcongr

/-- **The variance of a side of a zone.** -/
theorem side_sd {S κ Λ : ℝ} (hκ : 0 < κ) (hΛ : 1 ≤ Λ) : ∃ b K : ℝ, 0 < b ∧ 0 ≤ K ∧
    ∀ᶠ N : ℕ in atTop, ∀ g : ℝ → ℝ, Tame g S → KinkedAt g κ Λ univ →
      ∀ (f : ℝ → ℝ) (n : ℕ) (t s c d : ℝ), H1Density f → Continuous f → Zoomed f g n N t s c d →
        c < d → b ≤ (N:ℝ)^(1/3:ℝ)*(s*(d-c)) → ∀ win, IsWin win →
          √Var[seg win f n c d; poissonSample (densLaw f) n] ≤ K*√(N*(s*(d-c))) := by
  obtain ⟨b, C, hb, hC, h⟩ := window_variance_unif (lo := 1/4) (hi := 7/4) (S := S)
    (by norm_num) (by norm_num) hκ hΛ
  refine ⟨b, √C, hb, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [h] with N h g hg hU f n t s c d hd hf hZ hcd hbN win hw
  have e1 : seg win f n c d = win f n c d := funext fun w => seg_pos hcd w
  have e2 : t+s*d - (t+s*c) = s*(d-c) := by ring
  have h1 := h g hg.bounds hg.cont hg.h1 hU (t+s*c) (t+s*d) hZ.low' hZ.high' (by rwa [e2]) win hw
  rw [e1, hZ.var hd hg.h1 hf hg.cont hw le_rfl hcd le_rfl, ← Real.sqrt_mul hC]
  refine Real.sqrt_le_sqrt (h1.trans (le_of_eq ?_))
  rw [e2]; ring

/-! ### The units -/

/-- The units of shell j for a sample of size n, where 2^j is at most n^{1/(4+2α)}. -/
theorem shell_units (hα : 0 < α) {v ϑ : ℝ} (hv : 0 < v) (hϑ : 0 < ϑ) {n j : ℕ} (hn : 4 ≤ n)
    (hj : (2:ℝ)^j ≤ (n:ℝ)^(1/(4+2*α))) {N : ℕ} (hN : N = shellM α j*n) {T q e : ℝ}
    (hT : T = (N:ℝ)^(1/3:ℝ)) (hq : q = v/shellM α j*(ϑ/2^j)) (he : e = 1/(12+6*α)) :
    n ≤ N ∧ Real.log N ^ 4 ≤ 16*Real.log n ^ 4 ∧ T ≤ 2*(n:ℝ)^(1/2-e) ∧
      v*ϑ/2*(n:ℝ)^e ≤ T*q ∧
      ((n:ℝ)^(1/(4+2*α)) < 2^(j+1) → T^2*q ≤ v*ϑ*2^(1+α/3)*(n:ℝ)^(1/2-e)) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have m0 := shellM_pos α j
  have m1 := shellM_low α j
  have m2 := shellM_high hα j
  have m1' : (1:ℝ) ≤ shellM α j := by exact_mod_cast m0
  have e0 : (2:ℝ)^(α*j) = ((2:ℝ)^j)^α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm α]
  rw [e0] at m1 m2
  have hNr : (N:ℝ) = shellM α j*n := by rw [hN]; push_cast; ring
  set M : ℝ := (shellM α j : ℝ)
  set B : ℝ := 2^j
  set γ := 1/(4+2*α)
  have hB : 1 ≤ B := one_le_pow₀ one_le_two
  have hB0 : 0 < B := by linarith
  have hM0 : 0 < M := by linarith
  have hBα : B^α ≤ (n:ℝ)^(γ*α) := by
    rw [Real.rpow_mul hn0.le]; exact Real.rpow_le_rpow hB0.le hj hα.le
  have c2 : (2:ℝ)^(1/3:ℝ) ≤ 2 := by
    calc (2:ℝ)^(1/3:ℝ) ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hT' : T = M^(1/3:ℝ)*(n:ℝ)^(1/3:ℝ) := by rw [hT, hNr, Real.mul_rpow hM0.le hn0.le]
  have hnN : n ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left n m0
  refine ⟨hnN, ?_, ?_, ?_, fun hj' => ?_⟩
  · have h1 : (n:ℝ)^(γ*α) ≤ (n:ℝ)^(1/2:ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      simp only [γ]; rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
    have h2 : 2*(n:ℝ)^(1/2:ℝ) ≤ n := by
      rw [← Real.sqrt_eq_rpow]
      have h3 : 2 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
      calc 2*√(n:ℝ) ≤ √n*√n := by gcongr
        _ = n := Real.mul_self_sqrt hn0.le
    have h4 : (N:ℝ) ≤ (n:ℝ)^2 := by
      rw [hNr, sq]; gcongr
      exact (m2.trans (by gcongr; exact hBα.trans h1)).trans h2
    have h5 : Real.log N ≤ 2*Real.log n := by
      have := Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) h4
      rwa [Real.log_pow] at this
    calc Real.log N ^ 4 ≤ (2*Real.log n)^4 := by
          gcongr
      _ = _ := by ring
  · have h1 : M^(1/3:ℝ) ≤ 2*(n:ℝ)^(γ*α*(1/3)) := by
      calc M^(1/3:ℝ) ≤ (2*(n:ℝ)^(γ*α))^(1/3:ℝ) :=
            Real.rpow_le_rpow hM0.le (m2.trans (by gcongr)) (by norm_num)
        _ = (2:ℝ)^(1/3:ℝ)*(n:ℝ)^(γ*α*(1/3)) := by
            rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul hn0.le]
        _ ≤ _ := by gcongr
    calc T ≤ 2*(n:ℝ)^(γ*α*(1/3))*(n:ℝ)^(1/3:ℝ) := by rw [hT']; gcongr
      _ = 2*(n:ℝ)^(γ*α*(1/3) + 1/3) := by rw [mul_assoc, ← Real.rpow_add hn0]
      _ ≤ _ := by
          have h2 : 1/(4+2*α)*α*(1/3) + 1/3 = 1/2 - 2*(1/(12+6*α)) := by field_simp; ring
          have h3 : 0 < 1/(12+6*α) := by positivity
          have h4 : γ*α*(1/3) + 1/3 ≤ 1/2 - e := by rw [he]; simp only [γ]; rw [h2]; linarith
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 h4) zero_le_two
  · -- T q = v ϑ n^{1/3} M^{-2/3} / B
    have h1 : T*q = v*ϑ*((n:ℝ)^(1/3:ℝ)*(M^(-(2/3):ℝ)*B⁻¹)) := by
      have : M^(1/3:ℝ) = M*M^(-(2/3):ℝ) := by
        rw [← Real.rpow_one_add' hM0.le (by norm_num)]; norm_num
      rw [hT', hq, this]; field_simp
    have h2 : 1/2*B^(-(α*(2/3))) ≤ M^(-(2/3):ℝ) := by
      have h3 : (2*B^α)^(-(2/3):ℝ) ≤ M^(-(2/3):ℝ) :=
        Real.rpow_le_rpow_of_nonpos hM0 m2 (by norm_num)
      refine le_trans ?_ h3
      rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul hB0.le,
        show α*(-(2/3)) = -(α*(2/3)) by ring]
      gcongr
      calc (1:ℝ)/2 = 2^(-1:ℝ) := by rw [Real.rpow_neg_one]; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have h4 : (n:ℝ)^(e - 1/3) ≤ B^(-(α*(2/3)))*B⁻¹ := by
      rw [← Real.rpow_neg_one B, ← Real.rpow_add hB0]
      calc (n:ℝ)^(e-1/3) = ((n:ℝ)^γ)^(-(α*(2/3)) + -1) := by
            rw [← Real.rpow_mul hn0.le]; congr 1
            rw [he]; simp only [γ]; field_simp; ring
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos hB0 hj (by linarith)
    rw [h1]
    calc v*ϑ/2*(n:ℝ)^e = v*ϑ*((n:ℝ)^(1/3:ℝ)*(1/2*(n:ℝ)^(e-1/3))) := by
          have : (n:ℝ)^e = (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(e-1/3) := by
            rw [← Real.rpow_add hn0]; congr 1; ring
          rw [this]; ring
      _ ≤ v*ϑ*((n:ℝ)^(1/3:ℝ)*(1/2*(B^(-(α*(2/3)))*B⁻¹))) := by gcongr
      _ = v*ϑ*((n:ℝ)^(1/3:ℝ)*(1/2*B^(-(α*(2/3)))*B⁻¹)) := by ring
      _ ≤ _ := by gcongr
  · have h1 : T^2*q = v*ϑ*((n:ℝ)^(2/3:ℝ)*(M^(-(1/3):ℝ)*B⁻¹)) := by
      have k1 : (M^(1/3:ℝ))^2 = M*M^(-(1/3):ℝ) := by
        rw [← Real.rpow_one_add' hM0.le (by norm_num), ← Real.rpow_natCast,
          ← Real.rpow_mul hM0.le]; norm_num
      have k2 : ((n:ℝ)^(1/3:ℝ))^2 = (n:ℝ)^(2/3:ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
      rw [hT', hq, mul_pow, k1, k2]; field_simp
    have h2 : M^(-(1/3):ℝ) ≤ B^(-(α*(1/3))) := by
      rw [show -(α*(1/3)) = α*(-(1/3)) by ring, Real.rpow_mul hB0.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) m1 (by norm_num)
    have hB2 : (n:ℝ)^γ/2 ≤ B := by
      rw [pow_succ] at hj'; linarith
    have h4 : B^(-(α*(1/3)))*B⁻¹ ≤ 2^(1+α/3)*(n:ℝ)^(1/2-e-2/3) := by
      rw [← Real.rpow_neg_one B, ← Real.rpow_add hB0]
      calc B^(-(α*(1/3)) + -1) ≤ ((n:ℝ)^γ/2)^(-(α*(1/3)) + -1) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hB2 (by linarith)
        _ = _ := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hn0.le, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
              mul_comm]
            congr 2
            · ring
            · rw [he]; simp only [γ]; field_simp; ring
    rw [h1]
    calc _ ≤ v*ϑ*((n:ℝ)^(2/3:ℝ)*(B^(-(α*(1/3)))*B⁻¹)) := by gcongr
      _ ≤ v*ϑ*((n:ℝ)^(2/3:ℝ)*(2^(1+α/3)*(n:ℝ)^(1/2-e-2/3))) := by gcongr
      _ = v*ϑ*2^(1+α/3)*((n:ℝ)^(2/3:ℝ)*(n:ℝ)^(1/2-e-2/3)) := by ring
      _ = _ := by rw [← Real.rpow_add hn0]; congr 2; ring

/-! ### One shell -/

/-- The left end of a zone that does not reach over 0. -/
theorem zl_cases {r : ℝ} (h : x₀ = 0 ∨ r ≤ x₀) (hr : 0 < r) :
    (x₀ = 0 ∧ zl x₀ r = 0 ∧ zl x₀ (r/2) = 0) ∨ (zl x₀ r = x₀ - r ∧ zl x₀ (r/2) = x₀ - r/2) := by
  rcases h with h | h
  · exact .inl ⟨h, max_eq_left (by linarith), max_eq_left (by linarith)⟩
  · exact .inr ⟨max_eq_right (by linarith), max_eq_right (by linarith)⟩

theorem zr_cases {r : ℝ} (h : x₀ = 1 ∨ r ≤ 1 - x₀) (hr : 0 < r) :
    (x₀ = 1 ∧ zr x₀ r = 1 ∧ zr x₀ (r/2) = 1) ∨ (zr x₀ r = x₀ + r ∧ zr x₀ (r/2) = x₀ + r/2) := by
  rcases h with h | h
  · exact .inl ⟨h, min_eq_left (by linarith), min_eq_left (by linarith)⟩
  · exact .inr ⟨min_eq_right (by linarith), min_eq_right (by linarith)⟩

theorem sd_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    √Var[fun _ : Ω => (0:ℝ); P] = 0 := by
  have h : Var[fun _ : Ω => (0:ℝ); P] = 0 := variance_zero P
  rw [h, Real.sqrt_zero]

/-- **One step from a zone to the next one.** The zone of radius ϑ_j is the next zone and two sides,
up to small defects. For the largest j the next zone is itself small. -/
theorem shell_bounds (hr : Regular f) (hx : CritAt f x₀ α) : ∃ ϑ₁ : ℝ, 0 < ϑ₁ ∧
    ∀ ϑ₀, 0 < ϑ₀ → ϑ₀ ≤ ϑ₁ → ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win →
      ∀ V : ℕ → ℝ, (∀ i, V i = √Var[seg win f n (zl x₀ (ϑ₀/2^i)) (zr x₀ (ϑ₀/2^i));
        poissonSample (densLaw f) n]) → ∀ j : ℕ, (2:ℝ)^j ≤ (n:ℝ)^(1/(4+2*α)) →
        V j ≤ B*√(ϑ₀/2^j*n) + V (j+1) + C*(Real.log n ^ 4*(n:ℝ)^(1/2-1/(12+6*α))) ∧
        ((n:ℝ)^(1/(4+2*α)) < 2^(j+1) →
          V j ≤ B*√(ϑ₀/2^j*n) + C*(Real.log n ^ 4*(n:ℝ)^(1/2-1/(12+6*α)))) := by
  obtain ⟨ϑ', hϑ', H⟩ := exists_shell_density hr hx
  obtain ⟨hx0, hα, -⟩ := hx
  have hv := hr.pos x₀ hx0
  have hd := hr.h1
  have hf := hr.cont
  have := hd.prob
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, 0 < a ∧ (x₀ = 0 ∨ a ≤ x₀) := by
    rcases hx0.1.eq_or_lt with h | h
    · exact ⟨1, one_pos, .inl h.symm⟩
    · exact ⟨x₀, h, .inr le_rfl⟩
  obtain ⟨a', hb, hb'⟩ : ∃ a : ℝ, 0 < a ∧ (x₀ = 1 ∨ a ≤ 1 - x₀) := by
    rcases hx0.2.eq_or_lt with h | h
    · exact ⟨1, one_pos, .inl h⟩
    · exact ⟨1 - x₀, by linarith, .inr le_rfl⟩
  refine ⟨min ϑ' (min a a'), by positivity, fun ϑ₀ hϑ hϑ1 => ?_⟩
  have ta : ϑ₀ ≤ a := hϑ1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have tb : ϑ₀ ≤ a' := hϑ1.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨S, κ, Λ, hκ, hΛ, H⟩ := H ϑ₀ hϑ (hϑ1.trans (min_le_left _ _))
  obtain ⟨K, hK, hout⟩ := outer_sd (S := S) hκ hΛ
  obtain ⟨b, K', hb0, hK', hside⟩ := side_sd (S := S) hκ hΛ
  obtain ⟨N₁, hout⟩ := eventually_atTop.mp hout
  obtain ⟨N₂, hside⟩ := eventually_atTop.mp hside
  set v := f x₀
  set e := 1/(12+6*α)
  have he : 0 < e := by positivity
  set c := v*ϑ₀/2
  have hc : 0 < c := by positivity
  set A := v*ϑ₀*2^(1+α/3)
  have hA : 0 < A := by positivity
  refine ⟨2*(K'*√v), K*(A+64), by positivity, by positivity, ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^e) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max 4 (max N₁ N₂)), hlog.eventually_ge_atTop 1,
    log_pow_le 4 he (show 0 < c/64 by positivity), hpow.eventually_ge_atTop (2*b/c)]
    with n hn hlog hL hb1 win hw V hV j hj
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn0 : 0 < n := by omega
  obtain ⟨⟨g, hg, hgK, hgZ⟩, HL, HR⟩ := H j
  obtain ⟨N, hN⟩ : ∃ N, N = shellM α j*n := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (N:ℝ)^(1/3:ℝ) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log N ^ 4 := ⟨_, rfl⟩
  have hgZ := hgZ n hn0
  have hM0 : (0:ℝ) < shellM α j := by exact_mod_cast shellM_pos α j
  have half : ϑ₀/2^(j+1) = ϑ₀/2^j/2 := by rw [pow_succ]; field_simp
  have quarter : ϑ₀/2^(j+2) = ϑ₀/2^j/4 := by rw [pow_add]; field_simp; norm_num
  obtain ⟨u1, u2, u3, u4, u5⟩ := shell_units hα hv hϑ hn4 hj hN hT rfl rfl
  have hNn : (N:ℝ)*(v/shellM α j) = v*n := by rw [hN]; push_cast; field_simp
  rw [hV j, hV (j+1)]
  simp only [half, quarter] at hgK hgZ HL HR ⊢
  rw [← hN] at hgZ
  have hr0 : 0 < ϑ₀/2^j := by positivity
  have hr1 : ϑ₀/2^j ≤ ϑ₀ := div_le_self hϑ.le (one_le_pow₀ one_le_two)
  set r := ϑ₀/2^j
  have hs : 0 < v/shellM α j := by positivity
  set s := v/shellM α j
  set L := Real.log n ^ 4
  have hL1 : 1 ≤ L := one_le_pow₀ hlog
  set E := (n:ℝ)^(1/2-e)
  have hE : 0 < E := by positivity
  have hN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans (hn.trans u1)
  have hN₂ : N₂ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans (hn.trans u1)
  have hT0 : 0 < T := by
    rw [hT]; exact Real.rpow_pos_of_pos (by exact_mod_cast hn0.trans_le u1) _
  have hℓ0 : 0 ≤ ℓ := by rw [hℓ]; positivity
  rw [← hℓ] at u2
  -- the size of the shell in units
  have q1 : 64*L ≤ T*(s*r) := by
    refine le_trans ?_ u4
    calc 64*L ≤ 64*(c/64*(n:ℝ)^e) := by gcongr
      _ = _ := by ring
  have q2 : 2*b ≤ T*(s*r) := by
    refine le_trans ?_ u4
    rw [div_le_iff₀ hc] at hb1
    exact hb1.trans (le_of_eq (mul_comm _ _))
  have q3 : ℓ/T ≤ s*r/4 := by rw [div_le_iff₀ hT0]; linarith
  have q4 : ℓ*T ≤ 32*(L*E) := by
    calc ℓ*T ≤ (16*L)*(2*E) := by gcongr
      _ = _ := by ring
  have q5 : 0 ≤ ℓ/T := by positivity
  have q6 : 0 < s*r := by positivity
  -- the ends
  have hl := zl_cases (ha'.imp_right fun h => (hr1.trans ta).trans h) hr0
  have hrr := zr_cases (hb'.imp_right fun h => (hr1.trans tb).trans h) hr0
  set l := zl x₀ r
  set l' := zl x₀ (r/2)
  set z := zr x₀ r
  set z' := zr x₀ (r/2)
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ : l ≤ l' ∧ l' ≤ z' ∧ z' ≤ z ∧ r/2 ≤ z' - l' ∧ z' - l' ≤ r ∧
      l < z := by
    rcases hl with ⟨h1, h2, h3⟩ | ⟨h2, h3⟩ <;> rcases hrr with ⟨h4, h5, h6⟩ | ⟨h5, h6⟩ <;>
      rw [h2, h3, h5, h6] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have far {y : ℝ} (h : s*(r/4) ≤ |y - 1/2|) : y ∈ {y | s*(r/4) ≤ |y - 1/2|} := h
  have big {d : ℝ} (hd : r/2 ≤ d) : 1 ≤ T*(s*d) := by
    have : T*(s*(r/2)) ≤ T*(s*d) := by gcongr
    linarith [show T*(s*(r/2)) = T*(s*r)/2 by ring]
  have zero (w : Batch) (u : ℝ) : seg win f n u u w = 0 := seg_self le_rfl w
  have cutL (h2 : l = x₀ - r) (h3 : l' = x₀ - r/2) : ℓ/T ≤ s*(l'-l) ∧
      ∀ y, (1/2 - s*x₀) + s*l' - ℓ/T ≤ y → y ≤ (1/2 - s*x₀) + s*l' + ℓ/T →
        y ∈ {y | s*(r/4) ≤ |y - 1/2|} := by
    have k1 : s*l' = s*x₀ - s*r/2 := by rw [h3]; ring
    refine ⟨by rw [h2, h3]; linarith [show s*(x₀ - r/2 - (x₀ - r)) = s*r/2 by ring],
      fun y _ h5 => far (le_abs'.mpr (.inl ?_))⟩
    linarith [show s*(r/4) = s*r/4 by ring]
  have cutR (h2 : z = x₀ + r) (h3 : z' = x₀ + r/2) : ℓ/T ≤ s*(z-z') ∧
      ∀ y, (1/2 - s*x₀) + s*z' - ℓ/T ≤ y → y ≤ (1/2 - s*x₀) + s*z' + ℓ/T →
        y ∈ {y | s*(r/4) ≤ |y - 1/2|} := by
    have k1 : s*z' = s*x₀ + s*r/2 := by rw [h3]; ring
    refine ⟨by rw [h2, h3]; linarith [show s*(x₀ + r - (x₀ + r/2)) = s*r/2 by ring],
      fun y h5 _ => far (le_abs'.mpr (.inr ?_))⟩
    linarith [show s*(r/4) = s*r/4 by ring]
  have gapL : ℓ/T ≤ s*(z-l') := q3.trans (by
    have : s*(r/4) ≤ s*(z-l') := by gcongr; linarith
    linarith [show s*(r/4) = s*r/4 by ring])
  have gapR : ℓ/T ≤ s*(z'-l') := q3.trans (by
    have : s*(r/4) ≤ s*(z'-l') := by gcongr; linarith
    linarith [show s*(r/4) = s*r/4 by ring])
  have out := hout N hN₁ g _ hg hgK f n _ s l z hd hf hgZ
  -- the defects
  have d1 : √Var[gapDefect win f n l l' l' z; poissonSample (densLaw f) n] ≤ K*(ℓ*T) := by
    rcases hl with ⟨-, h2, h3⟩ | ⟨h2, h3⟩
    · have e : gapDefect win f n l l' l' z = fun _ => 0 := by
        funext w; rw [gapDefect, h2.trans h3.symm, zero]; ring
      rw [e, sd_zero]; positivity
    · obtain ⟨k1, k2⟩ := cutL h2 h3
      refine (out l l' l' z ℓ T hT hℓ le_rfl o1 le_rfl (o2.trans o3) le_rfl (big (by linarith))
        (.inr ⟨k1, fun y hy => k2 y hy.1 (by linarith [hy.2])⟩)
        (.inr ⟨gapL, fun y hy => k2 y (by linarith [hy.1]) hy.2⟩) win hw).trans (le_of_eq ?_)
      ring
  have d2 : √Var[gapDefect win f n l' z' z' z; poissonSample (densLaw f) n] ≤ K*(ℓ*T) := by
    rcases hrr with ⟨-, h2, h3⟩ | ⟨h2, h3⟩
    · have e : gapDefect win f n l' z' z' z = fun _ => 0 := by
        funext w; rw [gapDefect, h2.trans h3.symm, zero]; ring
      rw [e, sd_zero]; positivity
    · obtain ⟨k1, k2⟩ := cutR h2 h3
      refine (out l' z' z' z ℓ T hT hℓ o1 o2 le_rfl o3 le_rfl (big (by linarith))
        (.inr ⟨gapR, fun y hy => k2 y hy.1 (by linarith [hy.2])⟩)
        (.inr ⟨k1, fun y hy => k2 y (by linarith [hy.1]) hy.2⟩) win hw).trans (le_of_eq ?_)
      ring
  have d3 : √Var[gapDefect win f n l l' z' z; poissonSample (densLaw f) n] ≤
      K*(T^2*(s*(z'-l')) + ℓ*T) := by
    refine out l l' z' z ℓ T hT hℓ le_rfl o1 o2 o3 le_rfl (big (by linarith)) ?_ ?_ win hw
    · rcases hl with ⟨-, h2, h3⟩ | ⟨h2, h3⟩
      · exact .inl (h2.trans h3.symm)
      · obtain ⟨k1, k2⟩ := cutL h2 h3
        exact .inr ⟨k1, fun y hy => k2 y hy.1 (by linarith [hy.2])⟩
    · rcases hrr with ⟨-, h2, h3⟩ | ⟨h2, h3⟩
      · exact .inl (h3.trans h2.symm)
      · obtain ⟨k1, k2⟩ := cutR h2 h3
        exact .inr ⟨k1, fun y hy => k2 y (by linarith [hy.1]) hy.2⟩
  -- the sides
  have size : √(N*(s*(r/2))) ≤ √v*√(r*n) := by
    rw [← Real.sqrt_mul hv.le]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (N:ℝ)*(s*(r/2)) = v*(r*n)/2 := by linear_combination r/2*hNn
    have h2 : 0 ≤ v*(r*n) := by positivity
    rw [h1]; linarith
  have s1 : √Var[seg win f n l l'; poissonSample (densLaw f) n] ≤ K'*√v*√(r*n) := by
    rcases hl with ⟨-, h2, h3⟩ | ⟨h2, h3⟩
    · have e : seg win f n l l' = fun _ => 0 := by
        funext w; rw [h2.trans h3.symm, zero]
      rw [e, sd_zero]; positivity
    · obtain ⟨g₁, k1, k2, k3⟩ := HL (by rw [h2, h3]; linarith)
      have k4 : l' - l = r/2 := by rw [h2, h3]; ring
      have k5 := hside N hN₂ g₁ k1 k2 f n _ s l l' hd hf (by rw [hN]; exact k3 n hn0) (by linarith)
        (by rw [k4, ← hT]; linarith [show T*(s*(r/2)) = T*(s*r)/2 by ring]) win hw
      rw [k4] at k5
      exact (k5.trans (mul_le_mul_of_nonneg_left size hK')).trans (le_of_eq (by ring))
  have s2 : √Var[seg win f n z' z; poissonSample (densLaw f) n] ≤ K'*√v*√(r*n) := by
    rcases hrr with ⟨-, h2, h3⟩ | ⟨h2, h3⟩
    · have e : seg win f n z' z = fun _ => 0 := by
        funext w; rw [h2.trans h3.symm, zero]
      rw [e, sd_zero]; positivity
    · obtain ⟨g₁, k1, k2, k3⟩ := HR (by rw [h2, h3]; linarith)
      have k4 : z - z' = r/2 := by rw [h2, h3]; ring
      have k5 := hside N hN₂ g₁ k1 k2 f n _ s z' z hd hf (by rw [hN]; exact k3 n hn0) (by linarith)
        (by rw [k4, ← hT]; linarith [show T*(s*(r/2)) = T*(s*r)/2 by ring]) win hw
      rw [k4] at k5
      exact (k5.trans (mul_le_mul_of_nonneg_left size hK')).trans (le_of_eq (by ring))
  have ms (u v : ℝ) := seg_memLp hw hf hn0 u v (densLaw f) n
  have mg (x y₁ y₂ z : ℝ) := gapDefect_memLp (x := x) (y₁ := y₁) (y₂ := y₂) (z := z) hw hf hn0
  have hLE : 0 ≤ L*E := by positivity
  constructor
  · have e : seg win f n l z = fun w => ((gapDefect win f n l l' l' z w +
        gapDefect win f n l' z' z' z w) + seg win f n l l' w + seg win f n z' z w) +
          seg win f n l' z' w := by
      funext w; simp only [gapDefect]; ring
    have g1 := sd_add (((mg l l' l' z).add (mg l' z' z' z)).add (ms l l')) (ms z' z)
    have g2 := sd_add ((mg l l' l' z).add (mg l' z' z' z)) (ms l l')
    have g3 := sd_add (mg l l' l' z) (mg l' z' z' z)
    have g4 := sd_add ((((mg l l' l' z).add (mg l' z' z' z)).add (ms l l')).add (ms z' z))
      (ms l' z')
    rw [e]
    refine g4.trans ?_
    have g5 : K*(ℓ*T) ≤ K*(32*(L*E)) := by gcongr
    have g6 : 0 ≤ K*A*(L*E) := by positivity
    have g7 := g1.trans (add_le_add_left (g2.trans (add_le_add_left g3 _)) _)
    refine (add_le_add_left g7 _).trans ?_
    linarith
  · intro hj'
    have e : seg win f n l z = fun w => (gapDefect win f n l l' z' z w + seg win f n l l' w) +
        seg win f n z' z w := by
      funext w; simp only [gapDefect]; ring
    have g1 := sd_add ((mg l l' z' z).add (ms l l')) (ms z' z)
    have g2 := sd_add (mg l l' z' z) (ms l l')
    rw [e]
    refine g1.trans ?_
    have g3 : T^2*(s*(z'-l')) ≤ A*(L*E) := by
      calc T^2*(s*(z'-l')) ≤ T^2*(s*r) := by gcongr
        _ ≤ A*E := u5 hj'
        _ ≤ A*(L*E) := by gcongr; exact le_mul_of_one_le_left hE.le hL1
    have g4 : K*(T^2*(s*(z'-l')) + ℓ*T) ≤ K*(A*(L*E) + 32*(L*E)) := by gcongr
    have g5 : 0 ≤ K*(L*E) := by positivity
    refine (add_le_add_left g2 _).trans ?_
    linarith

/-! ### All shells -/

/-- **The variance of the count near a critical point** (Lemma 7). The constant C serves all zones
of the radii ϑ₀/2^J. -/
theorem zone_variance (hr : Regular f) (hx : CritAt f x₀ α) :
    ∃ ϑ₁ : ℝ, 0 < ϑ₁ ∧ ∀ ϑ₀, 0 < ϑ₀ → ϑ₀ ≤ ϑ₁ → ∃ C : ℝ, ∀ J : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ win, IsWin win → Var[win f n (zl x₀ (ϑ₀/2^J)) (zr x₀ (ϑ₀/2^J));
        poissonSample (densLaw f) n] ≤ C*(ϑ₀/2^J)*n := by
  obtain ⟨ϑ₁, h1, H⟩ := shell_bounds hr hx
  obtain ⟨hx0, hα, -⟩ := hx
  refine ⟨ϑ₁, h1, fun ϑ₀ hϑ hϑ1 => ?_⟩
  obtain ⟨B, C, hB, hC, H⟩ := H ϑ₀ hϑ hϑ1
  refine ⟨(4*B+1)^2, fun J => ?_⟩
  set e := 1/(12+6*α)
  have he : 0 < e := by positivity
  set γ := 1/(4+2*α)
  have hγ : 0 < γ := by positivity
  have hγ1 : γ ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hρ : 0 < ϑ₀/2^J := by positivity
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  filter_upwards [H, hlog.eventually_ge_atTop 1, hpow.eventually_ge_atTop (2^J),
    log_pow_le 5 he (show 0 < √(ϑ₀/2^J)/(2*C+1) by positivity), eventually_gt_atTop 0]
    with n H hlog hJ hL hn win hw
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have H := H win hw _ fun _ => rfl
  set V : ℕ → ℝ := fun i => √Var[seg win f n (zl x₀ (ϑ₀/2^i)) (zr x₀ (ϑ₀/2^i));
    poissonSample (densLaw f) n]
  set E := C*(Real.log n ^ 4*(n:ℝ)^(1/2-e))
  have hE : 0 ≤ E := by positivity
  obtain ⟨m, m1, m2⟩ := exists_nat_pow_near (Real.one_le_rpow hn1 hγ.le) (one_lt_two (α := ℝ))
  have hJm : J ≤ m := by
    have : (2:ℝ)^J < 2^(m+1) := hJ.trans_lt m2
    have := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).mp this
    omega
  -- from the smallest zone to the zone J
  have key (k : ℕ) : ∀ j, j + k = m → V j ≤ 4*B*√(ϑ₀/2^j*n) + (k+1)*E := by
    induction k with
    | zero =>
      intro j hj
      obtain rfl : j = m := by omega
      have h2 := (H j m1).2 m2
      have h3 : 0 ≤ B*√(ϑ₀/2^j*n) := by positivity
      simp only [Nat.cast_zero, zero_add, one_mul]
      linarith
    | succ k ih =>
      intro j hj
      have h2 := (H j (le_trans (pow_le_pow_right₀ one_le_two (by omega)) m1)).1
      have h3 := ih (j+1) (by omega)
      have h4 : √(ϑ₀/2^(j+1)*n) ≤ 3/4*√(ϑ₀/2^j*n) := by
        have h5 : 0 ≤ ϑ₀/2^j*n := by positivity
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt h5, pow_succ]
        have : ϑ₀/(2^j*2)*n = ϑ₀/2^j*n/2 := by field_simp
        rw [this]; linarith
      have h6 : 4*B*√(ϑ₀/2^(j+1)*n) ≤ 4*B*(3/4*√(ϑ₀/2^j*n)) := by gcongr
      push_cast
      linarith
  have h2 := key (m-J) J (by omega)
  -- the number of steps
  have h3 : (m:ℝ) ≤ Real.log n := by
    have h4 := Real.log_le_log (by positivity) m1
    rw [Real.log_pow, Real.log_rpow hn0] at h4
    have h5 := Real.log_two_gt_d9
    have h6 : γ*Real.log n ≤ 1/4*Real.log n := by gcongr
    have h7 : (m:ℝ)*(1/4) ≤ m*Real.log 2 := by gcongr; linarith
    linarith
  have h4 : ((m-J:ℕ):ℝ) + 1 ≤ 2*Real.log n := by
    have : ((m-J:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m J
    linarith
  have h5 : (((m-J:ℕ):ℝ)+1)*E ≤ √(ϑ₀/2^J*n) := by
    have k1 : (n:ℝ)^(1/2-e) = √n*((n:ℝ)^e)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]; rfl
    have k2 : 0 < (n:ℝ)^e := by positivity
    calc (((m-J:ℕ):ℝ)+1)*E ≤ 2*Real.log n*E := by gcongr
      _ = 2*C*(Real.log n ^ 5)*(√n*((n:ℝ)^e)⁻¹) := by simp only [E]; rw [k1]; ring
      _ ≤ (2*C+1)*(√(ϑ₀/2^J)/(2*C+1)*(n:ℝ)^e)*(√n*((n:ℝ)^e)⁻¹) := by gcongr; linarith
      _ = √(ϑ₀/2^J)*√n := by field_simp
      _ = _ := (Real.sqrt_mul hρ.le _).symm
  have hlt : zl x₀ (ϑ₀/2^J) < zr x₀ (ϑ₀/2^J) :=
    max_lt (lt_min one_pos (by linarith [hx0.1])) (lt_min (by linarith [hx0.2]) (by linarith))
  have e1 : seg win f n (zl x₀ (ϑ₀/2^J)) (zr x₀ (ϑ₀/2^J)) =
      win f n (zl x₀ (ϑ₀/2^J)) (zr x₀ (ϑ₀/2^J)) := funext fun w => seg_pos hlt w
  have h6 : V J ≤ (4*B+1)*√(ϑ₀/2^J*n) := by linarith
  have h7 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h6 2
  rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (by positivity), e1] at h7
  exact h7.trans (le_of_eq (by ring))

end OracleCount.CLT
