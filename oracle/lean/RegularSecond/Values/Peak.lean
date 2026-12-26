module

public import RegularSecond.Values.PeakSums
public import RegularSecond.Values.Wave

/-! # The stage that makes $N^{1-δ}$ numbers of bins equally good

The slope Φ'' is added, with N = j^s and Φ as in `PeakSums`. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Values

variable {h k : ℝ → ℝ} {m n N j : ℕ} {A κ C : ℝ} {θ θ₁ θ₂ : ℝ → ℝ}

/-- The second derivative of Φ. -/
def peakSlope (κ : ℝ) (θ₂ : ℝ → ℝ) (j N : ℕ) (y : ℝ) : ℝ := κ * (j * N) ^ 2 * θ₂ (loc j N y)

/-- Integrals over the support. -/
theorem Dims.integral_le (H : Dims j N) {u : ℝ → ℝ} {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    (h0 : ∀ x, 2 < |loc j N x| → u x = 0) : ∫ x in Ioc (0:ℝ) 1, |u x| ≤ B * (4 / (j * N)) := by
  obtain ⟨p1, p2, p3⟩ := H.pos
  have hp : (0:ℝ) < j * N := by positivity
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set S := Icc (((j:ℝ) ^ 2 - 2) / (j * N)) (((j:ℝ) ^ 2 + 2) / (j * N))
  have hv : volume.real S = 4 / (j * N) := by
    rw [Real.volume_real_Icc_of_le (by gcongr; linarith)]; ring
  have i1 : Integrable (S.indicator fun _ => B) :=
    (integrableOn_const (by simp [S])).integrable_indicator measurableSet_Icc
  have h1 (x : ℝ) : |u x| ≤ S.indicator (fun _ => B) x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]; exact hB x
    · rw [indicator_of_notMem hx, h0 x, abs_zero]
      by_contra hc
      obtain ⟨c1, c2⟩ := abs_le.mp (not_lt.mp hc)
      rw [loc] at c1 c2
      exact hx ⟨by rw [div_le_iff₀ hp]; linarith, by rw [le_div_iff₀ hp]; linarith⟩
  calc _ ≤ ∫ x in Ioc (0:ℝ) 1, S.indicator (fun _ => B) x :=
        integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) i1.integrableOn (.of_forall h1)
    _ ≤ ∫ x, S.indicator (fun _ => B) x :=
        setIntegral_le_integral i1 (.of_forall fun _ => indicator_nonneg (fun _ _ => B0) _)
    _ = _ := by rw [integral_indicator measurableSet_Icc, setIntegral_const, hv, smul_eq_mul]; ring

/-- A crude bound for the product with a density. -/
theorem cross_le (H : Good h) : ∃ B : ℝ, 0 < B ∧ ∀ (ρ : ℝ → ℝ) (m : ℕ), Continuous ρ → 0 < m →
    |cross (dens h) ρ m| ≤ B / m * ∫ x in Ioc (0:ℝ) 1, |ρ x| := by
  obtain ⟨L, hL0, hL⟩ := H.lip
  refine ⟨|h 0| + 2 * L + 1, by positivity, fun ρ m hρ hm => ?_⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have cD : ContinuousOn (dens h) (Icc 0 1) := H.unitH1.continuousOn
  have ia : IntegrableOn (fun x => |ρ x|) (Ioc 0 1) :=
    (hρ.abs.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  rw [cross, ← sum_ucell hm ia, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  have hS := ucell_subset hm hi'
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on ?_
    ((ia.mono_set hS).const_mul _) (measurableSet_ucell m i) fun x hx => ?_)
  · exact ((((cD.sub continuousOn_const).mul hρ.continuousOn).abs).integrableOn_Icc).mono_set
      (hS.trans Ioc_subset_Icc_self)
  · rw [abs_mul]
    gcongr
    have k1 := near_line H hL0 hL hm hi' hx
    set c := ((i:ℝ) + 1 / 2) / m with hc
    obtain ⟨x1, x2⟩ := (mem_ucell m i x).mp hx
    have k2 : |x - c| ≤ 1 / m := by
      have e1 : c = i / m + 1 / 2 * (1 / m) := by rw [hc]; ring
      have e2 : ((i:ℝ) + 1) / m = i / m + 1 / m := by ring
      have : 0 < 1 / (m:ℝ) := by positivity
      rw [abs_le]; constructor <;> linarith
    have k3 : |h c| ≤ |h 0| + L := by
      have a1 := hL c 0
      have a2 : |c - 0| ≤ 1 := by
        rw [sub_zero, hc, abs_of_pos (by positivity), div_le_one hm']
        have : (i:ℝ) + 1 ≤ m := by exact_mod_cast hi'
        linarith
      have a3 := abs_sub_abs_le_abs_sub (h c) (h 0)
      nlinarith
    have k4 : L / (m:ℝ) ^ 2 ≤ L / m := by gcongr; nlinarith
    calc _ ≤ |dens h x - m * pr (dens h) m i - h c * (x - c)| + |h c * (x - c)| := by
          have := abs_add_le (dens h x - m * pr (dens h) m i - h c * (x - c)) (h c * (x - c))
          rwa [sub_add_cancel] at this
      _ ≤ L / m + (|h 0| + L) * (1 / m) := by rw [abs_mul]; gcongr; exact k1.trans k4
      _ = (|h 0| + 2 * L) / m := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hm'.le

/-- The increment is admissible. -/
theorem Dims.peak_facts (H : Dims j N) (hA : 0 < A) (hC : 0 < C) (hκ0 : 0 < κ)
    (hκ : κ ^ 2 = A / (24 * N ^ 3 * j ^ 4)) (hd : ∀ w, HasDerivAt θ (θ₁ w) w)
    (hd1 : ∀ w, HasDerivAt θ₁ (θ₂ w) w) (hL : ∀ x y, |θ₂ x - θ₂ y| ≤ C * |x - y|)
    (b1 : ∀ w, |θ₁ w| ≤ C) (b2 : ∀ w, |θ₂ w| ≤ C) (hθ : ∀ w, 2 ≤ |w| → θ w = 0)
    (z : ∀ w, 2 < |w| → θ₁ w = 0 ∧ θ₂ w = 0) :
    (∃ L, 0 ≤ L ∧ ∀ x y, |peakSlope κ θ₂ j N x - peakSlope κ θ₂ j N y| ≤ L * |x - y|) ∧
    prim (peakSlope κ θ₂ j N) = peak κ θ₁ j N ∧ Continuous (peak κ θ₁ j N) ∧
    ∫ x in (0:ℝ)..1, prim (peakSlope κ θ₂ j N) x = 0 ∧
    ∫ x in Ioc (0:ℝ) 1, peakSlope κ θ₂ j N x ^ 2 ≤ A * C ^ 2 / j ∧
    ∫ x in Ioc (0:ℝ) 1, |peak κ θ₁ j N x| ≤ 4 * κ * C := by
  obtain ⟨p1, p2, p3⟩ := H.pos
  have l1 : ∃ L, 0 ≤ L ∧ ∀ x y, |peakSlope κ θ₂ j N x - peakSlope κ θ₂ j N y| ≤ L * |x - y| := by
    refine ⟨κ * (j * N) ^ 2 * (C * (j * N)), by positivity, fun x y => ?_⟩
    rw [peakSlope, peakSlope, ← mul_sub, abs_mul, abs_of_pos (by positivity), mul_assoc (κ * _)]
    gcongr
    refine (hL _ _).trans (le_of_eq ?_)
    rw [show loc j N x - loc j N y = j * N * (x - y) by rw [loc, loc]; ring, abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < j * N)]
    ring
  have cs := continuous_of_lip l1
  have c1 : Continuous θ₁ := continuous_iff_continuousAt.mpr fun w => (hd1 w).continuousAt
  have cp : Continuous (peak κ θ₁ j N) := by unfold peak loc; fun_prop
  have z0 : θ₁ (loc j N 0) = 0 := by
    refine (z _ ?_).1
    rw [loc, mul_zero, zero_sub, abs_neg, abs_of_pos (by positivity)]; nlinarith
  have e : prim (peakSlope κ θ₂ j N) = peak κ θ₁ j N := by
    ext x
    have hd2 (y : ℝ) : HasDerivAt (peak κ θ₁ j N) (peakSlope κ θ₂ j N y) y :=
      (((hd1 _).comp y (hasDerivAt_loc j N y)).const_mul (κ * (j * N))).congr_deriv
        (by rw [peakSlope]; ring)
    rw [prim, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd2 y)
      (cs.intervalIntegrable _ _), peak, peak, z0]
    ring
  refine ⟨l1, e, cp, ?_, ?_, ?_⟩
  · obtain ⟨e0, e1⟩ := H.ends hθ
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_scaled hd κ j N y)
      (cp.intervalIntegrable _ _), e0, e1]
    ring
  · have := H.integral_le (u := fun x => peakSlope κ θ₂ j N x ^ 2) (B := (κ * (j * N) ^ 2 * C) ^ 2)
      (fun x => by
        rw [abs_pow, peakSlope, abs_mul, abs_of_pos (by positivity : 0 < κ * (j * N : ℝ) ^ 2)]
        gcongr; exact b2 _)
      fun x hx => by rw [peakSlope, (z _ hx).2]; norm_num
    simp only [abs_of_nonneg (sq_nonneg (peakSlope κ θ₂ j N _))] at this
    refine this.trans ?_
    calc _ = κ ^ 2 * (j * N) ^ 4 * C ^ 2 * (4 / (j * N)) := by ring
      _ = 1 / 6 * (A * C ^ 2 / j) := by rw [hκ]; field_simp; norm_num
      _ ≤ _ := by
        have : 0 ≤ A * C ^ 2 / j := by positivity
        linarith
  · refine (H.integral_le (B := κ * (j * N) * C) (fun x => ?_) fun x hx => ?_).trans (le_of_eq ?_)
    · rw [peak, abs_mul, abs_of_pos (by positivity : 0 < κ * (j * N : ℝ))]
      gcongr; exact b1 _
    · rw [peak, (z _ hx).1, mul_zero]
    · field_simp

theorem high_stage (H : Good h) {δ : ℝ} (hδ : 0 < δ) : ∃ (k : ℝ → ℝ) (N n : ℕ), Stage h k δ N n ∧
    (Adm (fun t => h t + k t) → High (fun t => h t + k t) δ N n) := by
  obtain ⟨C₀, hC₀, hB⟩ := rough_base H
  obtain ⟨B, hBp, hX⟩ := cross_le H
  obtain ⟨C, hC, hlens⟩ := exists_lens
  have hA := H.energy
  set A := slopeEnergy h
  set s := ⌈2 / δ⌉₊ + 3 with hs
  -- a large j
  have ev : ∀ᶠ j : ℕ in atTop, ((C₀ + 10 * B * A * C + 10 * B * C) / δ) ^ 2 ≤ log j ∧
      6 + 1 / δ + A / δ + A * C ^ 2 / δ ^ 2 ≤ j :=
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop _)
  obtain ⟨j, e1, e2⟩ := ev.exists
  have q1 : 0 < 1 / δ := by positivity
  have q2 : 0 < A / δ := by positivity
  have q3 : 0 < A * C ^ 2 / δ ^ 2 := by positivity
  have hj6 : 6 ≤ j := by exact_mod_cast (by linarith : (6:ℝ) ≤ j)
  have hj1 : (1:ℝ) ≤ j := by linarith
  set N := j ^ s with hN
  have H1 : Dims j N := ⟨hj6, Nat.pow_le_pow_right (by omega) (by omega)⟩
  obtain ⟨p1, p2, p3⟩ := H1.pos
  have hNR : (N:ℝ) = (j:ℝ) ^ s := by rw [hN]; push_cast; rfl
  have hjN : (j:ℝ) ≤ N := by rw [hNR]; exact le_self_pow₀ hj1 (by omega)
  have hN0 : 0 < N := by exact_mod_cast p2
  set κ := √(A / (24 * N ^ 3 * j ^ 4)) with hκd
  have hκ0 : 0 < κ := Real.sqrt_pos.mpr (by positivity)
  have hκ : κ ^ 2 = A / (24 * N ^ 3 * j ^ 4) := Real.sq_sqrt (by positivity)
  obtain ⟨θ, θ₁, θ₂, d1, d2, lp, b1, b2, z0, z, le2, eq1⟩ := hlens (1 / (j:ℝ) ^ 2)
    ⟨by positivity, by gcongr; nlinarith⟩
  have c1 : Continuous θ₁ := continuous_iff_continuousAt.mpr fun w => (d2 w).continuousAt
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := H1.peak_facts hA hC hκ0 hκ d1 d2 lp b1 b2 z0 z
  set k := peakSlope κ θ₂ j N
  refine ⟨k, N, size A N, ⟨f1, f5.trans ?_, f4, by linarith, Nat.ceil_pos.mpr (by positivity), ?_⟩,
    fun H2 => ?_⟩
  · have : A * C ^ 2 / δ ^ 2 ≤ j := by linarith
    rw [div_le_iff₀ (by positivity)] at this ⊢
    linarith
  · refine (size_near hA hN0).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : A / δ ≤ N := by linarith
    rw [div_le_iff₀ hδ] at this
    nlinarith
  -- all errors
  have hkc := continuous_of_lip f1
  set K := ∫ x in Ioc (0:ℝ) 1, prim k x ^ 2
  have err (m : ℕ) (hw : Win N m) : |rough (fun t => h t + k t) (size A N) m -
      (lead A N m - proj (peak κ θ₁ j N) m + K)| ≤ δ * scale N := by
    have hm' : (0:ℝ) < m := by exact_mod_cast hw.1
    have t1 := hB N m hN0 hw
    have t2 := hX (prim k) m (by rw [f2]; exact f3) hw.1
    have t3 : |cross (dens h) (prim k) m| ≤ 5 * B * (A + 1) * C * (√N / N ^ 3) := by
      refine t2.trans ?_
      rw [f2]
      have a1 : κ ≤ (A + 1) * (√N / N ^ 2) := by
        have hr : 0 ≤ √(N:ℝ) / N ^ 2 := by positivity
        apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, div_pow, Real.sq_sqrt p2.le]
        calc _ ≤ A / (1 * N ^ 3 * 1) := by
              gcongr
              · norm_num
              · exact one_le_pow₀ hj1
          _ = A * (N / (N ^ 2) ^ 2) := by field_simp
          _ ≤ _ := by gcongr; nlinarith
      calc _ ≤ B / (9 / 10 * N) * (4 * ((A + 1) * (√N / N ^ 2)) * C) := by
            gcongr
            · exact hw.bounds.1
            · exact f6.trans (by gcongr)
        _ = 40 / 9 * (B * (A + 1) * C * (√N / N ^ 3)) := by field_simp; ring
        _ ≤ 5 * (B * (A + 1) * C * (√N / N ^ 3)) := by gcongr; norm_num
        _ = _ := by ring
    have t4 : (C₀ + 10 * B * A * C + 10 * B * C) * (√N / N ^ 3) ≤ δ * scale N := by
      have hl : log (j:ℝ) ≤ log N := log_le_log p1 hjN
      have := Real.le_sqrt_of_sq_le (e1.trans hl)
      rw [div_le_iff₀ hδ] at this
      rw [scale, Real.sqrt_mul p2.le]
      calc _ ≤ √(log N) * δ * (√N / N ^ 3) := by gcongr
        _ = _ := by ring
    rw [rough_add H hkc H2 hw.1]
    have e : rough h (size A N) m + (K - proj (prim k) m) + 2 * cross (dens h) (prim k) m -
        (lead A N m - proj (peak κ θ₁ j N) m + K) =
        (rough h (size A N) m - lead A N m) + 2 * cross (dens h) (prim k) m := by rw [f2]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    refine le_trans ?_ t4
    linarith
  refine ⟨level A j N + K, fun m hw => ?_, (Finset.range (j ^ (s - 2) + 1)).image fun r => N + r, ?_,
    fun m hm => ?_⟩
  · have a1 := (abs_le.mp (err m hw)).1
    have a2 := H1.proj_le hA hκ hw d1 c1 z0 le2
    linarith
  · rw [Finset.card_image_of_injective _ (add_right_injective N), Finset.card_range]
    have a1 : (N:ℝ) ^ (1 - δ) ≤ (j:ℝ) ^ (s - 2) := by
      rw [hNR, ← rpow_natCast, ← rpow_mul p1.le, ← rpow_natCast]
      refine rpow_le_rpow_of_exponent_le hj1 ?_
      have a2 : 2 / δ ≤ s := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
      rw [div_le_iff₀ hδ] at a2
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    refine a1.trans ?_
    push_cast; linarith
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
    have hr' : r ≤ j ^ (s - 2) := by have := Finset.mem_range.mp hr; omega
    have a1 : j ^ 2 * r ≤ N := by
      calc _ ≤ j ^ 2 * j ^ (s - 2) := Nat.mul_le_mul_left _ hr'
        _ = N := by rw [← pow_add, hN]; congr 1; omega
    have hw : Win N (N + r) := by
      refine ⟨by omega, ?_⟩
      push_cast
      rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
      have : 10 * r ≤ j ^ 2 * r := Nat.mul_le_mul_right _ (by nlinarith)
      exact_mod_cast this.trans a1
    refine ⟨hw, ?_⟩
    have a2 := H1.proj_eq hA hκ hw d1 c1 z0 eq1 (by omega) (by rwa [Nat.add_sub_cancel_left])
    have a3 := (abs_le.mp (err _ hw)).2
    linarith

end OracleCount.RegularSecond.Values
