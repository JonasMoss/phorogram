module

public import SquareRisk.Pilot.Est
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The first estimate for densities without a bound

`squarePilot`: one estimate has a mean squared error o(n^(-2/3)) for every density with an
integrable fourth power and the property `Cheap`. -/

open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk
namespace Pilot
open JumpRisk GeneralPilot
variable {f : ℝ → ℝ} {m : ℕ}

/-- The mass of f above a level. -/
theorem over_le (h : QDens f) {δ t : ℝ} (hδ : 0 < δ)
    (hi : Integrable (fun x => f x ^ (4+δ)) unitVol) (ht : 0 < t) :
    ∫ x in (0:ℝ)..1, over f t x ≤ t ^ (-(3+δ)) * ∫ x, f x ^ (4+δ) ∂unitVol := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (hi.const_mul _) (ae_of_all _ fun x => ?_)
  · have := h.nonneg x
    simp only [over, Pi.zero_apply]; split_ifs <;> first | exact this | exact le_rfl
  · have h0 := h.nonneg x
    simp only [over]
    split_ifs with c
    · have := high_le (f := f) (δ := δ) (r := 1) (by norm_num) (by linarith) ht x c
      rwa [Real.rpow_one, show -(4 + δ - 1) = -(3+δ) by ring] at this
    · positivity

/-- The number of candidates. -/
def size (m : ℕ) : ℕ := Nat.log 2 m + 1

theorem size_lim : Tendsto size atTop atTop := tendsto_atTop.mpr fun b => by
  filter_upwards [eventually_ge_atTop (2 ^ b)] with m hm
  exact (Nat.le_log_of_pow_le one_lt_two hm).trans (Nat.le_succ _)

theorem size_le (hm : 2 ≤ m) : (size m : ℝ) ≤ 4 * Real.log m := by
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (Nat.log 2 m : ℝ) ≤ Real.log m / Real.log 2 := by
    have := Real.natLog_le_logb m 2
    simpa [Real.logb] using this
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_le_log two_pos h2
  have h5 : Real.log m / Real.log 2 ≤ 2 * Real.log m := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  rw [size]; push_cast; linarith

/-- Powers of the number of candidates are small. -/
theorem size_pow {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    Tendsto (fun m : ℕ => (size m : ℝ) ^ r * (m:ℝ) ^ (-s)) atTop (𝓝 0) := by
  have h1 := ((isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul ((4:ℝ) ^ r)
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ h1
  filter_upwards [eventually_ge_atTop 2] with m hm
  have h2 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have h3 := Real.rpow_le_rpow (by positivity) (size_le hm) hr
  rw [Real.mul_rpow (by norm_num) (Real.log_nonneg h2)] at h3
  simp only [Function.comp_apply]
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← mul_div_assoc]
  gcongr

/-- **The price of the choice** is o(m^(-2/3)). -/
theorem choice_small {δ A : ℝ} (hδ : 0 < δ) : Tendsto (fun m : ℕ => (m:ℝ) ^ (2/3:ℝ) *
    (8 * (cap m / size m ^ 2) * size m / m + cap m ^ 2 * ((cap m / size m ^ 2) ^ (-(3+δ)) * A) /
      (2 * (cap m / size m ^ 2)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => 8 * (size m : ℝ)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp size_lim)).const_mul
      (8:ℝ)
    simpa using this
  have h2 := (size_pow (r := 2 * (4+δ)) (s := δ/3) (by positivity) (by positivity)).const_mul (A/2)
  rw [mul_zero] at h2
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hs : (0:ℝ) < size m := by unfold size; positivity
  have hc : 0 < cap m := by unfold cap; positivity
  have e1 : (m:ℝ) ^ (2/3:ℝ) = cap m ^ 2 := by
    rw [cap, ← Real.rpow_natCast, ← Real.rpow_mul hm'.le]; norm_num
  have e2 : (m:ℝ) = cap m ^ 3 := by
    rw [cap, ← Real.rpow_natCast, ← Real.rpow_mul hm'.le]; norm_num
  have e3 : (m:ℝ) ^ (-(δ/3)) = cap m ^ (-δ) := by
    rw [cap, ← Real.rpow_mul hm'.le]; congr 1; ring
  have e4 : (cap m / size m ^ 2) ^ (-(3+δ)) =
      (size m : ℝ) ^ (2 * (4+δ)) * cap m ^ (-δ) / (size m ^ 2 * cap m ^ 3) := by
    have a1 : ((size m : ℝ) ^ 2) ^ (-(3+δ)) = (size m : ℝ) ^ (2 * -(3+δ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
    have a2 : (size m : ℝ) ^ (2 * (4+δ)) = (size m : ℝ) ^ (2 * (3+δ)) * size m ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hs]; congr 1; push_cast; ring
    have a3 : cap m ^ (-δ) = cap m ^ (-(3+δ)) * cap m ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hc]; congr 1; push_cast; ring
    rw [Real.div_rpow hc.le (by positivity), a1, a2, a3, mul_neg, Real.rpow_neg hs.le]
    field_simp
  rw [e1, e3, e4]
  rw [show ∀ y : ℝ, y / (m:ℝ) = y / cap m ^ 3 from fun y => by rw [← e2]]
  field_simp
  try ring

/-- **The rate of the estimate** from two samples. -/
theorem est_rate (h : QDens f) (hc : Cheap f) : Tendsto (fun m : ℕ => (m:ℝ) ^ (2/3:ℝ) *
    ∫ p, sqDist (est m p) f ∂(Measure.pi fun _ : Fin m => densLaw f).prod
      (Measure.pi fun _ : Fin m => densLaw f)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hl⟩ := lines_rate h hc
  obtain ⟨δ, hδ, hi⟩ := hc.moment
  have h0 : ∀ m : ℕ, 0 ≤ (m:ℝ) ^ (2/3:ℝ) * ∫ p, sqDist (est m p) f
      ∂(Measure.pi fun _ : Fin m => densLaw f).prod (Measure.pi fun _ : Fin m => densLaw f) :=
    fun m => mul_nonneg (by positivity) (integral_nonneg fun _ => sqDist_nonneg _ _)
  set I := ∫ x, f x ^ (4+δ) ∂unitVol
  have hI : 0 ≤ I := integral_nonneg fun x => Real.rpow_nonneg (h.nonneg x) _
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, 20000 ≤ k ∧ 3 * (C / k) ≤ ε / 8 := by
    obtain ⟨k, hk⟩ := exists_nat_ge (24 * C / ε + 20000)
    have h1 : 0 ≤ 24 * C / ε := by positivity
    have hk0 : (20000:ℝ) ≤ k := by linarith
    refine ⟨k, by exact_mod_cast hk0, ?_⟩
    have h2 : 24 * C / ε ≤ k := by linarith
    rw [div_le_iff₀ hε] at h2
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; linarith
  have t1 := ((tl_small h hc).const_mul 3).eventually (ge_mem_nhds
    (by rw [mul_zero]; positivity : 3 * 0 < ε / 8))
  have t2 := (choice_small (A := I + 1) hδ).eventually (ge_mem_nhds
    (by positivity : 0 < ε / 8))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hl k hk1 (ε/24) (by positivity)).and (t1.and (t2.and
    ((size_lim.eventually_ge_atTop k).and (eventually_gt_atTop 0)))))
  refine ⟨N, fun m hmN => ?_⟩
  obtain ⟨a1, a2, a3, a4, hm⟩ := hN m hmN.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 m)]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ht : 0 < cap m / size m ^ 2 := by
    have : 0 < cap m := by unfold cap; positivity
    have : (0:ℝ) < size m := by unfold size; positivity
    positivity
  have hp : 0 < (cap m / size m ^ 2) ^ (-(3+δ)) := by positivity
  have h1 := est_risk h hm hk1 a4 ht (μ := (cap m / size m ^ 2) ^ (-(3+δ)) * (I + 1))
    (by positivity) ((over_le h hδ hi ht).trans (by gcongr; linarith))
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (m:ℝ) ^ (2/3:ℝ))
  change (m:ℝ) ^ (2/3:ℝ) * (8 * (cap m / size m ^ 2) * (size m : ℕ) / m + _) ≤ _ at a3
  change 3 * ((m:ℝ) ^ (2/3:ℝ) * tl f (cap m) 0 1) ≤ _ at a2
  change _ ≤ (m:ℝ) ^ (2/3:ℝ) * (_ + _ + (8 * (cap m / size m ^ 2) * (size m : ℕ) / m + _)) at h2
  rw [mul_add, mul_add] at h2
  linarith

theorem first_risk (h : QDens f) (hc : Cheap f) : PilotRisk f first := by
  have := h.law
  have hp := fun n => halves_law (P := densLaw f) n
  have hr : ∀ n, ∫ X, sqDist (first n X) f ∂GeneralPilot.sampleLaw f n =
      ∫ p, sqDist (est (n/2) p) f ∂(Measure.pi fun _ : Fin (n/2) => densLaw f).prod
        (Measure.pi fun _ : Fin (n/2) => densLaw f) := fun n => by
    have h1 := est_loss_int (m := n/2) h ((Measure.pi fun _ : Fin (n/2) => densLaw f).prod
      (Measure.pi fun _ : Fin (n/2) => densLaw f))
    rw [← (hp n).map_eq] at h1 ⊢
    exact (integral_map (hp n).aemeasurable h1.aestronglyMeasurable).symm
  refine ⟨first_l2, Eventually.of_forall fun n =>
    (hp n).integrable_comp_of_integrable (est_loss_int h _), ?_⟩
  have h3 : Tendsto (fun n : ℕ => n / 2) atTop atTop := Nat.tendsto_div_const_atTop two_ne_zero
  have h4 := ((est_rate h hc).comp h3).const_mul 4
  rw [mul_zero] at h4
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity)
    (integral_nonneg fun _ => sqDist_nonneg _ _)) ?_ h4
  filter_upwards [h3.eventually (eventually_gt_atTop 0)] with n h2
  rw [hr, Function.comp_apply, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sqDist_nonneg _ _)
  have e4 : (4:ℝ) = 8 ^ (2/3:ℝ) := by
    rw [show (8:ℝ) = 2 ^ (3:ℝ) by norm_num, ← Real.rpow_mul two_pos.le]; norm_num
  rw [e4, ← Real.mul_rpow (by norm_num) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  exact_mod_cast (by omega : n ≤ 8 * (n/2))

end Pilot

/-- **One estimate beats the rate n^(-2/3)** for every density with an integrable fourth power and
the property `Cheap`. The estimate knows neither the density nor any bound on it. -/
theorem squarePilot : SquarePilot :=
  ⟨Pilot.first, Pilot.first_l2, fun _ h hc => Pilot.first_risk h hc⟩

end OracleCount.SquareRisk
