module

public import Budget.PriceLimit
import Mathlib.Tactic

/-! # The function G*

G* is nonnegative, monotone, concave and continuous on [0,∞) (`priceG_mono`, `priceG_concave`,
`priceG_cont`). It is at most of order 1 + t^(2/3), so G*(t) - l t has a maximizer
(`priceG_max`), and `budgetG` is its value there (`budgetG_eq`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {t l x : ℝ}

/-- The slope of the extended density. -/
abbrev slopeOf (f : ℝ → ℝ) : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator (deriv f)

theorem priceG_unit (f : ℝ → ℝ) (t : ℝ) :
    priceG f t = ∫ x, priceD (ext f) (slopeOf f) t x ∂unitVol := by
  rw [← priceG_ext, unit_integral]

/-! ### One point x -/

theorem priceD_mono (hD : Dens f g) (x : ℝ) : MonotoneOn (fun t => priceD f g t x) (Ici 0) := by
  intro s hs t ht h
  have hb := hD.nonneg x
  refine mul_le_mul_of_nonneg_left (priceP_mono (div_nonneg hs hb) (div_nonneg ht hb)
    (div_le_div_of_nonneg_right h hb)) (Real.rpow_nonneg (mul_nonneg hb (abs_nonneg _)) _)

theorem priceD_concave (hD : Dens f g) (x : ℝ) :
    ConcaveOn ℝ (Ici 0) (fun t => priceD f g t x) := by
  refine ⟨convex_Ici 0, fun s hs t ht p q hp hq h => ?_⟩
  have hb := hD.nonneg x
  have hw : 0 ≤ (f x * |g x|)^(2/3:ℝ) := Real.rpow_nonneg (mul_nonneg hb (abs_nonneg _)) _
  have h1 := priceP_concave.2 (div_nonneg hs hb : (0:ℝ) ≤ s / f x)
    (div_nonneg ht hb : (0:ℝ) ≤ t / f x) hp hq h
  have h2 := mul_le_mul_of_nonneg_left h1 hw
  simp only [smul_eq_mul] at h2 ⊢
  rw [show p * (s / f x) + q * (t / f x) = (p*s + q*t) / f x by ring] at h2
  simp only [priceD]
  linarith

theorem priceD_cont (hD : Dens f g) (x : ℝ) : ContinuousOn (fun t => priceD f g t x) (Ici 0) :=
  continuousOn_const.mul (priceP_cont.comp (continuousOn_id.div_const _)
    fun _ ht => div_nonneg ht (hD.nonneg x))

/-! ### The integral -/

theorem priceG_nonneg (h : H1Density f) (ht : 0 ≤ t) : 0 ≤ priceG f t := by
  rw [priceG_unit]; exact integral_nonneg (priceD_nonneg h.dens ht)

theorem priceG_mono (h : H1Density f) : MonotoneOn (priceG f) (Ici 0) := by
  intro s hs t ht hst
  rw [priceG_unit, priceG_unit]
  exact integral_mono (priceD_integrable h.dens hs) (priceD_integrable h.dens ht)
    fun x => priceD_mono h.dens x hs ht hst

theorem priceG_concave (h : H1Density f) : ConcaveOn ℝ (Ici 0) (priceG f) := by
  refine ⟨convex_Ici 0, fun s hs t ht p q hp hq hpq => ?_⟩
  have hi := priceD_integrable h.dens (t := s) hs
  have hj := priceD_integrable h.dens (t := t) ht
  have h0 : (0:ℝ) ≤ p*s + q*t := add_nonneg (mul_nonneg hp hs) (mul_nonneg hq ht)
  simp only [priceG_unit, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul p) (hj.const_mul q)]
  exact integral_mono ((hi.const_mul p).add (hj.const_mul q)) (priceD_integrable h.dens h0)
    fun x => (priceD_concave h.dens x).2 hs ht hp hq hpq

theorem priceG_cont (h : H1Density f) : ContinuousOn (priceG f) (Ici 0) := by
  intro s hs
  simp only [funext (priceG_unit f)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => slopeOf f x ^ 2 / 12 + ext f x + (s+1)) ?_ ?_ (dens_major h.dens _) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (priceD_integrable h.dens ht).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one s))]
      with t ht hts
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (priceD_nonneg h.dens ht x)]
    have h1 := priceD_le h.dens ht x
    have h2 : t < s+1 := hts
    linarith
  · exact ae_of_all _ fun x => priceD_cont h.dens x s hs

/-! ### Growth -/

/-- The integral of |f'|^(2/3). -/
def slopeInt (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ)

theorem slopeInt_unit (f : ℝ → ℝ) : slopeInt f = ∫ x, |slopeOf f x|^(2/3:ℝ) ∂unitVol := by
  rw [slopeInt, ← unit_integral]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
  rw [uIoc_of_le zero_le_one] at hx
  simp only [slopeOf, indicator_of_mem hx]

theorem slopeInt_nonneg (f : ℝ → ℝ) : 0 ≤ slopeInt f :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one
    fun _ => Real.rpow_nonneg (abs_nonneg _) _

theorem slope_rpow (hD : Dens f g) : Integrable (fun x => |g x|^(2/3:ℝ)) unitVol := by
  refine ((integrable_const (1:ℝ)).add (GridGeneral.dens_sq_int hD)).mono'
    ((GridGeneral.dens_aemeas hD).fst.pow_const _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have h := GridGeneral.rpow_two_thirds_le (abs_nonneg (g x))
  rwa [sq_abs] at h

/-- The main part of the cost at x for large prices. -/
theorem price_main {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 ≤ t) :
    (b*a)^(2/3:ℝ) * ((6*(t/b))^(2/3:ℝ)/4) = (6*t)^(2/3:ℝ)/4 * a^(2/3:ℝ) := by
  rw [← mul_div_assoc, ← Real.mul_rpow (by positivity) (by positivity),
    show b*a*(6*(t/b)) = 6*t*a by field_simp, Real.mul_rpow (by positivity) ha]
  ring

theorem priceD_ge (hD : Dens f g) (ht : 0 ≤ t) (h0 : f x = 0 → g x = 0) :
    (6*t)^(2/3:ℝ)/4 * |g x|^(2/3:ℝ) ≤ priceD f g t x := by
  rcases (hD.nonneg x).eq_or_lt with h | h
  · rw [h0 h.symm, abs_zero, Real.zero_rpow (by norm_num), mul_zero]
    exact priceD_nonneg hD ht x
  · rw [← price_main (abs_nonneg _) h ht]
    exact mul_le_mul_of_nonneg_left (priceP_ge (by positivity)) (by positivity)

theorem priceD_le_main (hD : Dens f g) (ht : 1 ≤ t) (h0 : f x = 0 → g x = 0) {S : ℝ}
    (hS : f x ≤ S) : priceD f g t x ≤ ((6*t)^(2/3:ℝ)/4 + S) * |g x|^(2/3:ℝ) := by
  have ht0 : 0 < t := by linarith
  have ha := abs_nonneg (g x)
  rcases (hD.nonneg x).eq_or_lt with h | h
  · rw [priceD, h0 h.symm, abs_zero, mul_zero, Real.zero_rpow (by norm_num), mul_zero, zero_mul]
  · have h1 := mul_le_mul_of_nonneg_left (priceP_le (s := t / f x) (by positivity))
      (by positivity : 0 ≤ (f x * |g x|)^(2/3:ℝ))
    rw [mul_add, price_main ha h ht0.le] at h1
    have h2 : (6*(t/f x))^(-(1/3):ℝ) ≤ f x ^ (1/3:ℝ) := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      rw [show (6*(t/f x))⁻¹ = f x / (6*t) by field_simp]
      exact div_le_self h.le (by linarith)
    have h3 : (f x * |g x|)^(2/3:ℝ) * f x ^ (1/3:ℝ) = f x * |g x|^(2/3:ℝ) := by
      rw [Real.mul_rpow h.le ha, mul_right_comm, ← Real.rpow_add h]; norm_num
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (f x * |g x|)^(2/3:ℝ))
    have h5 := mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ |g x|^(2/3:ℝ))
    rw [priceD, add_mul]
    linarith

theorem priceG_ge (h : H1Density f) (ht : 0 ≤ t) :
    (6*t)^(2/3:ℝ)/4 * slopeInt f ≤ priceG f t := by
  rw [slopeInt_unit, priceG_unit, ← integral_const_mul]
  refine integral_mono_ae ((slope_rpow h.dens).const_mul _) (priceD_integrable h.dens ht) ?_
  filter_upwards [GridGeneral.level_one h.dens 0] with x hx using priceD_ge h.dens ht hx

/-- G* is at most its main part plus a constant. -/
theorem priceG_le (h : H1Density f) : ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t →
    priceG f t ≤ (6*t)^(2/3:ℝ)/4 * slopeInt f + K := by
  set S := GridGeneral.supBd (slopeOf f)
  have hS : 0 < S := GridGeneral.supBd_pos _
  have hI := slopeInt_nonneg f
  have h1 (t : ℝ) (ht : 1 ≤ t) : priceG f t ≤ (6*t)^(2/3:ℝ)/4 * slopeInt f + S * slopeInt f := by
    rw [← add_mul, slopeInt_unit, priceG_unit, ← integral_const_mul]
    refine integral_mono_ae (priceD_integrable h.dens (zero_le_one.trans ht))
      ((slope_rpow h.dens).const_mul _) ?_
    filter_upwards [GridGeneral.level_one h.dens 0, GridGeneral.unit_mem] with x hx hu
    exact priceD_le_main h.dens ht hx (SharpRisk.dens_sup h.dens hu)
  refine ⟨priceG f 1 + S * slopeInt f, fun t ht => ?_⟩
  have h2 := priceG_nonneg h zero_le_one
  have h3 : 0 ≤ S * slopeInt f := by positivity
  rcases le_total 1 t with h4 | h4
  · linarith [h1 t h4]
  · have h5 := priceG_mono h ht (zero_le_one : (0:ℝ) ≤ 1) h4
    have h6 : 0 ≤ (6*t)^(2/3:ℝ)/4 * slopeInt f := by positivity
    linarith

/-- The largest value of the main part minus l t. -/
theorem main_le {I : ℝ} (hI : 0 ≤ I) (hl : 0 < l) (ht : 0 ≤ t) :
    (6*t)^(2/3:ℝ)/4 * I - l*t ≤ I^3/(12*l^2) := by
  obtain ⟨h1, h2⟩ := root_six ht
  set u := (6*t)^(1/3:ℝ)
  have hu : 0 ≤ u := by positivity
  have h3 := cube_step (u := l*u) (s := (l*u)^3/6) (by positivity) (by ring) hI
  rw [← h2, le_div_iff₀ (by positivity)]
  have h4 : (l*u)^3 = l^3*(6*t) := by rw [mul_pow, h1]
  nlinarith

/-! ### The maximizer -/

/-- G*(t) - l t has a maximum on [0,∞). -/
theorem priceG_max (h : H1Density f) (hl : 0 < l) : ∃ t₀, 0 ≤ t₀ ∧ ∀ t, 0 ≤ t →
    priceG f t - l*t ≤ priceG f t₀ - l*t₀ := by
  obtain ⟨K, hK⟩ := priceG_le h
  set C := slopeInt f^3/(12*(l/2)^2) + K
  have h0 := priceG_nonneg h le_rfl
  have h1 (t : ℝ) (ht : 0 ≤ t) : priceG f t - l*t ≤ C - l/2*t := by
    have h2 := main_le (slopeInt_nonneg f) (half_pos hl) ht
    linarith [hK t ht]
  have hC : 0 ≤ C := by have := h1 0 le_rfl; simp only [mul_zero, sub_zero] at this; linarith
  have hR : 0 ≤ 2*C/l := by positivity
  obtain ⟨t₀, ht₀, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR)
    (((priceG_cont h).sub (continuousOn_const.mul continuousOn_id)).mono Icc_subset_Ici_self :
      ContinuousOn (fun t => priceG f t - l*t) (Icc 0 (2*C/l)))
  refine ⟨t₀, ht₀.1, fun t ht => ?_⟩
  rcases le_total t (2*C/l) with h2 | h2
  · exact hm ⟨ht, h2⟩
  · have h3 : priceG f 0 - l*0 ≤ priceG f t₀ - l*t₀ := hm ⟨le_rfl, hR⟩
    have h4 : C ≤ l/2*t := by
      rw [div_le_iff₀ hl] at h2; linarith
    linarith [h1 t ht]

theorem budgetG_bdd (h : H1Density f) (hl : 0 < l) :
    BddAbove (range fun t : {t : ℝ // 0 ≤ t} => priceG f t - l*t) := by
  obtain ⟨t₀, -, hm⟩ := priceG_max h hl
  exact ⟨_, forall_mem_range.2 fun t => hm t.1 t.2⟩

theorem budgetG_ge (h : H1Density f) (hl : 0 < l) (ht : 0 ≤ t) :
    priceG f t - l*t ≤ budgetG f l := le_ciSup (budgetG_bdd h hl) ⟨t, ht⟩

instance : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0, le_rfl⟩⟩

theorem budgetG_eq {t₀ : ℝ} (h0 : 0 ≤ t₀)
    (hm : ∀ t, 0 ≤ t → priceG f t - l*t ≤ priceG f t₀ - l*t₀) :
    budgetG f l = priceG f t₀ - l*t₀ :=
  le_antisymm (ciSup_le fun t => hm t.1 t.2)
    (le_ciSup (f := fun t : {t : ℝ // 0 ≤ t} => priceG f t - l*t)
      ⟨_, forall_mem_range.2 fun t => hm t.1 t.2⟩ ⟨t₀, h0⟩)

/-- G is at least G*(0), the constant of the oracle without a limit for the bins. -/
theorem budgetG_ge_zero (h : H1Density f) (hl : 0 < l) : priceG f 0 ≤ budgetG f l := by
  simpa using budgetG_ge h hl le_rfl

theorem budgetG_anti (h : H1Density f) : AntitoneOn (budgetG f) (Ioi 0) := by
  intro a ha b _ hab
  refine ciSup_le fun t => le_trans ?_ (budgetG_ge h ha t.2)
  linarith [mul_le_mul_of_nonneg_right hab t.2]

theorem budgetG_convex (h : H1Density f) : ConvexOn ℝ (Ioi 0) (budgetG f) := by
  refine ⟨convex_Ioi 0, fun a ha b hb p q hp hq hpq => ciSup_le fun t => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (budgetG_ge h ha t.2) hp
  have h2 := mul_le_mul_of_nonneg_left (budgetG_ge h hb t.2) hq
  simp only [smul_eq_mul]
  have h3 : priceG f t - (p*a + q*b)*t = p*(priceG f t - a*t) + q*(priceG f t - b*t) := by
    linear_combination (-priceG f t) * hpq
  linarith

theorem budgetG_cont (h : H1Density f) : ContinuousOn (budgetG f) (Ioi 0) :=
  (budgetG_convex h).continuousOn isOpen_Ioi

/-- **(5) Very few bins.** The main part is the bias of the best step function. -/
theorem budget_small (h : H1Density f) : ∃ K : ℝ, ∀ l : ℝ, 0 < l →
    (∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))^3 / (12*l^2) ≤ budgetG f l ∧
    budgetG f l ≤ (∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))^3 / (12*l^2) + K := by
  obtain ⟨K, hK⟩ := priceG_le h
  have hI := slopeInt_nonneg f
  refine ⟨K, fun l hl => ⟨?_, ciSup_le fun t => ?_⟩⟩
  · change slopeInt f^3 / (12*l^2) ≤ _
    set I := slopeInt f
    have ht : 0 ≤ I^3/(6*l^3) := by positivity
    refine le_trans ?_ (budgetG_ge h hl ht)
    have h1 := priceG_ge h ht
    have h2 : (6*(I^3/(6*l^3)))^(2/3:ℝ) = (I/l)^2 := by
      rw [show 6*(I^3/(6*l^3)) = (I/l)^3 by field_simp, ← Real.rpow_natCast (I/l) 3,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (I/l) 2]
      norm_num
    rw [h2] at h1
    have h3 : I^3/(12*l^2) = (I/l)^2/4*I - l*(I^3/(6*l^3)) := by field_simp; ring
    linarith
  · change _ ≤ slopeInt f^3 / (12*l^2) + K
    linarith [hK t t.2, main_le hI hl t.2]

end OracleCount.Budget
