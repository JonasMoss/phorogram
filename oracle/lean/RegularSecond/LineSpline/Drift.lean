module

public import RegularSecond.LineSpline.Few
public import RegularSecond.LineSpline.RhoLikely

/-! # The drift

$\int(f-f_h)(e-e_h)=\sigma/(12m^2)$ + small, where $\sigma=\int f'e'$ does not depend on m. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
open OracleCount.RegularSecond.Spline (Ord ord_small menu_ord cs saw wav)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U Ω : Set ℝ} {f v g d : ℝ → ℝ} {k : ℕ → ℝ → ℝ → ℝ} {C c δ : ℝ} {m n : ℕ}

/-- $\sigma=\int f'e'$ -/
def sig (v d : ℝ → ℝ) (δ : ℝ) : ℝ := ∫ x, v x * (d x - dev v δ x)

/-- The L² norm. -/
def nrm (d : ℝ → ℝ) : ℝ := √(∫ x, d x ^ 2)

/-- The error terms without `wave`. -/
def rest (A C δ : ℝ) (m : ℕ) (D : ℝ) : ℝ :=
  (√(2 * C * δ) + 1 / m / δ * √A) * D + 2 * (√(2 * C * (1 / m)) * (2 * (D + √(2 * C * δ))))

section
variable (D : Dens U f v C) (E : Err U δ f v g d) (hδ : 0 < δ) (h1 : δ ≤ 1)
include D E hδ h1

theorem slope_norm : nrm (fun x => d x - dev v δ x) ≤ 2 * (nrm d + √(2 * C * δ)) := by
  have hC := D.mod.pos
  have h2 : 0 ≤ ∫ x, d x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine sqrt_le_iff.mpr ⟨by unfold nrm; positivity, (E.slope_sq D hδ h1).trans ?_⟩
  have e1 : nrm d ^ 2 = ∫ x, d x ^ 2 := sq_sqrt h2
  have e2 : √(2 * C * δ) ^ 2 = 2 * C * δ := sq_sqrt (by positivity)
  rw [← e1]
  have : 0 ≤ nrm d := sqrt_nonneg _
  nlinarith [mul_nonneg (sqrt_nonneg (2 * C * δ)) this, sq_nonneg (nrm d)]

theorem sig_le : |sig v d δ| ≤ √(∫ x, v x ^ 2) * (2 * (nrm d + √(2 * C * δ))) :=
  (cs D.mod.sq E.h1.slope).trans (mul_le_mul_of_nonneg_left (slope_norm D E hδ h1) (sqrt_nonneg _))

/-- **Expansion of the cross term.** -/
theorem cross_exp (hm : 0 < m) : |cross f (1 / m) (fun x => g x - f x) - sig v d δ / (12 * m ^ 2)| ≤
    1 / m ^ 2 * (rest (∫ x, v x ^ 2) C δ m (nrm d) + |wave v δ m|) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hh : (0:ℝ) < 1 / m := by positivity
  have hm1 : (1:ℝ) / m ≤ 1 := by rw [div_le_one hm']; exact_mod_cast hm
  have hv := D.mod.sq
  have hr := dev_memLp hδ hv
  have hw := E.h1.slope
  obtain ⟨G, hG⟩ := E.step
  have h2 := bil D.h1 E.h1 D.dom hm
  have h3 := wave_step (G := G) D.mod D.dom hδ h1 hm (hG ▸ E.sq)
  have eG : (fun x => G (bin δ 0 x)) = d := hG.symm
  have h3 : |∫ x, v x * d x * wav (m * x)| ≤ (√(2 * C * δ) + 1 / m / δ * √(∫ x, v x ^ 2)) * nrm d := by
    rw [nrm, ← eG]; exact h3
  have i1 := int3 hv E.sq m
  have i2 := int3 hv hr m
  have i3 : Integrable (fun x => v x * (d x - dev v δ x) / 12) := (hv.integrable_mul hw).div_const 12
  have i4 : Integrable (fun x => v x * d x * wav (m * x) - v x * dev v δ x * wav (m * x)) := i1.sub i2
  have e : ∫ x, v x * (d x - dev v δ x) * saw (m * x) =
      (∫ x, v x * d x * wav (m * x)) - wave v δ m + sig v d δ / 12 := by
    rw [wave, sig, ← integral_div, ← integral_sub i1 i2, ← integral_add i4 i3]
    congr 1; ext x; simp only [wav]; ring
  rw [e] at h2
  have h5 : 2 / (m:ℝ) ^ 2 * (√(∫ x, dev v (1 / m) x ^ 2) * √(∫ x, (d x - dev v δ x) ^ 2)) ≤
      2 / (m:ℝ) ^ 2 * (√(2 * C * (1 / m)) * (2 * (nrm d + √(2 * C * δ)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (dev_norm D.mod D.dom hh hm1) (slope_norm D E hδ h1)
      (sqrt_nonneg _) (sqrt_nonneg _)) (by positivity)
  have h6 := h2.trans h5
  set a := ∫ x, v x * d x * wav (m * x)
  set X := cross f (1 / m) (fun x => g x - f x) with hX
  change |X - 1 / m ^ 2 * (a - wave v δ m + sig v d δ / 12)| ≤ _ at h6
  have e2 : X - sig v d δ / (12 * m ^ 2) =
      (X - 1 / m ^ 2 * (a - wave v δ m + sig v d δ / 12)) + 1 / m ^ 2 * (a - wave v δ m) := by
    field_simp; ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  have h7 : |1 / (m:ℝ) ^ 2 * (a - wave v δ m)| ≤
      1 / m ^ 2 * ((√(2 * C * δ) + 1 / m / δ * √(∫ x, v x ^ 2)) * nrm d + |wave v δ m|) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (m:ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by gcongr)) (by positivity)
  refine (add_le_add h6 h7).trans_eq ?_
  rw [rest]; ring

end

/-- The pilot has a small slope error. -/
def Slim (U : Set ℝ) (f v : ℝ → ℝ) (c : ℝ) (k : ℕ → ℝ → ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) : Prop :=
  ∃ d, Err U (gap4 c n) f v (linePilot (k n) X) d ∧ nrm d ≤ (n:ℝ) ^ (-(1 / 8) + 1 / 200 : ℝ)

theorem slim_rate (D : Dens U f v C) (P : Pair Ω U) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker U (gap4 c n) (k n)) : ∀ᶠ n : ℕ in atTop,
      sampleLaw f n {X | ¬ Slim U f v c k X} ≤
        ENNReal.ofReal (4 * c⁻¹ * (n:ℝ) ^ (-(1 / 200) : ℝ)) := by
  have hC := D.mod.pos
  filter_upwards [gap4_ord hc, eventually_ge_atTop 1, ord_small (24 * (1 * c⁻¹ ^ 2) + 96 * C * c)
    (a := -(1 / 4) + 1 / 200) (b := -(1 / 4) + 1 / 100) (ε := 1) (by norm_num) one_pos]
    with n ⟨hδ, hδ1, hJ, hJi⟩ h1 hO
  have hn0 : 0 < n := h1
  have hn : (0:ℝ) < n := by exact_mod_cast h1
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h1
  have K := K n hn0
  obtain ⟨p, p1, p2⟩ := exists_proj P hδ D.h1.sq
  have H : Proj U (gap4 c n) f p := ⟨p1, p2⟩
  set δ := gap4 c n
  obtain ⟨hZm, hZ⟩ := pilot_risk (n := n) D K H hδ hn0
  set z := (n:ℝ) ^ (-(3 / 4) + 1 / 200 : ℝ)
  have hz : 0 < z := by positivity
  have oz : Ord n z 1 (-(3 / 4) + 1 / 200) := Ord.self hn _
  have hmk := mul_meas_ge_le_lintegral₀ (μ := sampleLaw f n) hZm.aemeasurable (ENNReal.ofReal z)
  have kk (r : ℝ) (hr : 0 ≤ r) : Ord n r r 0 := Ord.const hr
  have o1 := hO _ (((kk 24 (by norm_num)).mul hn (oz.mul hn (hJi.pow hn 2))).add hn1
    ((kk (96 * C) (by positivity)).mul hn hJ) (c := -(1 / 4) + 1 / 200) (by norm_num) (by norm_num))
  have hz0 : ENNReal.ofReal z ≠ 0 := by simpa using hz
  have h2 : sampleLaw f n {X | ENNReal.ofReal z ≤ ENNReal.ofReal (∫ x, (linePilot (k n) X x - p x) ^ 2)} ≤
      ENNReal.ofReal (4 / (δ * n) / z) := by
    rw [ENNReal.ofReal_div_of_pos hz, ENNReal.le_div_iff_mul_le (.inl hz0) (.inl ENNReal.ofReal_ne_top),
      mul_comm]
    exact hmk.trans hZ
  refine (measure_mono fun X hX => ?_).trans (h2.trans (ENNReal.ofReal_le_ofReal ?_))
  · refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    refine hX ?_
    obtain ⟨d, E, hd⟩ := exists_err D hδ hδ1 (pilot_spl K X)
    refine ⟨d, E, sqrt_le_iff.mpr ⟨by positivity, hd.trans ?_⟩⟩
    have h3 := H.best D.h1.sq (pilot_spl K X)
    have h4 := H.err_sq D hδ hδ1
    have e3 : ((n:ℝ) ^ (-(1 / 8) + 1 / 200 : ℝ)) ^ 2 = (n:ℝ) ^ (-(1 / 4) + 1 / 100 : ℝ) := by
      rw [← rpow_natCast, ← rpow_mul hn.le]; congr 1; norm_num
    rw [e3, h3]
    rw [one_mul] at o1
    refine le_trans ?_ o1
    calc _ ≤ 24 / δ ^ 2 * (z + 2 * C * δ ^ 3 + 2 * C * δ ^ 3) := by gcongr; exact (not_le.mp hlt).le
      _ = _ := by field_simp; ring
  · have e : 4 / (δ * n) / z = 4 * (δ⁻¹ * ((n:ℝ)⁻¹ * z⁻¹)) := by field_simp
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hi : Ord n (n:ℝ)⁻¹ 1 (-1) := by simpa using Ord.inv hn one_pos (x := (n:ℝ)) (a := 1) (by simp)
    have hzi : Ord n z⁻¹ 1 (-(-(3 / 4) + 1 / 200)) := by
      simpa using Ord.inv hn one_pos (x := z) (a := -(3 / 4) + 1 / 200) (by simp [z])
    have := (hJi.mul hn (hi.mul hn hzi)).2
    refine this.trans_eq ?_
    rw [one_mul, mul_one]; congr 2; norm_num

theorem slim_likely (D : Dens U f v C) (P : Pair Ω U) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker U (gap4 c n) (k n)) : Likely f fun _ X => Slim U f v c k X := by
  refine tendsto_measure_of_le (u := fun n : ℕ => 4 * c⁻¹ * (n:ℝ) ^ (-(1 / 200) : ℝ)) ?_ ?_
  · have := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 200)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using this.const_mul (4 * c⁻¹)
  exact slim_rate D P hc K

end OracleCount.RegularSecond.LineSpline
