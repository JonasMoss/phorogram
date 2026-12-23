module

public import Budget.Defs
public import GridGeneral

/-! # Few knots: definitions and the bias of one bin

With K = o(n^{1/3}) bins only the squared bias matters. `stepBias f B` is the least squared distance
of f from the step functions on the partition B. `slopeI f` is I = ∫ |f'|^(2/3). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FewKnots
open GeneralPilot SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {l p q r x a b y I : ℝ} {B : Bins} {K : ℕ}

/-- Squared bias of a partition. -/
def stepBias (f : ℝ → ℝ) (B : Bins) : ℝ := ∑ e ∈ B, SharpRisk.bias f e.1 e.2

/-- I = ∫ |f'|^(2/3). -/
def slopeI (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ)

/-- The least mean loss with K cells whose knots are fixed in advance. -/
def menuLoss (f : ℝ → ℝ) (n K : ℕ) : ℝ :=
  ⨅ p : {p : ℕ → ℝ // Mesh p K}, ∫ X, knotLoss f X (meshSet p.1 K) ∂sampleLaw f n

/-! ### One bin -/

/-- The bias of two neighbours is at most that of their union. -/
theorem bias_add_le (hf : Continuous f) (h1 : l ≤ q) (h2 : q ≤ r) :
    SharpRisk.bias f l q + SharpRisk.bias f q r ≤ SharpRisk.bias f l r := by
  let c := (prim f r - prim f l)/(r-l)
  have hi (a b : ℝ) : IntervalIntegrable (fun x => (c - f x)^2) volume a b :=
    ((continuous_const.sub hf).pow 2).intervalIntegrable _ _
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hi l q) (hi q r)
  have h5 : SharpRisk.bias f l r = ∫ x in l..r, (c - f x)^2 := by
    rw [SharpRisk.bias]; congr 1; ext x; simp only [c]; ring
  rw [h5, ← h3]
  exact add_le_add (bias_le hf h1 c) (bias_le hf h2 c)

/-- A smaller interval has a smaller bias. -/
theorem bias_sub (hf : Continuous f) (h1 : l ≤ p) (h2 : p ≤ q) (h3 : q ≤ r) :
    SharpRisk.bias f p q ≤ SharpRisk.bias f l r := by
  have h4 := bias_add_le hf h1 (h2.trans h3)
  have h5 := bias_add_le hf h2 h3
  have h6 := SharpRisk.bias_nonneg (f := f) h1
  have h7 := SharpRisk.bias_nonneg (f := f) h3
  linarith

/-- The bias on [0,1] does not depend on the extension of f. -/
theorem bias_ext (f : ℝ → ℝ) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    SharpRisk.bias (ext f) l r = SharpRisk.bias f l r := by
  have h0 (y : ℝ) (h1 : 0 ≤ y) (h2 : y ≤ 1) : prim (ext f) y = prim f y := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h1] at hx
    exact ext_eq ⟨hx.1, hx.2.trans h2⟩
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hlr] at hx
  simp only [h0 l hl (hlr.trans hr), h0 r (hl.trans hlr) hr,
    ext_eq (f := f) ⟨hl.trans hx.1, hx.2.trans hr⟩]

theorem stepBias_ext (hB : FreePartition B) : stepBias (ext f) B = stepBias f B :=
  Finset.sum_congr rfl fun e he =>
    bias_ext f (hB.proper e he).1 (hB.proper e he).2.1.le (hB.proper e he).2.2

/-- Squared bias with one bin per cell. -/
def cellBias (f : ℝ → ℝ) (p : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ J ∈ Finset.range K, SharpRisk.bias f (p J) (p (J+1))

theorem cellBias_ext (f : ℝ → ℝ) {p : ℕ → ℝ} (hp : Mesh p K) :
    cellBias (ext f) p K = cellBias f p K := by
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hJ := Finset.mem_range.1 hJ
  exact bias_ext f (hp.win_all.mem hJ.le).1 (hp.lt _ _ (by omega) hJ).le (hp.win_all.mem hJ).2

theorem stepBias_nonneg (hB : FreePartition B) : 0 ≤ stepBias f B :=
  Finset.sum_nonneg fun e he => SharpRisk.bias_nonneg (hB.proper e he).2.1.le

/-- Small bins near a point of slope a. -/
theorem bias_small (hf : Continuous f) (hd : HasDerivAt f a x) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ l r, l ≤ x → x ≤ r → l < r → r - l ≤ ρ →
      (a^2/12 - η) * (r-l)^3 ≤ SharpRisk.bias f l r := by
  obtain ⟨ϑ, h0, h1⟩ : ∃ ϑ : ℝ, 0 < ϑ ∧ 4*|a| * ϑ + 4*ϑ^2 ≤ η := by
    refine ⟨min 1 (η/(4*|a|+4)), by positivity, ?_⟩
    have h2 := min_le_left 1 (η/(4*|a|+4))
    have h3 := mul_le_mul_of_nonneg_left (min_le_right 1 (η/(4*|a|+4)))
      (by positivity : 0 ≤ 4*|a|+4)
    rw [mul_div_cancel₀ _ (by positivity)] at h3
    have h4 : 0 < min 1 (η/(4*|a|+4)) := by positivity
    nlinarith
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff.mp
    (hasDerivAt_iff_isLittleO.mp hd |>.def h0)
  refine ⟨ρ/2, by positivity, fun l r hl hr hlr hw => ?_⟩
  have hw0 := sub_pos.2 hlr
  have h3 : ∀ y ∈ Icc l r, |f y - ((f x - a*x) + a*y)| ≤ ϑ * (r-l) := fun y hy => by
    have c1 : |y - x| ≤ r - l := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have c2 := h2 (y := y) (c1.trans_lt (by linarith))
    simp only [Real.norm_eq_abs, smul_eq_mul] at c2
    rw [show f y - ((f x - a*x) + a*y) = f y - f x - (y - x)*a by ring]
    exact c2.trans (mul_le_mul_of_nonneg_left c1 h0.le)
  have h4 := (abs_le.1 (bias_near hf hlr h3)).1
  have h5 : (r-l) * (2*|a| * (r-l)*(2*(ϑ*(r-l))) + (2*(ϑ*(r-l)))^2) =
      (4*|a| * ϑ + 4*ϑ^2) * (r-l)^3 := by ring
  rw [h5] at h4
  have h6 := mul_le_mul_of_nonneg_right h1 (pow_pos hw0 3).le
  linarith

/-! ### The price inequality -/

/-- Weak duality at one point, with the price I³/6 per bin. -/
theorem price_ineq (hb : 0 ≤ b) (hI : 0 ≤ I) (hy : 0 < y) :
    I^2*b/4 ≤ b^3/12 * y^2 + I^3/6/y := by
  have h : 0 ≤ (b*y - I)^2 * (b*y + 2*I) := by positivity
  have e : b^3/12 * y^2 + I^3/6/y - I^2*b/4 = (b*y - I)^2 * (b*y + 2*I) / (12*y) := by
    field_simp; ring
  have := div_nonneg h (by positivity : 0 ≤ 12*y)
  linarith

theorem cube_rpow (a : ℝ) : (|a|^(2/3:ℝ))^3 = a^2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), ← sq_abs]; norm_num

theorem slope_int (h : H1Density f) : Integrable (fun x => |deriv f x|^(2/3:ℝ)) unitVol := by
  have h1 := dens_aemeas h.dens
  refine Integrable.congr (((integrable_const 1).add (dens_sq_int h.dens)).mono'
    (h1.fst.pow_const (2/3:ℝ)).aestronglyMeasurable (ae_of_all _ fun x => ?_))
    ((GridGeneral.ext_ae f).mono fun x hx => by simp only [hx.2])
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  rw [← sq_abs]
  exact rpow_two_thirds_le (abs_nonneg _)

theorem slopeI_eq (f : ℝ → ℝ) : slopeI f = ∫ x, |deriv f x|^(2/3:ℝ) ∂unitVol :=
  intervalIntegral.integral_of_le zero_le_one

theorem slopeI_nonneg (f : ℝ → ℝ) : 0 ≤ slopeI f :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => by positivity

end OracleCount.FewKnots
