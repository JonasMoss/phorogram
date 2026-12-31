import ShortBins.Chains
import FewKnots.Basic
import Penalised.DKW
import Mathlib.Tactic

/-! # The training score of a partition

For a bin with average height a of f, mass error U and width h, the score without the constant
∫ f² is the squared bias minus U²/h minus 2aU. The sum of the last terms is at most a constant
times the largest error of the empirical distribution function, for all partitions at once
(`cross_le`). -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk Penalised GeneralPilot

variable {n : ℕ} {f g : ℝ → ℝ} {X : Fin n → ℝ} {w a b r : ℝ} {l : List (ℝ × ℝ)}

def bias (f : ℝ → ℝ) (e : ℝ × ℝ) : ℝ := SharpRisk.bias f e.1 e.2
def noise (f : ℝ → ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) : ℝ := massErr f X e.1 e.2^2/(e.2-e.1)
def cross (f : ℝ → ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) : ℝ :=
  (prim f e.2 - prim f e.1)/(e.2-e.1) * massErr f X e.1 e.2
def gain (X : Fin n → ℝ) (e : ℝ × ℝ) : ℝ := sampleMass X e.1 e.2^2/(e.2-e.1)
def square (f : ℝ → ℝ) (e : ℝ × ℝ) : ℝ := ∫ x in e.1..e.2, f x^2

theorem noise_nonneg {e : ℝ × ℝ} (h : e.1 ≤ e.2) : 0 ≤ noise f X e :=
  div_nonneg (sq_nonneg _) (by linarith)

theorem bias_eq (hf : Continuous f) (h : a < r) :
    bias f (a, r) = square f (a, r) - (prim f r - prim f a)^2/(r-a) := by
  have h0 := (sub_pos.mpr h).ne'
  have e (c : ℝ) : (fun x => (f x - c)^2) = fun x => f x^2 - (2*c*f x - c^2) := by funext x; ring
  rw [bias, SharpRisk.bias, square, e, intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, ← prim_sub hf, intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

theorem gain_eq (hf : Continuous f) (h : a < r) :
    square f (a, r) - gain X (a, r) = bias f (a, r) - noise f X (a, r) - 2*cross f X (a, r) := by
  have h0 := (sub_pos.mpr h).ne'
  rw [bias_eq hf h]
  simp only [gain, noise, cross, massErr]
  field_simp
  ring

theorem Chain.gain_eq (h : Chain w a b l) (hw : 0 < w) (hf : Continuous f) :
    square f (a, b) - total (gain X) l =
      total (bias f) l - total (noise f X) l - 2*total (cross f X) l := by
  induction h with
  | nil a => simp [square]
  | @cons a r b l h t ih =>
    have h1 := ShortBins.gain_eq (X := X) hf (show a < r by linarith)
    have h2 : square f (a, b) = square f (a, r) + square f (r, b) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)).symm
    simp only [total_cons]
    linarith

/-- The error of the empirical distribution function. -/
def gap (f : ℝ → ℝ) (X : Fin n → ℝ) (t : ℝ) : ℝ := leftCDF X t - prim f t

theorem err_eq (h : a ≤ b) : massErr f X a b = gap f X b - gap f X a := by
  rw [massErr, sampleMass_eq X h, gap, gap]; ring

theorem Dens.abs_int (hD : Dens f g) (a b : ℝ) : IntervalIntegrable (fun x => |g x|) volume a b :=
  (hD.int a b).abs

theorem Dens.near_avg (hD : Dens f g) (h : a < r) :
    |(prim f r - prim f a)/(r-a) - f a| ≤ ∫ x in a..r, |g x| := by
  have h0 := sub_pos.mpr h
  have key : ∀ x ∈ Icc a r, |f x - f a| ≤ ∫ x in a..r, |g x| := fun x hx => by
    rw [hD.ftc]
    refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (ae_of_all _ fun _ => abs_nonneg _) (Dens.abs_int hD _ _)
  have h1 := intervalIntegral.integral_mono_on h.le (hD.cont.intervalIntegrable (μ := volume) _ _)
    intervalIntegrable_const fun x hx => (sub_le_iff_le_add.mp (abs_le.mp (key x hx)).2)
  have h2 := intervalIntegral.integral_mono_on h.le intervalIntegrable_const
    (hD.cont.intervalIntegrable (μ := volume) _ _) fun x hx =>
      (show -(∫ x in a..r, |g x|) + f a ≤ f x by linarith [(abs_le.mp (key x hx)).1])
  rw [← prim_sub hD.cont, intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  rw [abs_le]
  constructor
  · have : -(∫ x in a..r, |g x|) + f a ≤ (prim f r - prim f a)/(r-a) := by
      rw [le_div_iff₀ h0]; linarith
    linarith
  · have : (prim f r - prim f a)/(r-a) ≤ (∫ x in a..r, |g x|) + f a := by
      rw [div_le_iff₀ h0]; linarith
    linarith

theorem Chain.cross_sum (h : Chain w a b l) (hw : 0 < w) (hD : Dens f g) {Δ : ℝ}
    (hΔ : ∀ t ∈ Icc a b, |gap f X t| ≤ Δ) :
    |total (cross f X) l - (f b*gap f X b - f a*gap f X a)| ≤ 3*Δ*∫ x in a..b, |g x| := by
  induction h with
  | nil a => simp
  | @cons a r b l h t ih =>
    have har : a < r := by linarith
    have hrb := t.le hw.le
    have ih := ih fun t ht => hΔ t ⟨har.le.trans ht.1, ht.2⟩
    have ha := hΔ a ⟨le_rfl, har.le.trans hrb⟩
    have hr := hΔ r ⟨har.le, hrb⟩
    have h1 := Dens.near_avg hD har
    have h2 : |f r - f a| ≤ ∫ x in a..r, |g x| := by
      rw [hD.ftc]; exact intervalIntegral.abs_integral_le_integral_abs har.le
    have h3 := intervalIntegral.integral_add_adjacent_intervals (Dens.abs_int hD a r)
      (Dens.abs_int hD r b)
    have hG : |massErr f X a r| ≤ 2*Δ := by
      rw [err_eq har.le]
      exact (abs_sub _ _).trans (by linarith)
    rw [total_cons, ← h3]
    set V := ∫ x in a..r, |g x|
    have hV : 0 ≤ V := (abs_nonneg _).trans h1
    have e : cross f X (a, r) + total (cross f X) l - (f b*gap f X b - f a*gap f X a) =
        ((prim f r - prim f a)/(r-a) - f a)*massErr f X a r - (f r - f a)*gap f X r +
        (total (cross f X) l - (f b*gap f X b - f r*gap f X r)) := by
      simp only [cross]; rw [err_eq har.le]; ring
    rw [e]
    have p1 := mul_le_mul h1 hG (abs_nonneg _) hV
    have p2 := mul_le_mul h2 hr (abs_nonneg _) hV
    rw [← abs_mul] at p1 p2
    refine (abs_add_le _ _).trans ?_
    have := abs_sub (((prim f r - prim f a)/(r-a) - f a)*massErr f X a r) ((f r - f a)*gap f X r)
    linarith

/-- The constant in front of the error of the distribution function. -/
def crossC (f g : ℝ → ℝ) : ℝ := f 0 + f 1 + 3*∫ x in (0:ℝ)..1, |g x|

theorem crossC_nonneg (hD : Dens f g) : 0 ≤ crossC f g := by
  have := intervalIntegral.integral_nonneg_of_forall (μ := volume) (f := fun x => |g x|) zero_le_one
    fun x => abs_nonneg _
  have := hD.nonneg 0
  have := hD.nonneg 1
  unfold crossC; positivity

theorem Chain.cross_le (h : Chain w 0 1 l) (hw : 0 < w) (hD : Dens f g) {Δ : ℝ}
    (hΔ : ∀ t ∈ Icc (0:ℝ) 1, |gap f X t| ≤ Δ) : |total (cross f X) l| ≤ crossC f g*Δ := by
  have h1 := h.cross_sum hw hD hΔ
  have p1 : |f 1*gap f X 1| ≤ f 1*Δ := by
    rw [abs_mul, abs_of_nonneg (hD.nonneg 1)]; exact mul_le_mul_of_nonneg_left (hΔ 1 (by simp)) (hD.nonneg 1)
  have p0 : |f 0*gap f X 0| ≤ f 0*Δ := by
    rw [abs_mul, abs_of_nonneg (hD.nonneg 0)]; exact mul_le_mul_of_nonneg_left (hΔ 0 (by simp)) (hD.nonneg 0)
  have := abs_sub_abs_le_abs_sub (total (cross f X) l) (f 1*gap f X 1 - f 0*gap f X 0)
  have := abs_sub (f 1*gap f X 1) (f 0*gap f X 0)
  unfold crossC
  linarith

/-- The mass to the left of t. -/
theorem law_left (hD : Dens f g) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (densLaw f).real (Iio t) = prim f t := by
  have e : ∫⁻ x in Iio t ∩ Ioc 0 1, ENNReal.ofReal (f x) = ENNReal.ofReal (prim f t) := by
    have : (Iio t ∩ Ioc 0 1 : Set ℝ) = Ioo 0 t := by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, by linarith [h.2]⟩⟩
    rw [this, prim, intervalIntegral.integral_of_le h0, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal ((hD.cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
        (ae_of_all _ hD.nonneg)]
  rw [Measure.real, densLaw, withDensity_apply _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, e, ENNReal.toReal_ofReal]
  rw [prim]; exact intervalIntegral.integral_nonneg_of_forall h0 hD.nonneg

theorem gap_le (hD : Dens f g) [NeZero n] {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    haveI := hD.prob; |gap f X t| ≤ discrepancy (densLaw f) X := by
  have := hD.prob
  rw [gap, ← law_left hD h0 h1]
  exact leftCDF_sub_le_discrepancy _ X t

end OracleCount.ShortBins
