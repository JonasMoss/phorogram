module

public import RegularSecond.Spline.Fit
public import RegularSecond.Select.Interface
public import RegularSecond.Select.Risk

/-! # The criterion minus the loss

With $e=g-f$ and $e_m$ its bin averages,
$\int(\hat f_m-g)^2-\int(\hat f_m-f)^2=c(X)+2\int(f-f_m)(e-e_m)+2\rho_m$, where
$\rho_m=\frac1n\sum_i(e-e_m)(X_i)-\int f(e-e_m)$ and c(X) does not depend on m. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {f f' v w e u : ℝ → ℝ} {A C : ℝ} {m n j J : ℕ} {c : ℕ → ℝ}

theorem bin_tag (hm : 0 < m) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : bin (1 / m) 0 x = (meshTag m x : ℕ) :=
  (bin_eq_iff (by positivity)).mpr (mem_tag hm hx).2

theorem hist_tag (hm : 0 < m) (X : Fin n → ℝ) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    hist (1 / m) 0 X x = m / n * count (1 / m) 0 X (meshTag m x : ℕ) := by
  rw [hist, bin_tag hm hx]
  have : (m:ℝ) ≠ 0 := by positivity
  field_simp

theorem count_sum (hm : 0 < m) {X : Fin n → ℝ} (hX : Inside X) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.range m, (count (1 / m) 0 X (j : ℕ) : ℝ) * F j = ∑ i, F (meshTag m (X i)) := by
  have e (j : ℕ) : (count (1 / m) 0 X (j : ℕ) : ℝ) * F j =
      ∑ i, if meshTag m (X i) = j then F j else 0 := by
    rw [count, Finset.card_eq_sum_ones, Finset.sum_filter]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [bin_tag hm (hX i), Nat.cast_inj]
    split_ifs <;> simp
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  exact ite_eq_left (Finset.mem_range.mpr (mem_tag hm (hX i)).1)

theorem hist_memLp (hm : 0 < m) (X : Fin n → ℝ) : MemLp (hist (1 / m) 0 X) 2 unitVol :=
  (memLp_hist (by positivity) X).restrict _

theorem hist_pair (hm : 0 < m) {X : Fin n → ℝ} (hX : Inside X) (he : MemLp e 2 unitVol) :
    ∫ x, hist (1 / m) 0 X x * e x ∂unitVol = (∑ i, av m e (X i)) / n := by
  have h := int_tag_mul hm (fun j => (m:ℝ) / n * count (1 / m) 0 X (j : ℕ)) he
  calc _ = ∫ x, (m:ℝ) / n * count (1 / m) 0 X (meshTag m x : ℕ) * e x ∂unitVol := by
        refine integral_congr_ae ?_
        filter_upwards [unit_ae] with x hx
        rw [hist_tag hm X hx]
    _ = _ := by
      rw [h, Finset.sum_div]
      simp only [av]
      rw [← count_sum hm hX fun j => m * rise e m j / n]
      exact Finset.sum_congr rfl fun j _ => by ring

theorem lossAt_unit (hf : UnitH1 f f') (hm : 0 < m) {X : Fin n → ℝ} (hX : Inside X) :
    lossAt f m X = ∫ x, (hist (1 / m) 0 X x - f x) ^ 2 ∂unitVol := by
  rw [lossAt, loss, unitVol]
  symm
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  have : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with x h0 hx
  rw [hf.outside x fun h => hx ⟨lt_of_le_of_ne h.1 (Ne.symm h0), h.2⟩, hist, count_outside hm hX]
  · simp
  · intro i hi hb
    exact hx (ucell_subset hm (Finset.mem_range.mp hi) ((bin_eq_iff (by positivity)).mp hb.symm))

/-- $\rho_m$ for an error function e. -/
def rho (f : ℝ → ℝ) (m : ℕ) (e : ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  (∑ i, dev m e (X i)) / n - ∫ x, f x * dev m e x ∂unitVol

/-- $a_m$ -/
def cross (f : ℝ → ℝ) (m : ℕ) (e : ℝ → ℝ) : ℝ := ∫ x, dev m f x * dev m e x ∂unitVol

theorem cross_eq (hm : 0 < m) (hf : MemLp f 2 unitVol) (he : MemLp e 2 unitVol) :
    cross f m e = ∫ x, f x * dev m e x ∂unitVol := by
  have h := dev_orth hm (fun j => m * rise f m j) he
  have i1 : Integrable (fun x => f x * dev m e x) unitVol := hf.integrable_mul (dev_memLp hm he)
  have i2 : Integrable (fun x => av m f x * dev m e x) unitVol :=
    (av_memLp hm f).integrable_mul (dev_memLp hm he)
  have h' : ∫ x, av m f x * dev m e x ∂unitVol = 0 := h
  rw [← sub_zero (∫ x, f x * dev m e x ∂unitVol), ← h', ← integral_sub i1 i2, cross]
  congr 1; ext x; simp only [dev]; ring

/-- The part that is the same for all m. -/
def base (f g : ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  ∫ x, (g x ^ 2 - f x ^ 2) ∂unitVol - 2 * ((∑ i, (g (X i) - f (X i))) / n)

/-- **The identity.** -/
theorem crit_eq (hf : UnitH1 f f') (hm : 0 < m) {X : Fin n → ℝ} (hX : Inside X) :
    splineCrit J m X = lossAt f m X + base f (splinePilot J X) X +
      2 * cross f m (fun x => splinePilot J X x - f x) + 2 * rho f m (fun x => splinePilot J X x - f x) X := by
  have hfL : MemLp f 2 unitVol := hf.memLp.restrict _
  have hg : MemLp (splinePilot J X) 2 unitVol := by rw [pilot_eq]; exact hatSum_memLp J _
  set g := splinePilot J X
  set e : ℝ → ℝ := fun x => g x - f x with hed
  have he : MemLp e 2 unitVol := hg.sub hfL
  have hH := hist_memLp hm X
  rw [cross_eq hm hfL he, rho, lossAt_unit hf hm hX, splineCrit, ii_eq]
  have i1 : Integrable (fun x => (hist (1 / m) 0 X x - f x) ^ 2) unitVol := (hH.sub hfL).integrable_sq
  have i2 : Integrable (fun x => g x ^ 2 - f x ^ 2) unitVol := hg.integrable_sq.sub hfL.integrable_sq
  have i3 : Integrable (fun x => hist (1 / m) 0 X x * e x) unitVol := hH.integrable_mul he
  have i4 : Integrable (fun x => (hist (1 / m) 0 X x - f x) ^ 2 + (g x ^ 2 - f x ^ 2)) unitVol :=
    i1.add i2
  have h1 : ∫ x, (hist (1 / m) 0 X x - g x) ^ 2 ∂unitVol =
      ∫ x, (hist (1 / m) 0 X x - f x) ^ 2 ∂unitVol + ∫ x, (g x ^ 2 - f x ^ 2) ∂unitVol -
        2 * ∫ x, hist (1 / m) 0 X x * e x ∂unitVol := by
    rw [← integral_add i1 i2, ← integral_const_mul, ← integral_sub i4 (i3.const_mul 2)]
    congr 1; ext x; simp only [hed]; ring
  have h2 : (∑ i, dev m e (X i)) / n = (∑ i, e (X i)) / n - (∑ i, av m e (X i)) / n := by
    simp only [dev, Finset.sum_sub_distrib]; ring
  rw [h1, hist_pair hm hX he, h2, base]
  ring

end OracleCount.RegularSecond.Spline
