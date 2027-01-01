module

public import TameRisk.Fixed.Model
public import SquareRisk.Facts.Good

/-! # The lower bound at a point

`meanBin f n l r` is the mean loss of the fixed bin [l,r]. Let f have the slope d at x. Then all bins that
contain x have a mean loss per unit length of at least c₀ (f(x)|d|)^(2/3) n^(-2/3) in the limit, uniformly
in the bin (`bin_low`). Short bins see a line, and long bins have too much bias. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk.Fixed
open GeneralPilot hiding bias
open SharpRisk JumpRisk FrequencyRule RoughRisk SquareRisk SquareRisk.Block

variable {f : ℝ → ℝ} {d x δ ε l r : ℝ} {n : ℕ}

/-- The mean loss of a bin that is fixed before the data. -/
def meanBin (f : ℝ → ℝ) (n : ℕ) (l r : ℝ) : ℝ :=
  bias f l r + (prim f r - prim f l) * (1 - (prim f r - prim f l)) / n / (r - l)

variable (h : LDens f)
include h

theorem loc : Facts.Loc f := ⟨h.meas, fun _ _ => h.two.intervalIntegrable⟩

theorem mass_mem (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) : prim f r - prim f l ∈ Icc (0:ℝ) 1 := by
  have h1 := h.prim_mem ⟨hl, hlr.trans hr⟩
  have h2 := h.prim_mem ⟨hl.trans hlr, hr⟩
  exact ⟨sub_nonneg.mpr (h.mono hlr), by linarith [h1.1, h2.2]⟩

theorem meanBin_nonneg (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) : 0 ≤ meanBin f n l r := by
  have h1 := mass_mem h hl hlr hr
  have h2 := mul_nonneg h1.1 (sub_nonneg.mpr h1.2)
  have h3 := sub_nonneg.mpr hlr
  have h4 := bias_nonneg (f := f) hlr
  unfold meanBin; positivity

/-- The mass of short bins that contain x. -/
theorem mass_near (hd : SlopeAt f x d) (hε : 0 < ε) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ l, l ≤ x → x ≤ l+L → |prim f (l+L) - prim f l - f x * L| ≤ ε*L := by
  have h0 : Tendsto (fun L : ℝ => (2 + 2*d^2) * L^2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun L : ℝ => (2 + 2*d^2) * L^2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hd.eventually (gt_mem_nhds one_pos), self_mem_nhdsWithin,
    h0.eventually_lt_const (by positivity : 0 < ε^2)] with L h1 (hL : 0 < L) h2 l hl hr
  rw [div_lt_one (by positivity)] at h1
  have i1 (a b : ℝ) : IntervalIntegrable (fun y => (f y - lineAt f x d y)^2) volume a b :=
    cell_line_int h x d a b
  have e : ∫ y in (x-L)..(x+L), (f y - f x - d*(y-x))^2 =
      ∫ y in (x-L)..(x+L), (f y - lineAt f x d y)^2 := by simp only [lineAt, sub_sub]
  have h3 : ∫ y in l..(l+L), (f y - lineAt f x d y)^2 ≤ L^3 := by
    rw [e] at h1
    exact (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_of_all _ fun _ => sq_nonneg _) (i1 _ _)).trans h1.le
  have h4 := sq_pert (w := f) (u := fun _ => f x) (v := lineAt f x d) (h.sq_int (f x) _ _)
    (i1 l (l+L)) (by linarith) one_pos (e := |d| * L) fun y hy => by
      rw [lineAt, sub_add_cancel_left, abs_neg, abs_mul]
      refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg d) <;>
        linarith [hy.1, hy.2]
  rw [h.sq_dist (by linarith : l < l+L), add_sub_cancel_left, mul_pow, sq_abs] at h4
  have h5 : 0 ≤ bias f l (l+L) := bias_nonneg (by linarith)
  have h6 : (prim f (l+L) - prim f l - f x * L)^2 / L ≤ (2 + 2*d^2) * L^2 * L := by
    norm_num at h4; nlinarith
  rw [div_le_iff₀ hL] at h6
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ (2 + 2*d^2) * L^2 * L^2 := by linarith
    _ ≤ ε^2 * L^2 := by gcongr
    _ = _ := by ring

/-- **The mean loss near x**, uniformly in the bins that contain x. -/
theorem bin_low (hd : SlopeAt f x d) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ l r, 0 ≤ l → l ≤ x → x < r → r ≤ 1 →
      fixedC * (f x*|d|)^(2/3:ℝ) - δ ≤ (n:ℝ)^(2/3:ℝ) * (meanBin f n l r / (r-l)) := by
  set A := fixedC * (f x*|d|)^(2/3:ℝ) with hA
  have hb := h.nonneg x
  have hA0 : 0 ≤ A := mul_nonneg fixedC_nonneg (by positivity)
  rcases hA0.eq_or_lt with h0 | h0
  · refine Eventually.of_forall fun n l r hl hx hx' hr => ?_
    have h1 := meanBin_nonneg h (n := n) hl (hx.trans hx'.le) hr
    have h2 : 0 < r-l := by linarith
    have h3 : 0 ≤ (n:ℝ)^(2/3:ℝ) * (meanBin f n l r / (r-l)) := by positivity
    linarith
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [hA, abs_zero, mul_zero, Real.zero_rpow (by norm_num), mul_zero] at h0
    exact h0.false
  have hb0 : 0 < f x := by
    refine hb.lt_of_ne fun h1 => ?_
    rw [hA, ← h1, zero_mul, Real.zero_rpow (by norm_num), mul_zero] at h0
    exact h0.false
  have hd2 : 0 < d^2 := by positivity
  let η := min (1/4) (δ/(2*A))
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1/4 := min_le_left _ _
  have hη2 : 2*η*A ≤ δ := by
    calc _ ≤ 2*(δ/(2*A))*A := by gcongr; exact min_le_right _ _
      _ = δ := by field_simp
  have hsmall : ∀ᶠ L : ℝ in 𝓝[>] 0, L < η/(2*f x) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  obtain ⟨ρ, hρ, hρ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((Facts.bias_ge hd (loc h) (t := (1-2*η)*(d^2/12)) (by nlinarith)).and
      ((mass_near h hd (by positivity : 0 < η*f x)).and hsmall))
  have hρ : 0 < ρ := hρ
  set t := (1-2*η)*(d^2/12)
  have ht : 0 < t := mul_pos (by linarith) (by positivity)
  have hlong : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (t*(ρ/2)^3)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (by positivity)
  filter_upwards [hlong.eventually_ge_atTop A, eventually_gt_atTop 0] with n h1 hn l r hl hx hx' hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < r-l := by linarith
  have hp := mass_mem h hl (hx.trans hx'.le) hr
  rcases lt_or_ge (r-l) ρ with h2 | h2
  · -- short bins see a line
    obtain ⟨a1, a2, a3⟩ := hρ' ⟨hL, h2⟩
    have a1 := a1 l hx (by linarith)
    have a2 := abs_le.mp (a2 l hx (by linarith))
    rw [add_sub_cancel] at a1 a2
    rw [lt_div_iff₀ (by positivity)] at a3
    set p := prim f r - prim f l
    set L := r-l
    have a4 : (1-η)*(f x*L) ≤ p := by linarith
    have a5 : p ≤ η := by nlinarith [mul_pos hb0 hL]
    have a6 : (1-2*η)*(f x*L) ≤ p*(1-p) := by
      have := mul_le_mul a4 (by linarith : 1-η ≤ 1-p) (by linarith) hp.1
      nlinarith [mul_pos hb0 hL, mul_nonneg (sq_nonneg η) (mul_pos hb0 hL).le]
    have a7 : (1-2*η) * (d^2*L^2/12 + f x/(n*L)) ≤ meanBin f n l r / L := by
      have e : (1-2*η) * (d^2*L^2/12 + f x/(n*L)) =
          (t*L^3 + (1-2*η)*(f x*L)/n/L)/L := by simp only [t]; field_simp
      rw [e]; unfold meanBin
      gcongr
    let s := (n:ℝ)^(1/3:ℝ)
    have hs : 0 < s := by positivity
    have s2 : (n:ℝ)^(2/3:ℝ) = s^2 := by
      simp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
    have s3 : (n:ℝ) = s^3 := by
      simp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
    have a8 := line_low hb (mul_pos hs hL) d
    have a9 : s^2 * (d^2*L^2/12 + f x/(n*L)) = d^2*(s*L)^2/12 + f x/(s*L) := by
      rw [s3]; field_simp
    rw [s2]
    calc A - δ ≤ (1-2*η)*A := by linarith
      _ ≤ (1-2*η)*(s^2 * (d^2*L^2/12 + f x/(n*L))) := by
        rw [a9]; exact mul_le_mul_of_nonneg_left a8 (by linarith)
      _ = s^2 * ((1-2*η) * (d^2*L^2/12 + f x/(n*L))) := by ring
      _ ≤ _ := by gcongr
  · -- long bins have a large bias
    have b1 := (hρ' (⟨by positivity, by linarith⟩ : ρ/2 ∈ Ioo 0 ρ)).1 (max l (x-ρ/2))
      (max_le hx (by linarith)) (by linarith [le_max_right l (x-ρ/2)])
    have b2 : max l (x-ρ/2) + ρ/2 ≤ r := by
      rw [← le_sub_iff_add_le]; exact max_le (by linarith) (by linarith)
    have b3 := b1.trans (h.bias_part (le_max_left _ _) (by linarith) b2)
    have b4 : t*(ρ/2)^3 ≤ meanBin f n l r := by
      have := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
      exact b3.trans (le_add_of_nonneg_right (by positivity))
    have b5 : meanBin f n l r ≤ meanBin f n l r / (r-l) :=
      le_div_self ((by positivity : 0 ≤ t*(ρ/2)^3).trans b4) hL (by linarith)
    have b6 : (n:ℝ)^(2/3:ℝ) * (t*(ρ/2)^3) ≤ (n:ℝ)^(2/3:ℝ) * (meanBin f n l r / (r-l)) := by
      gcongr; exact b4.trans b5
    linarith

end OracleCount.TameRisk.Fixed
