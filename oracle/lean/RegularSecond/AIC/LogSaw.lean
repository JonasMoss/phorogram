module
public import RegularSecond.AIC.LogRatio

/-! # The log residual for positive H¹ densities
See oracle/notes/regular-ranking.md sections 14.1 and 15.4. -/
open MeasureTheory Real Filter Set
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}
variable {v : ℝ → ℝ} {A δ : ℝ}

def wave (m : ℕ) (x : ℝ) := Int.fract (m*x) - 1/2

def logResidual (f : ℝ → ℝ) (m : ℕ) (x : ℝ) :=
  log (f x / avg f (1/m) 0 x)

def remainder (f v : ℝ → ℝ) (m : ℕ) (x : ℝ) :=
  f x * (m * logResidual f m x) - v x * wave m x

theorem wave_bound (m : ℕ) (x : ℝ) : |wave m x| ≤ 1 := by
  unfold wave
  rw [abs_le]
  constructor <;> linarith [Int.fract_nonneg ((m:ℝ)*x),Int.fract_lt_one ((m:ℝ)*x)]

theorem measurable_wave (m : ℕ) : Measurable (wave m) :=
  (measurable_fract_mul m).sub_const _

theorem measurable_residual (hf : UnitH1 f f') (m : ℕ) :
    Measurable (logResidual f m) :=
  (hf.measurable.div (measurable_avg f _)).log

private theorem log_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : |x-y| ≤ δ*y) :
    |x * log (x/y) - (x-y)| ≤ δ * |x-y| := by
  have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hx.ne',mul_one] at a
  have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hy)) hx.le
  have e : x*(x/y-1) - (x-y) = |x-y|/y*|x-y| := by
    rw [div_mul_eq_mul_div,← sq,sq_abs]
    field_simp
  rw [abs_of_nonneg (by rw [log_div hx.ne' hy.ne']; linarith)]
  exact (sub_le_sub b (le_refl (x-y))).trans (e.le.trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hy).mpr h) (abs_nonneg _)))

theorem residual_control (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, c ≤ f x) (hd : 0 < δ) (hs : δ ≤ 1) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ Ioc (0:ℝ) 1,
      remainder f v m x ^ 2 ≤ 2*δ^2*v x^2 + 8*fitErr f v m x^2 := by
  obtain ⟨N,h⟩ := heights hf (mul_pos hd hc)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with m hn hm x hx
  have hxc : x ∈ cell (1 / (m:ℝ)) 0 (bin (1 / m) 0 x) := (bin_eq_iff (by positivity)).mp rfl
  obtain ⟨j,hj,e⟩ : ∃ j ∈ Finset.range m, (j:ℤ) = bin (1 / m) 0 x := by
    by_contra z; push Not at z; exact cell_outside hm z hxc hx
  have hu : x ∈ ucell m j := by rw [ucell,e]; exact hxc
  have l : c ≤ avg f (1/m) 0 x := by
    rw [avg_ucell hm hu,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (pr_lower hf hb hm hj)
  have z : |f x - avg f (1/m) 0 x| ≤ δ*avg f (1/m) 0 x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left l hd.le)
    rw [avg_ucell hm hu,abs_sub_comm]
    exact h m hn hm j (Finset.mem_range.mp hj) x hu
  have r := mul_le_mul_of_nonneg_left (log_bound (hc.trans_le (hb x hx)) (hc.trans_le l) z)
    (Nat.cast_nonneg m)
  let E := fitErr f v m x
  have t : |m*(f x - avg f (1/m) 0 x)| ≤ |E| + |v x| := by
    have y : (m:ℝ)*(f x - avg f (1/m) 0 x) = E + v x * wave m x := by
      unfold E fitErr wave; ring
    rw [y]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (wave_bound _ _)
  have i : |remainder f v m x| ≤ δ*|v x| + 2*|E| := by
    rw [abs_mul,Nat.abs_cast] at t
    have g : remainder f v m x =
        m*(f x*logResidual f m x - (f x - avg f (1/m) 0 x)) + E := by
      unfold remainder E fitErr wave; ring
    rw [g]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,Nat.abs_cast,logResidual]
    linarith only [r,mul_le_mul_of_nonneg_left t hd.le,
      mul_le_of_le_one_left (abs_nonneg E) hs]
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) i 2).trans ?_
  change _ ≤ 2*δ^2*v x^2 + 8*E^2
  rw [← sq_abs (v x),← sq_abs E]
  nlinarith [sq_nonneg (δ*|v x| - 2*|E|)]

theorem remainder_small (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Ioc (0:ℝ) 1, c ≤ f x) (h : SlopeL2 v A) (hp : Prim f v)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      IntervalIntegrable (fun x => remainder f v m x ^ 2) volume 0 1 ∧
      (∫ x in (0:ℝ)..1, remainder f v m x ^ 2) ≤ ε := by
  have ha := h.energy_nonneg
  let δ := min 1 (ε/(4*A+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hs : δ ≤ 1 := min_le_left _ _
  have hbnd : 2*δ^2*A ≤ ε/2 := by
    have u : δ*(4*A+1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_right (show δ^2 ≤ δ by nlinarith) ha]
  filter_upwards [residual_control (v := v) hf hc hb hd hs,
    h.wobble_small (by positivity : 0 < ε/40),eventually_gt_atTop 0] with m t u hm
  obtain ⟨i,b⟩ := fitErr_energy h hp hf.measurable hm
  have iv : IntervalIntegrable (fun x => v x ^ 2) volume 0 1 := h.sq.integrable_sq.intervalIntegrable
  have im := (iv.const_mul (2*δ^2)).add (i.const_mul 8)
  have meas : Measurable (remainder f v m) :=
    (hf.measurable.mul ((measurable_residual hf m).const_mul _)).sub (h.meas.mul (measurable_wave m))
  have ir : IntervalIntegrable (fun x => remainder f v m x ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at im ⊢
    refine im.mono' (meas.pow_const 2).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun x hx => by
      simpa only [norm_of_nonneg (sq_nonneg _)] using t x hx)
  refine ⟨ir,le_trans (intervalIntegral.integral_mono_on_of_le_Ioo
    zero_le_one ir im fun x hx => t x ⟨hx.1,hx.2.le⟩) ?_⟩
  rw [intervalIntegral.integral_add (iv.const_mul _) (i.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    show (∫ x in (0:ℝ)..1, v x ^ 2) = A by rw [intervalIntegral.integral_of_le zero_le_one,h.energy]]
  unfold wobble at u
  linarith

end OracleCount.RegularSecond.AIC.LogScore
