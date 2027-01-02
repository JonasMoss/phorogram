module
public import FactorFour.Main
public import FactorFour.Exists
import Mathlib.Tactic

/-! The hypotheses hold for every linear density 1 + a (2x-1) with 0 < a < 1, every number of
bins k ≥ 2 and every width 0 < w < 1/k. The best cuts are equally spaced. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot Information
variable {k n : ℕ} {w a : ℝ} {t : Fin (k+1) → ℝ}

def tilt (a x : ℝ) : ℝ := 1 + a*(2*x-1)

theorem tilt_int (a l r : ℝ) : (∫ x in l..r, tilt a x) = (r-l)*(1+a*(l+r-1)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x + a*(x^2-x))
    (f' := tilt a) (fun x _ => ?_) (Continuous.intervalIntegrable (by unfold tilt; fun_prop) _ _)]
  · ring
  · convert (hasDerivAt_id' x).add ((((hasDerivAt_pow 2 x).sub (hasDerivAt_id' x))).const_mul a)
      using 1
    unfold tilt; norm_num

theorem tilt_sq (a : ℝ) : (∫ x in (0:ℝ)..1, tilt a x^2) = 1 + a^2/3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => x + 2*a*(x^2-x) + a^2*(4/3*x^3-2*x^2+x))
    (f' := fun x => tilt a x^2) (fun x _ => ?_)
    (Continuous.intervalIntegrable (by unfold tilt; fun_prop) _ _)]
  · ring
  · convert ((hasDerivAt_id' x).add (((hasDerivAt_pow 2 x).sub (hasDerivAt_id' x)).const_mul (2*a))).add
      (((((hasDerivAt_pow 3 x).const_mul (4/3)).sub ((hasDerivAt_pow 2 x).const_mul 2)).add
        (hasDerivAt_id' x)).const_mul (a^2)) using 1
    unfold tilt; norm_num; ring

theorem tilt_density' (h : |a| < 1) : Density (tilt a) := by
  have h := abs_lt.mp h
  refine ⟨ContDiff.contDiffOn (by unfold tilt; fun_prop),fun x hx => ?_,?_⟩
  · unfold tilt
    rcases le_total 0 a with h0 | h0 <;> nlinarith [hx.1,hx.2]
  · rw [tilt_int]; ring

theorem tilt_density (h0 : 0 < a) (h1 : a < 1) : Density (tilt a) :=
  tilt_density' (by rwa [abs_of_pos h0])

theorem tilt_loss' (h : |a| < 1) (hw : 0 < w) (ht : t ∈ Cuts k w) :
    loss (tilt a) (average (tilt a) t) = a^2/3 * ∑ i, width t i^3 := by
  rw [average_loss (tilt_density' h) hw ht,tilt_sq,sub_eq_iff_eq_add,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  let g := fun j => t j + a*(t j^2-t j) + (a*(t j^2-t j) + a^2*(4/3*t j^3-2*t j^2+t j))
  have hs : ∀ i, a^2/3*width t i^3 + mass (tilt a) t i^2/width t i = g i.succ - g i.castSucc := by
    intro i
    have := width_pos hw ht i
    have e : mass (tilt a) t i = width t i*(1+a*(t i.castSucc + t i.succ-1)) := tilt_int _ _ _
    rw [e]
    have : (width t i*(1+a*(t i.castSucc + t i.succ-1)))^2/width t i =
        width t i*(1+a*(t i.castSucc + t i.succ-1))^2 := by field_simp
    rw [this]
    unfold width g
    ring
  simp only [hs]
  rw [sum_steps]
  simp only [g,ht.1,ht.2.1]
  ring

theorem tilt_loss (h0 : 0 < a) (h1 : a < 1) (hw : 0 < w) (ht : t ∈ Cuts k w) :
    loss (tilt a) (average (tilt a) t) = a^2/3 * ∑ i, width t i^3 :=
  tilt_loss' (by rwa [abs_of_pos h0]) hw ht

/-- Equally spaced cuts. -/
def even (k : ℕ) (j : Fin (k+1)) : ℝ := (j:ℕ)/(k:ℝ)

theorem even_step (_ : 0 < k) (i : Fin k) : even k i.succ - even k i.castSucc = 1/k := by
  unfold even; simp; ring

/-- The second derivative of the loss at equal bins. -/
theorem tilt_second (h1 : |a| < 1) (hk : 0 < k) (hw : 0 < w) (hw' : w < 1/k)
    {v : Fin (k+1) → ℝ} (hv0 : v 0 = 0) (hv1 : v (Fin.last k) = 0) :
    iteratedDeriv 2 (fun r : ℝ => loss (tilt a) (average (tilt a) (even k + r • v))) 0 =
      a^2/3*∑ i : Fin k, 6*(1/k)*(v i.succ - v i.castSucc)^2 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have e0 : even k 0 = 0 := by simp [even]
  have e1 : even k (Fin.last k) = 1 := by simp [even,hk'.ne']
  let d := fun i : Fin k => v i.succ - v i.castSucc
  obtain ⟨ρ,hρ,hn⟩ := near_cuts e0 e1 fun i => by rw [even_step hk]; exact hw'
  have hev : (fun r : ℝ => loss (tilt a) (average (tilt a) (even k + r • v))) =ᶠ[𝓝 0]
      fun r => a^2/3*∑ i, (1/k + r*d i)^3 := by
    have hz : Tendsto (fun r : ℝ => ‖r • v‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun r : ℝ => ‖r • v‖ := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hz.eventually_lt_const hρ] with r hr
    have hm := hn (r • v) (Moves.smul ⟨hv0,hv1⟩ r) hr
    rw [tilt_loss' h1 hw hm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have := even_step hk i
    rw [← this]
    simp only [width,Pi.add_apply,Pi.smul_apply,smul_eq_mul,d]
    ring
  have d1 : deriv (fun r : ℝ => a^2/3*∑ i, (1/k + r*d i)^3) =
      fun r => a^2/3*∑ i, 3*(1/k + r*d i)^2*d i := by
    funext r
    refine (HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ => ?_)).deriv
    simpa using (((hasDerivAt_id' r).mul_const (d i)).const_add (1/(k:ℝ))).fun_pow 3
  have d2 : deriv (fun r : ℝ => a^2/3*∑ i, 3*(1/k + r*d i)^2*d i) 0 =
      a^2/3*∑ i, 6*(1/k)*d i^2 := by
    refine (HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun i _ => ?_)).deriv
    convert ((((((hasDerivAt_id' (0:ℝ)).mul_const (d i)).const_add (1/(k:ℝ))).pow 2).const_mul
      3).mul_const (d i)) using 1
    simp; ring
  rw [hev.iteratedDeriv_eq 2]
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  rw [d1,d2]

/-- The slope may have either sign. -/
theorem tilt_best' (h0 : a ≠ 0) (h1 : |a| < 1) (hk : 0 < k) (hw : 0 < w) (hw' : w < 1/k) :
    BestCuts (tilt a) k w (even k) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have e0 : even k 0 = 0 := by simp [even]
  have e1 : even k (Fin.last k) = 1 := by simp [even,hk'.ne']
  have hs : even k ∈ Cuts k w := ⟨e0,e1,fun i => by rw [even_step hk]; exact hw'.le⟩
  have hl : loss (tilt a) (average (tilt a) (even k)) = a^2/3*(k*(1/k)^3) := by
    rw [tilt_loss' h1 hw hs]
    simp only [width,even_step hk,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine ⟨e0,e1,fun i => by rw [even_step hk]; exact hw',fun t ht hne => ?_,fun v hv0 hv1 hv => ?_⟩
  · rw [hl,tilt_loss' h1 hw ht]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have hex : ∃ i, width t i ≠ 1/k := by
      by_contra! h
      apply hne
      funext j
      induction j using Fin.induction with
      | zero => rw [ht.1,e0]
      | succ i hi =>
        have a := h i
        have b := even_step hk i
        unfold width at a; linarith
    have hid (l : ℝ) : l^3 - (3*l*(1/k)^2 - 2*(1/k)^3) = (l-1/k)^2*(l+2*(1/k)) := by ring
    have hsum : ∑ i, width t i = 1 := by
      have := sum_steps t
      rw [ht.1,ht.2.1,sub_zero] at this
      exact this
    have hlow : ∑ i : Fin k, (3*width t i*(1/k)^2 - 2*(1/k)^3) = (k:ℝ)*(1/k)^3 := by
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,hsum,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp; ring
    rw [← hlow]
    obtain ⟨i,hi⟩ := hex
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ i,?_⟩
    · have := width_pos hw ht j
      have h2 : 0 ≤ (width t j-1/k)^2*(width t j+2*(1/k)) := by positivity
      linarith [hid (width t j)]
    · have := width_pos hw ht i
      have h2 : 0 < (width t i-1/k)^2*(width t i+2*(1/k)) := by
        have := sq_pos_of_ne_zero (sub_ne_zero.mpr hi); positivity
      linarith [hid (width t i)]
  · rw [tilt_second h1 hk hw hw' hv0 hv1]
    let d := fun i : Fin k => v i.succ - v i.castSucc
    have hex : ∃ i, d i ≠ 0 := by
      by_contra! h
      apply hv
      funext j
      induction j using Fin.induction with
      | zero => exact hv0
      | succ i hi =>
        have a := h i
        have b : v i.castSucc = 0 := hi
        change v i.succ = 0
        unfold d at a; linarith
    obtain ⟨i,hi⟩ := hex
    refine mul_pos (by positivity) (Finset.sum_pos' (fun j _ => by positivity)
      ⟨i,Finset.mem_univ i,by positivity⟩)

theorem tilt_best (h0 : 0 < a) (h1 : a < 1) (hk : 0 < k) (hw : 0 < w) (hw' : w < 1/k) :
    BestCuts (tilt a) k w (even k) := tilt_best' h0.ne' (by rwa [abs_of_pos h0]) hk hw hw'

/-- The tolerance 1/(n+1) is small enough. -/
theorem tolerance : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (1/((n:ℝ)+1))) atTop (𝓝 0) := by
  have hz : Tendsto (fun n : ℕ => 1/widthScale n) atTop (𝓝 0) := scale_top.const_div_atTop 1
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hz
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : 0 < widthScale n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  rw [scale_sq,mul_one_div,div_le_div_iff₀ (by positivity) hs,← scale_cube n]
  nlinarith

/-- **An example with every hypothesis verified.** For the density 1 + a (2x-1), 0 < a < 1, and
k ≥ 2 bins of width at least w < 1/k there are measurable fits with training score within 1/(n+1)
of the best, and their gap is asymptotically four times the extra loss. -/
theorem tilt_factor_four (h0 : 0 < a) (h1 : a < 1) (hk : 2 ≤ k) (hw : 0 < w) (hw' : w < 1/k) :
    ∃ (T : ∀ n, (Fin n → ℝ) → Fin (k+1) → ℝ) (m : ℝ), 0 < m ∧
      (∀ n : ℕ, Fits w (1/((n:ℝ)+1)) (T n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (meanLoss (tilt a) (T n) - a^2/(3*k^2))) atTop (𝓝 m) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * meanGap (tilt a) (T n)) atTop (𝓝 (4*m)) := by
  have hk0 : 0 < k := by omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hb := tilt_best h0 h1 hk0 hw hw'
  obtain ⟨m,hm,h⟩ := factor_four (tilt_density h0 h1) hw hk hb
  choose T hT using fun n : ℕ => exists_fits hw hb.mem n (show (0:ℝ) < 1/((n:ℝ)+1) by positivity)
  obtain ⟨r1,r2⟩ := h _ T tolerance hT
  refine ⟨T,m,hm,hT,?_,r2⟩
  have hl : loss (tilt a) (average (tilt a) (even k)) = a^2/(3*k^2) := by
    rw [tilt_loss h0 h1 hw hb.mem]
    simp only [width,even_step hk0,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  rwa [hl] at r1

/-- The hypotheses for two bins, width at least 1/10 and the density 1/2 + x. -/
example : BestCuts (tilt (1/2)) 2 (1/10) (even 2) :=
  tilt_best (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end OracleCount.FactorFour
