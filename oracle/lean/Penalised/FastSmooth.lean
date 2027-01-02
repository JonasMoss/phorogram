module
public import Penalised.FastExpectation
import Mathlib.Tactic

/-! Uniform smoothing after selection. All residuals here are in twice-KL units. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {D : Bins} {w a A r : ℝ} {f g : ℝ → ℝ}

def blend (n : ℕ) (x : ℝ) := (1-1/(n:ℝ))*x + 1/n

def smoothed (X : Fin n → ℝ) (D : Bins) (t : ℝ) := blend n (histogram X D t)

abbrev dev (x y : ℝ) := Bias.residual (Bias.phi 0) (Bias.psi 0) x y

def smoothDev (f : ℝ → ℝ) (X : Fin n → ℝ) (D : Bins) :=
  ∑ e ∈ D, ∫ t in e.1..e.2, dev (f t) (blend n (sampleHeight X e.1 e.2))

theorem dev_formula {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    dev x y = 2*(x*log (x/y)-x+y) := by
  simp only [dev,Bias.residual,Bias.phi,Bias.psi,↓reduceIte,log_div hx.ne' hy.ne']
  ring

theorem dev_nn {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ dev x y := by
  simpa using Bias.curvature (a := 0) le_rfl hx hy (k := 0) (fun z hz =>
    rpow_nonneg ((lt_min hx hy).trans_le hz.1).le _)

theorem dev_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    dev x y ≤ 2*(x-y)^2/y := by
  rw [dev_formula hx hy]
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hy)) hx.le
  field_simp at hh ⊢
  linarith [mul_le_mul_of_nonneg_left hh hx.le]

theorem blend_floor (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) : 1/(n:ℝ) ≤ blend n x := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr
    ((div_le_one (zero_lt_one.trans_le h)).mpr h)) hx)

theorem blend_dev (hn : 2 ≤ n) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    dev x (blend n y) ≤ dev x y + (4*x+2)/n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  have hz := (by positivity : 0 < 1/(n:ℝ)).trans_le (blend_floor hn hy.le)
  have hlog : log (y/blend n y) ≤ 2/n := by
    refine (log_le_sub_one_of_pos (div_pos hy hz)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hz]
    unfold blend
    field_simp
    nlinarith
  rw [dev_formula hx hz,dev_formula hx hy,log_div hx.ne' hz.ne',log_div hx.ne' hy.ne']
  rw [log_div hy.ne' hz.ne'] at hlog
  have ht := mul_le_mul_of_nonneg_left hlog hx.le
  have hle : blend n y ≤ y + 1/n := add_le_add_left
    (mul_le_of_le_one_left hy.le (sub_le_self _ (by positivity))) _
  simp only [div_eq_mul_inv] at ht hle ⊢
  linarith

theorem dev_cont (hf : Continuous f) (y : ℝ) : Continuous (fun t => dev (f t) y) :=
  (((Bias.phi_cont (a := 0) le_rfl).comp hf).sub continuous_const).sub
    (continuous_const.mul (hf.sub continuous_const))

theorem smooth_lower (hf : Dens f g) (hs : Slopes f a A) (ha : 0 < a)
    (hn : 2 ≤ n) (hD : FreePartition D) (d : ℝ) :
    Bias.scaledBias f 0 d D ≤ d^2*smoothDev f X D := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro e he
  have ho := hD.proper e he
  have hw := sub_pos.mpr ho.2.1
  have hy : 0 < Bias.avg f e := div_pos
    ((mul_pos ha hw).trans_le (hs _ _ ho.1 ho.2.1.le ho.2.2).1) hw
  have hx := div_nonneg (mass_bounds X e.1 e.2).1 hw.le
  have hz := (by positivity : 0 < 1/(n:ℝ)).trans_le (blend_floor hn hx)
  unfold dev
  rw [Bias.decomposition hf.cont ((Bias.phi_cont le_rfl).comp hf.cont) ho]
  exact le_add_of_nonneg_right (mul_nonneg hw.le (dev_nn hy hz))

theorem smooth_good (hf : Dens f g) (hs : Slopes f a A) (ha : 0 < a)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t) (hn : 2 ≤ n)
    (hr : r ≤ 1/2) (hx : Relative f X w r) (hD : Valid w D) :
    smoothDev f X D ≤ realized 0 f X D + 6/n ∧
    realized 0 f X D ≤ (4/a)*histLoss f X D := by
  let R := fun e : ℝ × ℝ => ∫ t in e.1..e.2, dev (f t) (sampleHeight X e.1 e.2)
  let F := fun t => (4*f t+2)/n
  have hc : Continuous F := by unfold F; have := hf.cont; fun_prop
  have hpos (e) (he : e ∈ D) : a/2 ≤ sampleHeight X e.1 e.2 := by
    obtain ⟨hl,hlr,hu⟩ := hD.1.proper e he
    have hw := sub_pos.mpr hlr
    have hm := (hs _ _ hl hlr.le hu).1
    have hrel := (abs_le.mp ((hx _ _ hl hu (hD.2 _ he)).trans hr)).1
    unfold sampleHeight
    rw [le_div_iff₀ hw]
    have hle := (le_div_iff₀ ((mul_pos ha hw).trans_le hm)).mp
      (show 1/2 ≤ sampleMass X e.1 e.2/(prim f e.2-prim f e.1) by linarith)
    linarith
  constructor
  · have eq : (∑ e ∈ D, ∫ t in e.1..e.2, F t) = 6/n := by
      rw [sum_integral_eq hD.1 (hc.intervalIntegrable _ _)]
      unfold F
      rw [intervalIntegral.integral_div,intervalIntegral.integral_add
        ((hf.cont.intervalIntegrable _ _).const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul,hf.mass,intervalIntegral.integral_const]
      norm_num
    rw [← eq,realized,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e he
    have ho := hD.1.proper e he
    have ht := (dev_cont hf.cont (sampleHeight X e.1 e.2)).intervalIntegrable (μ := volume) e.1 e.2
    have hi := hc.intervalIntegrable (μ := volume) e.1 e.2
    change _ ≤ R e + _
    unfold R
    rw [← intervalIntegral.integral_add ht hi]
    exact intervalIntegral.integral_mono_on ho.2.1.le
      ((dev_cont hf.cont _).intervalIntegrable _ _) (ht.add hi) fun t ht' =>
        blend_dev hn (hp t (Icc_subset_Icc ho.1 ho.2.2 ht')) (by linarith [hpos e he])
  rw [hD.1.histLoss_cont X hf.cont,lossOf,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  have ho := hD.1.proper e he
  have hy := hpos e he
  have hy' : 0 < sampleHeight X e.1 e.2 := by linarith
  unfold binLossOf
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ho.2.1.le ((dev_cont hf.cont _).intervalIntegrable _ _)
    ((continuous_const.mul ((hf.cont.sub continuous_const).pow 2)).intervalIntegrable _ _) ?_
  intro t ht
  refine (dev_le (hp t (Icc_subset_Icc ho.1 ho.2.2 ht)) hy').trans ?_
  rw [div_mul_eq_mul_div]
  field_simp
  nlinarith [sq_nonneg (f t-sampleHeight X e.1 e.2)]

theorem smooth_crude (hf : Dens f g) (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t)
    (hn : 2 ≤ n) (hw : 1 ≤ n*w) (hD : Valid w D) :
    0 ≤ smoothDev f X D ∧ smoothDev f X D ≤
      (2*(∫ t in (0:ℝ)..1, f t^2)+2)*n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  let F := fun t => 2*n*(f t^2+1)
  have hc : Continuous F := by unfold F; have := hf.cont; fun_prop
  have eq : (∑ e ∈ D, ∫ t in e.1..e.2, F t) = (2*(∫ t in (0:ℝ)..1, f t^2)+2)*n := by
    rw [sum_integral_eq hD.1 (hc.intervalIntegrable _ _)]
    have hi : IntervalIntegrable (fun t => f t^2) volume 0 1 :=
      (hf.cont.pow 2).intervalIntegrable _ _
    unfold F
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul]
    ring
  have pt (e) (he : e ∈ D) :
      1/(n:ℝ) ≤ blend n (sampleHeight X e.1 e.2) ∧ blend n (sampleHeight X e.1 e.2) ≤ n := by
    have ht := sub_pos.mpr (hD.1.proper e he).2.1
    have hm := mass_bounds X e.1 e.2
    have hx : 0 ≤ sampleHeight X e.1 e.2 := div_nonneg hm.1 ht.le
    have hy : sampleHeight X e.1 e.2 ≤ n := (div_le_iff₀ ht).mpr
      (hm.2.trans (hw.trans (mul_le_mul_of_nonneg_left (hD.2 e he) hn0.le)))
    have hl : 1/(n:ℝ) ≤ 1 := (div_le_one hn0).mpr (by linarith)
    refine ⟨blend_floor hn hx,?_⟩
    unfold blend
    have hh := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hl)
    rw [sub_mul _ _ (n:ℝ),div_mul_cancel₀ _ hn0.ne'] at hh
    linarith
  rw [← eq]
  constructor
  · apply Finset.sum_nonneg
    intro e he
    have ho := hD.1.proper e he
    exact intervalIntegral.integral_nonneg ho.2.1.le fun t ht =>
      dev_nn (hp t (Icc_subset_Icc ho.1 ho.2.2 ht))
        ((by positivity : 0 < 1/(n:ℝ)).trans_le (pt e he).1)
  apply Finset.sum_le_sum
  intro e he
  have ho := hD.1.proper e he
  refine intervalIntegral.integral_mono_on ho.2.1.le ((dev_cont hf.cont _).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) ?_
  intro t ht
  let y := blend n (sampleHeight X e.1 e.2)
  have hy : 0 < y := (by positivity : 0 < 1/(n:ℝ)).trans_le (pt e he).1
  have hf' := hp t (Icc_subset_Icc ho.1 ho.2.2 ht)
  refine (dev_le hf' hy).trans ?_
  rw [div_le_iff₀ hy]
  have hny : 1 ≤ n*y := by
    rw [mul_comm]
    exact (div_le_iff₀ hn0).mp (pt e he).1
  have hle : y ≤ n := (pt e he).2
  unfold F
  linarith only [mul_le_mul_of_nonneg_right hny (sq_nonneg (f t)),
    mul_le_mul_of_nonneg_right hle hy.le,mul_pos hf' hy]

end OracleCount.Penalised.Extreme.Fast
