module

public import GridH1.GridForce
public import H1Counts.Split

/-! A two-piece competitor. Only mean slope control on the replaced
interval is used. All masses are in probability units. -/
open MeasureTheory Set intervalIntegral
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {n : ℕ} {X : Fin n → ℝ} {f g p : ℝ → ℝ} {l t r a c z w D : ℝ}

def runMean (f : ℝ → ℝ) (l r : ℝ) := (prim f r - prim f l)/(r-l)

private theorem mean_point (hf : Continuous f) (hlt : l < t) :
    ∃ x ∈ Ioo l t, f x = runMean f l t :=
  exists_hasDerivAt_eq_slope (prim f) f hlt (prim_cont hf).continuousOn
    fun x _ => prim_deriv hf x

theorem run_mean_gap (hf : Dens f g) (hs : NearSlope g a l r)
    (hlt : l < t) (htr : t < r) :
    |runMean f t r - runMean f l t - a*(r-l)/2| ≤ |a| *(r-l)/4 := by
  have hlr := hlt.trans htr
  have h := hf.chord_slope hs hlt htr
  have fac : 0 < (t-l)*(r-t)/(r-l) :=
    div_pos (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr htr)) (sub_pos.mpr (hlt.trans htr))
  have e : chordDev f l t r - a*((t-l)*(r-t))/2 =
      (t-l)*(r-t)/(r-l)*(runMean f t r - runMean f l t - a*(r-l)/2) := by
    unfold runMean chordDev
    field_simp
    ring
  rw [e,abs_mul,abs_of_pos fac] at h
  apply le_of_mul_le_mul_left _ fac
  exact h.trans_eq (by field_simp)

theorem run_mean_osc (hf : Dens f g) (hs : NearSlope g a l r)
    {u v : ℝ} (hu : l ≤ u) (hv : v ≤ r) (huv : u < v) :
    ∀ x ∈ Ioo u v, |2*(runMean f u v - f x)| ≤ 4*(|a| *(r-l)) := by
  have hlr := hu.trans (huv.le.trans hv)
  have step {x y : ℝ} (hx : l ≤ x) (hxy : x ≤ y) (hy : y ≤ r) :
      |f y - f x| ≤ 2*(|a| *(r-l)) := by
    rw [hf.ftc]
    refine (abs_integral_le_integral_abs hxy).trans
      ((integral_mono_interval hx hxy hy (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (hf.int l r).abs).trans ?_)
    have h := integral_mono_on hlr (hf.int l r).abs
      ((hf.dev_int a l r).add (intervalIntegrable_const (c := |a|))) (fun x _ => by
        simpa using abs_sub_le (g x) a 0)
    rw [intervalIntegral.integral_add (hf.dev_int a l r) intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul] at h
    unfold NearSlope at hs
    linarith [mul_nonneg (abs_nonneg a) (sub_nonneg.mpr hlr)]
  obtain ⟨y,hy,e⟩ := mean_point hf.cont huv
  intro x hx
  rw [← e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rcases le_total x y with h|h
  · linarith only [step (hu.trans hx.1.le) h (hy.2.le.trans hv)]
  rw [abs_sub_comm]
  linarith only [step (hu.trans hy.1.le) h (hx.2.le.trans hv)]

theorem run_side (hf : Continuous f) (hlr : l < r)
    (hi : IntervalIntegrable p volume l r)
    (hj : IntervalIntegrable (fun x => (p x - f x)^2) volume l r)
    (hd : 0 ≤ D) (osc : ∀ x ∈ Ioo l r, |2*(runMean f l r - f x)| ≤ 4*D)
    (he : (∫ x in l..r, |p x - c|) ≤ |a| *w^2/2048)
    (hm : (∫ x in l..r, p x) = sampleMass X l r + z) :
    binLossOf f X l r + 2*(sampleHeight X l r - runMean f l r)*z -
      4*D*(|a| *w^2/2048) ≤ ∫ x in l..r, (p x - f x)^2 := by
  let b := sampleHeight X l r
  let k := 2*(b-runMean f l r)
  have i1 : IntervalIntegrable (fun x => (f x - b)^2) volume l r := by
    exact ((hf.sub continuous_const).pow 2).intervalIntegrable _ _
  have i2 := (hi.sub (intervalIntegrable_const (c := b))).const_mul k
  have i3 := ((intervalIntegrable_const (μ := volume) (a := l) (b := r) (c := runMean f l r)).sub
    (hf.intervalIntegrable l r)).const_mul (2*(c-b))
  have i4 := (hi.sub (intervalIntegrable_const (c := c))).abs.const_mul (4*D)
  have hp := integral_mono_on_of_le_Ioo hlr.le (((i1.add i2).add i3).sub i4) hj (by
    intro x hx
    dsimp only [k]
    have h := mul_le_mul_of_nonneg_right (osc x hx) (abs_nonneg (p x-c))
    rw [← abs_mul] at h
    linarith only [neg_le_abs (2*(runMean f l r-f x)*(p x-c)),h,sq_nonneg (p x-b)])
  have eq : (∫ x in l..r, runMean f l r - f x) = 0 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul,← prim_sub hf,runMean,mul_div_cancel₀ _ (sub_pos.mpr hlr).ne',
      sub_self]
  rw [intervalIntegral.integral_sub ((i1.add i2).add i3) i4,intervalIntegral.integral_add (i1.add i2) i3,intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,eq,intervalIntegral.integral_sub hi intervalIntegrable_const,
    hm,intervalIntegral.integral_const,smul_eq_mul] at hp
  have hb : (r-l)*b = sampleMass X l r := mul_div_cancel₀ _ (sub_pos.mpr hlr).ne'
  rw [hb,add_sub_cancel_left] at hp
  change binLossOf f X l r + k*z - _ ≤ _
  unfold binLossOf
  unfold b at hp
  linarith only [hp,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*D)]

theorem run_height_close (hlr : l < r) (hi : IntervalIntegrable p volume l r)
    (hw : 0 < w) (hw' : w ≤ r-l)
    (osc : ∀ x ∈ Ioo l r, |p x - c| ≤ |a| *w/2048)
    (hm : (∫ x in l..r, p x) = sampleMass X l r + z)
    (hz : |z| ≤ |a| *w^2/16) :
    |sampleHeight X l r - c| ≤ |a| *w/12 := by
  have hl := integral_mono_on_of_le_Ioo hlr.le
    (intervalIntegrable_const (c := c-|a| *w/2048)) hi
    (fun x hx => by linarith only [(abs_le.mp (osc x hx)).1])
  have hu := integral_mono_on_of_le_Ioo hlr.le hi
    (intervalIntegrable_const (c := c+|a| *w/2048))
    (fun x hx => by linarith only [(abs_le.mp (osc x hx)).2])
  rw [hm,intervalIntegral.integral_const,smul_eq_mul] at hl hu
  have e : sampleHeight X l r*(r-l) = sampleMass X l r := by
    rw [sampleHeight,div_mul_cancel₀ _ (sub_pos.mpr hlr).ne']
  have hw1 := mul_le_mul_of_nonneg_left hw' (show 0 ≤ |a| *w by positivity)
  have hw2 : 0 ≤ |a| *w^2 := by positivity
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_right _ (sub_pos.mpr hlr) <;>
    linarith only [hl,hu,e,hw1,hw2,(abs_le.mp hz).1,(abs_le.mp hz).2]

private theorem run_gain {x y d : ℝ} (hw : 0 < w) (hd : 2*w ≤ d)
    (hs : 0 < a*z) (hz : |a| *w^2/32 ≤ |z|)
    (hgap : |y-a*d/2| ≤ |a| *d/4) (hx : |x| ≤ |a| *w/6) :
    8*(|a| *d)*(|a| *w^2/2048) < 2*(y-x)*z := by
  have ha : 0 < |a| := abs_pos.mpr (left_ne_zero_of_mul hs.ne')
  have hp : 0 < d := by linarith
  have h1 := mul_le_mul_of_nonneg_left hd (abs_nonneg a)
  have h2 : |a| *d/6*|z| ≤ (y-x)*z := by
    rcases (mul_pos_iff.mp hs) with ⟨a1,z1⟩|⟨a1,z1⟩
    · rw [abs_of_pos z1]
      apply mul_le_mul_of_nonneg_right _ z1.le
      rw [abs_of_pos a1] at h1 hgap hx ⊢
      linarith only [h1,(abs_le.mp hgap).1,(abs_le.mp hx).2]
    · rw [abs_of_neg z1,mul_neg,← neg_mul]
      apply mul_le_mul_of_nonpos_right _ z1.le
      rw [abs_of_neg a1] at h1 hgap hx ⊢
      linarith only [h1,(abs_le.mp hgap).2,(abs_le.mp hx).1]
  linarith only [h2,mul_le_mul_of_nonneg_left hz (show 0 ≤ |a| *d by positivity),
    show 0 < |a| *d*(|a| *w^2) by positivity]

theorem run_improvement (hf : Dens f g) (hs : NearSlope g a l r)
    (hw : 0 < w) (hl : l ≤ t-w) (hr : t+w ≤ r)
    (sign : 0 < a*z) (hz : |a| *w^2/32 ≤ |z|) (hz' : |z| ≤ |a| *w^2/16)
    (osc : ∀ x ∈ Ioo l r, |p x - c| ≤ |a| *w/2048)
    (hi : IntervalIntegrable p volume l t) (hj : IntervalIntegrable p volume t r)
    (ii : IntervalIntegrable (fun x => (p x - f x)^2) volume l t)
    (ij : IntervalIntegrable (fun x => (p x - f x)^2) volume t r)
    (ml : (∫ x in l..t, p x) = sampleMass X l t + z)
    (mr : (∫ x in t..r, p x) = sampleMass X t r + -z)
    {c₁ c₂ : ℝ}
    (el : (∫ x in l..t, |p x - c₁|) ≤ |a| *w^2/2048)
    (er : (∫ x in t..r, |p x - c₂|) ≤ |a| *w^2/2048) :
    binLossOf f X l t + binLossOf f X t r < ∫ x in l..r, (p x - f x)^2 := by
  have hlt : l < t := by linarith
  have htr : t < r := by linarith
  have hd := mul_nonneg (abs_nonneg a) (sub_nonneg.mpr (hlt.trans htr).le)
  have sl := run_side hf.cont hlt hi ii hd (run_mean_osc hf hs le_rfl htr.le hlt) el ml
  have sr := run_side hf.cont htr hj ij hd (run_mean_osc hf hs hlt.le le_rfl htr) er mr
  have bl := run_height_close hlt hi hw (by linarith)
    (fun x hx => osc x ⟨hx.1,hx.2.trans htr⟩) ml hz'
  have br := run_height_close htr hj hw (by linarith)
    (fun x hx => osc x ⟨hlt.trans hx.1,hx.2⟩) mr (by rwa [abs_neg])
  have b : |sampleHeight X t r - sampleHeight X l t| ≤ |a| *w/6 := by
    linarith only [bl,br,abs_sub_le (sampleHeight X t r) c (sampleHeight X l t),
      abs_sub_comm c (sampleHeight X l t)]
  have gain := run_gain hw (by linarith : 2*w ≤ r-l) sign hz (run_mean_gap hf hs hlt htr) b
  rw [← integral_add_adjacent_intervals ii ij]
  linarith only [sl,sr,gain]

end OracleCount.GridH1
