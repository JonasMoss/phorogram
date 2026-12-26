module
public import Penalised.FastScanRadial
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Two independent triples of Wiener paths joined at zero. The time integral
over expanding compact windows recovers the full radial constant. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanBessel
open MeasureTheory ProbabilityTheory Set Real Filter Topology ScanBlocks ScanRadial
open OracleCount.Penalised.Local
open scoped NNReal

abbrev Paths := Local.Path × Local.Path × Local.Path
abbrev law := wiener.prod (wiener.prod wiener)
abbrev pairLaw := law.prod law

def incr (t : ℝ) (W : Local.Path) := W t - W 0
def sample (t : ℝ) (X : Paths) : Triple := (incr t X.1,incr t X.2.1,incr t X.2.2)

def radial (X : Paths) (t : ℝ) := radius (sample t X)

@[simp] theorem at_zero (X : Paths) : radial X 0 = 0 := by
  simp [radial,radius,ScanRadial.sq,sample,incr]

theorem continuous_radial : Continuous (fun p : Paths × ℝ => radial p.1 p.2) := by
  unfold radial radius ScanRadial.sq sample incr
  fun_prop

def eval (t : ℝ) (W : Local.Path) := incr t W / √t

theorem eval_law {t : ℝ} (ht : 0 < t) :
    MeasurePreserving (eval t) wiener normal := by
  let T := t.toNNReal
  have ht' : 0 < T := Real.toNNReal_pos.mpr ht
  have he : (T:ℝ) = t := Real.coe_toNNReal _ ht.le
  have h := gaussianReal_div_const
    (wiener_brownian.toIsPreBrownianReal.hasLaw_eval T) (√(T:ℝ))
  have hv : (NNReal.mk ((√(T:ℝ))^2) (sq_nonneg _)) = T :=
    NNReal.eq (sq_sqrt T.val_nonneg)
  rw [zero_div,hv,div_self ht'.ne'] at h
  refine ⟨by unfold eval incr; fun_prop,Eq.trans (Measure.map_congr ?_) h.map_eq⟩
  filter_upwards [wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with W hw
  change W 0 = 0 at hw
  rw [eval,incr,hw,he,sub_zero]

def mean (c t : ℝ) := ∫ v, rare (c*(√t * radius v)) ∂normal3

theorem marginal {t : ℝ} (ht : 0 < t) (c : ℝ) :
    (∫ X, rare (c*radial X t) ∂law) = mean c t := by
  have h := eval_law ht
  have hp := h.prod (h.prod h)
  let F := Prod.map (eval t) (Prod.map (eval t) (eval t))
  have he (X : Paths) : radial X t = √t * radius (F X) := by
    unfold radial radius
    have he' : ScanRadial.sq (F X) = ScanRadial.sq (sample t X)/t := by
      simp only [F,Prod.map,eval,ScanRadial.sq,sample,div_pow,sq_sqrt ht.le,add_div]
    rw [he', Real.sqrt_div' _ ht.le,mul_div_cancel₀ _ (sqrt_pos.mpr ht).ne']
  unfold mean normal3
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable
    (by apply Measurable.aestronglyMeasurable; unfold rare radius ScanRadial.sq; fun_prop)]
  exact integral_congr_ae (Eventually.of_forall fun X => by dsimp only; rw [he X])

theorem mean_int {c : ℝ} (hc : 0 < c) : IntegrableOn (mean c) (Ioi 0) := by
  by_contra hn
  have he : (∫ t in Ioi 0, mean c t) = 8/c^2 := one_side hc
  rw [integral_undef hn] at he
  exact (by positivity : 0 < 8/c^2).ne he

theorem mean_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun H : ℝ => ∫ t in Ioc 0 H, mean c t) atTop (𝓝 (8/c^2)) := by
  have he : ⋃ H : ℝ, Ioc 0 H = Ioi (0:ℝ) := by
    ext t
    simp
  have h := tendsto_setIntegral_of_monotone (s := fun H : ℝ => Ioc 0 H)
    (fun _ => measurableSet_Ioc) (fun _ _ h => Ioc_subset_Ioc_right h)
    (show IntegrableOn (mean c) _ by rw [he]; exact mean_int hc)
  rw [he,show (∫ t in Ioi 0, mean c t) = 8/c^2 from one_side hc] at h
  exact h


def mass (c H : ℝ) (X : Paths) := ∫ t in Ioc 0 H, rare (c*radial X t)

theorem mass_integrable {c : ℝ} (hc : 0 < c) (H : ℝ) :
    Integrable (Function.uncurry (fun (X : Paths) t => rare (c*radial X t)))
      (law.prod (volume.restrict (Ioc 0 H))) := by
  refine Integrable.mono' (integrable_const (1:ℝ)) ?_ (Eventually.of_forall fun p => ?_)
  · exact (continuous_exp.comp ((continuous_radial.const_mul c).neg.div_const 2)).aestronglyMeasurable
  simp only [Function.uncurry,rare,Real.norm_of_nonneg (exp_pos _).le]
  rw [exp_le_one_iff]
  have h : 0 ≤ radial p.1 p.2 := sqrt_nonneg _
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hc.le h)) (by norm_num)

theorem mass_eq {c : ℝ} (hc : 0 < c) (H : ℝ) :
    (∫ X, mass c H X ∂law) = ∫ t in Ioc 0 H, mean c t := by
  unfold mass
  rw [integral_integral_swap (mass_integrable hc H)]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht => marginal ht.1 _

def joined (H c : ℝ) (X : Paths × Paths) : Local.Path :=
  ⟨fun t => c * (radial X.1 (max (H-t) 0) + radial X.2 (max (t-H) 0)),by
    unfold radial radius sample ScanRadial.sq incr
    fun_prop⟩

theorem split {H : ℝ} (hH : 0 < H) (c : ℝ) (X : Paths × Paths) :
    (∫ t in (0:ℝ)..2*H, rare (joined H c X t)) = mass c H X.1 + mass c H X.2 := by
  let F := fun t => rare (joined H c X t)
  have hf : Continuous F := by unfold F rare; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 H)
    (hf.intervalIntegrable H (2*H))]
  congr 1
  · have he : (∫ t in (0:ℝ)..H, rare (c*radial X.1 (H-t))) = mass c H X.1 := by
      rw [intervalIntegral.integral_comp_sub_left (fun t => rare (c*radial X.1 t)) H,
        sub_self,sub_zero,intervalIntegral.integral_of_le hH.le]; rfl
    rw [← he]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hH.le] at ht
    simp [F,joined,max_eq_left (sub_nonneg.mpr ht.2),max_eq_right (sub_nonpos.mpr ht.2)]
  have h : H ≤ 2*H := by linarith
  have he : (∫ t in H..2*H, rare (c*radial X.2 (t-H))) = mass c H X.2 := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => rare (c*radial X.2 t)) H,
      sub_self,show 2*H-H = H by ring,intervalIntegral.integral_of_le hH.le]; rfl
  rw [← he]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le h] at ht
  simp [F,joined,max_eq_left (sub_nonneg.mpr ht.1),max_eq_right (sub_nonpos.mpr ht.1)]

def coefficient (H c : ℝ) :=
  cStar * ∫ X, ∫ t in (0:ℝ)..2*H, rare (joined H c X t) ∂volume ∂pairLaw

theorem coefficient_eq {H c : ℝ} (hH : 0 < H) (hc : 0 < c) :
    coefficient H c = 2*cStar * ∫ t in Ioc 0 H, mean c t := by
  have hi : Integrable (mass c H) law := (mass_integrable hc H).integral_prod_left
  unfold coefficient pairLaw
  simp_rw [split hH]
  rw [integral_add (hi.comp_fst law) (hi.comp_snd law),integral_fun_fst,integral_fun_snd,
    mass_eq hc]
  simp only [probReal_univ,one_smul]
  ring

theorem coefficient_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun H => coefficient H c) atTop (𝓝 (16*cStar/c^2)) := by
  have h := (mean_limit hc).const_mul (2*cStar)
  rw [show 2*cStar*(8/c^2) = 16*cStar/c^2 by ring] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun _ hH => (coefficient_eq hH hc).symm)

end OracleCount.Penalised.Extreme.Fast.ScanBessel
