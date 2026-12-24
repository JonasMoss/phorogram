module
public import HaarRisk.PiecewiseLimit
public import HaarRisk.WhiteEnd
import Mathlib.Tactic

/-! Localization for nodal approximations. The target is the primitive of
the phase-weighted step function of nodal slopes and clock rates. -/
open MeasureTheory Filter Set Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot

def nodalClock (J : ℕ) (f : ℝ → ℝ) (m t : ℝ) :=
  (∫ x in (0:ℝ)..whiteEnd t, nodalNoise J f x ^ 2)/m

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {μ : Measure Ω} {ν : Measure Γ} {S : Finset ℝ}
    {X : ℝ → ℝ → Ω → ℝ} {f P : ℝ → ℝ}
    {F : SplitField ν S} {J i : ℕ} {u v : ℝ}

theorem FieldProfile.bound [IsProbabilityMeasure ν] (hp : FieldProfile F P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |P x| ≤ C := by
  have law := F.delay hp.cut
  obtain ⟨W,_,hw⟩ := law.persist
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 0+W)).bddAbove_image F.risk_cont.continuousOn
  have hr := hw 0 M (fun y hy => hM (mem_image_of_mem F.risk hy))
  obtain ⟨s,hs⟩ := law.active
  refine ⟨|M|+1,by positivity,fun x => ?_⟩
  have htop : Tendsto (fun n : ℕ => x+n*s) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (law.pos _ hs))
  obtain ⟨n,hn,hn'⟩ := ((htop.eventually (eventually_ge_atTop (0:ℝ))).and
    ((hp.limit.comp htop).abs.eventually (ge_mem_nhds (by simp : |(0:ℝ)| < 1)))).exists
  have hns := (AddSubgroup.closure (logSteps S)).nsmul_mem (AddSubgroup.subset_closure hs) n
  rw [nsmul_eq_mul] at hns
  simp only [Function.comp_apply,hp.periods _ hns] at hn'
  have h0 : 0 ≤ F.risk (x+n*s) := integral_nonneg (F.best_nonneg _)
  rw [abs_le] at hn' ⊢
  constructor <;> linarith [hr _ hn, le_abs_self M,abs_nonneg M]

namespace NodalGrid

def side (J : ℕ) (f : ℝ → ℝ) (i : ℕ) :=
  (J:ℝ) * (f (((i+1 : ℕ):ℝ)/J) - f (i/J))

def amp (f : ℝ → ℝ) := prim (fun x => √(ext f x))

def cell (J i : ℕ) := Ioo ((i:ℝ)/J) (((i:ℝ)+1)/J)

def weight (a b : ℝ) := (|a| * b)^(2/3:ℝ)

def price (P : ℝ → ℝ) (m a b : ℝ) :=
  weight a b * P (log m+log (a^2/b)/3)

def step (J : ℕ) (f P : ℝ → ℝ) (m x : ℝ) :=
  ∑ i ∈ Finset.range J, (NodalGrid.cell J i).indicator (fun _ =>
    price P m (side J f i) (side J (amp f) i ^ 2)) x

end NodalGrid
open NodalGrid

def nodalTarget (J : ℕ) (f P : ℝ → ℝ) (m t : ℝ) := ∫ x in (0:ℝ)..t, step J f P m x

theorem step_int (J : ℕ) (f P : ℝ → ℝ) (m u v : ℝ) :
    IntervalIntegrable (step J f P m) volume u v := by
  rw [intervalIntegrable_iff]
  exact integrable_finsetSum _ fun i _ => (integrableOn_const (by simp)).indicator measurableSet_Ioo

theorem step_on (hi : i < J) {x : ℝ} (hx : x ∈ NodalGrid.cell J i) (f P : ℝ → ℝ) (m : ℝ) :
    step J f P m x = price P m (side J f i) (side J (amp f) i ^ 2) := by
  unfold step
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi),indicator_of_mem hx]
  intro k _ hk
  apply indicator_of_notMem
  have hJ : 0 < (J:ℝ) := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  intro hk'
  rcases lt_or_gt_of_ne hk with h|h
  · have hn : (k:ℝ)+1 ≤ i := by exact_mod_cast h
    exact (not_lt.mpr (div_le_div_of_nonneg_right hn hJ.le)) (hx.1.trans hk'.2)
  · have hn : (i:ℝ)+1 ≤ k := by exact_mod_cast h
    exact (not_lt.mpr (div_le_div_of_nonneg_right hn hJ.le)) (hk'.1.trans hx.2)

theorem nodal_bound (J : ℕ) (f : ℝ → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v, u ≤ v →
      (∫ x in u..v, deriv (nodal J f) x ^ 2) ≤ K*(v-u) := by
  obtain ⟨L,hL⟩ := hatSum_lipschitz J (fun i => f (i/J))
  refine ⟨(L:ℝ)^2,sq_nonneg _,fun u v huv => ?_⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v)
    (f := fun x => deriv (nodal J f) x ^ 2) (C := (L:ℝ)^2) fun x _ => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_of_lipschitz hL) _
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr huv)] at h
  exact (le_abs_self _).trans h

theorem target_bound {C : ℝ} (hC : 0 ≤ C) (hp : ∀ x, |P x| ≤ C) (J : ℕ) (f : ℝ → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m u v, u ≤ v →
      |nodalTarget J f P m v - nodalTarget J f P m u| ≤ K*(v-u) := by
  let k := fun i => |weight (side J f i) (side J (amp f) i ^ 2)| * C
  refine ⟨∑ i ∈ Finset.range J, k i,Finset.sum_nonneg fun i _ =>
    mul_nonneg (abs_nonneg _) hC,fun m u v huv => ?_⟩
  unfold nodalTarget
  rw [intervalIntegral.integral_interval_sub_left (step_int _ _ _ _ _ _) (step_int _ _ _ _ _ _),
    ← Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr huv)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs]
  by_cases h : x ∈ NodalGrid.cell J i
  · rw [indicator_of_mem h,price,abs_mul]
    exact mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _)
  · rw [indicator_of_notMem h,abs_zero]
    exact mul_nonneg (abs_nonneg _) hC

theorem one_cell (hJ : 0 < J) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hb : ¬ ∃ x ∈ (Finset.range (J+1)).image (fun i : ℕ => (i:ℝ)/J), u < x ∧ x < v) :
    ∃ i : ℕ, i < J ∧ (i:ℝ)/J ≤ u ∧ v ≤ ((i:ℝ)+1)/J := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  let i := ⌊u*J⌋₊
  have hi : (i:ℝ) ≤ u*J := Nat.floor_le (by positivity)
  have hi' : u*J < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hil : i < J := by
    have h := hi.trans_lt (mul_lt_of_lt_one_left hj (huv.trans_le hv))
    exact_mod_cast h
  refine ⟨i,hil,(div_le_iff₀ hj).mpr hi,le_of_not_gt fun h => hb ⟨_,?_,(lt_div_iff₀ hj).mpr hi',h⟩⟩
  exact Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr (by omega),by push_cast; rfl⟩

theorem target_diff (hi : i < J) (huv : u ≤ v) (hu : (i:ℝ)/J ≤ u)
    (hv : v ≤ ((i:ℝ)+1)/J) (f P : ℝ → ℝ) (m : ℝ) :
    nodalTarget J f P m v - nodalTarget J f P m u =
      (v-u)*price P m (side J f i) (side J (amp f) i ^ 2) := by
  unfold nodalTarget
  rw [intervalIntegral.integral_interval_sub_left (step_int _ _ _ _ _ _) (step_int _ _ _ _ _ _)]
  have hc : EqOn (step J f P m) (fun _ => price P m (side J f i) (side J (amp f) i ^ 2))
      (uIoo u v) := by
    rw [uIoo_of_le huv]
    exact fun x hx => step_on hi ⟨hu.trans_lt hx.1,hx.2.trans_le hv⟩ f P m
  rw [intervalIntegral.integral_congr_uIoo hc,intervalIntegral.integral_const,smul_eq_mul]

theorem energy_on (hi : i < J) (huv : u ≤ v) (hu : (i:ℝ)/J ≤ u) (hv : v ≤ ((i:ℝ)+1)/J)
    (f : ℝ → ℝ) : (∫ x in u..v, deriv (nodal J f) x ^ 2) = side J f i ^ 2*(v-u) := by
  have hc : EqOn (fun x => deriv (nodal J f) x ^ 2) (fun _ => side J f i ^ 2) (uIoo u v) := by
    rw [uIoo_of_le huv]
    intro x hx
    exact congrArg (fun z : ℝ => z ^ 2)
      (hatSum_hasDerivAt hi (fun k => f (k/J)) ⟨hu.trans_lt hx.1,hx.2.trans_le hv⟩).deriv
  rw [intervalIntegral.integral_congr_uIoo hc,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem nodal_affine (hi : i < J) (hu : (i:ℝ)/J ≤ u) (hv : v ≤ ((i:ℝ)+1)/J) (f : ℝ → ℝ) :
    ∃ c, ∀ x ∈ Icc u v, nodal J f x = c+side J f i*x := by
  refine ⟨f (i/J) - (f (((i+1:ℕ):ℝ)/J) - f (i/J))*i,fun x hx => ?_⟩
  have hj : 0 < (J:ℝ) := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have hxl := (div_le_iff₀ hj).mp (hu.trans hx.1)
  have hxr := (le_div_iff₀ hj).mp (hx.2.trans hv)
  rw [mul_comm] at hxl hxr
  rw [nodal,hatSum_cell hi _ hxl hxr]
  unfold side
  ring

theorem clock_step (huv : u ≤ v) (hu : 0 ≤ u) (hv : v ≤ 1) (J : ℕ) (f : ℝ → ℝ) (m : ℝ) :
    nodalClock J f m v - nodalClock J f m u = (∫ x in u..v, deriv (nodal J (amp f)) x ^ 2)/m := by
  have hsq : ∀ a b, IntervalIntegrable (fun x => nodalNoise J f x ^ 2) volume a b :=
    (nodal_signal (amp f) J).sq
  unfold nodalClock
  rw [whiteEnd_eq ⟨hu.trans huv,hv⟩,whiteEnd_eq ⟨hu,huv.trans hv⟩,← sub_div,
    intervalIntegral.integral_interval_sub_left (hsq 0 v) (hsq 0 u)]
  rfl

theorem clock_diff (hi : i < J) (huv : u ≤ v) (hu : (i:ℝ)/J ≤ u)
    (hv : v ≤ ((i:ℝ)+1)/J) (hu0 : 0 ≤ u) (hv1 : v ≤ 1) (f : ℝ → ℝ) (m : ℝ) :
    nodalClock J f m v - nodalClock J f m u =
      (side J (amp f) i ^ 2/m)*(v-u) := by
  rw [clock_step huv hu0 hv1,energy_on hi huv hu hv]
  ring

theorem nodal_pieces [IsProbabilityMeasure ν] (hJ : 0 < J) (hp : FieldProfile F P)
    (hx : ∀ m, 1 ≤ m → GaussianClock μ (X m) (nodalClock J f m))
    (hm : ∀ m, 1 ≤ m → ∀ (e : ℝ × ℝ) (q : ℝ), 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1 →
      0 < q → (∀ u v, e.1 ≤ u → u ≤ v → v ≤ e.2 →
        nodalClock J f m v - nodalClock J f m u = q*(v-u)) → BlockMatch μ F (X m) e q 0) :
    ∃ B K, Piecewise μ F P (nodal J f) (deriv (nodal J f)) X (nodalClock J f) (nodalTarget J f P) B K := by
  obtain ⟨L,hL,hl⟩ := nodal_bound J f
  obtain ⟨N,hN,hn⟩ := nodal_bound J (amp f)
  obtain ⟨C,hC,hc⟩ := hp.bound
  obtain ⟨M,hM,ht⟩ := target_bound hC hc J f
  let K := max L (max N M)
  have hL' : L ≤ K := le_max_left _ _
  have hN' : N ≤ K := le_max_of_le_right (le_max_left _ _)
  have hM' : M ≤ K := le_max_of_le_right (le_max_right _ _)
  have proper {e} (he : reachable (fractionCuts S) e) : 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1 := by
    obtain ⟨_,hv,_,h⟩ := he
    exact hv.bins_free.proper _ h
  refine ⟨(Finset.range (J+1)).image (fun i : ℕ => (i:ℝ)/J),K,
    nodal_signal _ _,hx,hL.trans hL',?_,?_,?_,?_⟩
  · intro e he
    have h := (proper he).2.1.le
    exact (hl _ _ h).trans (mul_le_mul_of_nonneg_right hL' (sub_nonneg.mpr h))
  · intro m h1 e he
    obtain ⟨hu,huv,hv⟩ := proper he
    rw [clock_step huv.le hu hv]
    exact div_le_div_of_nonneg_right ((hn _ _ huv.le).trans
      (mul_le_mul_of_nonneg_right hN' (sub_nonneg.mpr huv.le))) (zero_le_one.trans h1)
  · intro m _ e he
    have h := (proper he).2.1.le
    exact (ht m _ _ h).trans (mul_le_mul_of_nonneg_right hM' (sub_nonneg.mpr h))
  intro e he hgood
  obtain ⟨hu,huv,hv⟩ := proper he
  obtain ⟨i,hi,h1,h2⟩ := one_cell hJ hu huv hv hgood
  let a := side J f i
  let b := side J (amp f) i ^ 2
  obtain ⟨c,hf⟩ : ∃ c, ∀ x ∈ Icc e.1 e.2, nodal J f x = c+a*x := nodal_affine hi h1 h2 f
  have hr (m : ℝ) := target_diff hi huv.le h1 h2 f P m
  have hc (m : ℝ) (x y : ℝ) (hx : e.1 ≤ x) (hxy : x ≤ y) (hy : y ≤ e.2) :
      nodalClock J f m y - nodalClock J f m x = b/m*(y-x) :=
    clock_diff hi hxy (h1.trans hx) (hy.trans h2) (hu.trans hx) (hy.trans hv) f m
  by_cases ha : a = 0
  · right; left
    refine ⟨c,by simpa only [ha,zero_mul,add_zero] using hf,Eventually.of_forall fun m => ?_⟩
    rw [hr]
    change (e.2-e.1)*price P m a b = 0
    simp [price,weight,ha,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]
  by_cases hb : b = 0
  · right; right
    refine ⟨c,a,hf,Eventually.of_forall fun m => ?_,Eventually.of_forall fun m x hx => ?_⟩
    · rw [hr]
      change (e.2-e.1)*price P m a b = 0
      simp [price,weight,hb,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]
    · exact sub_eq_zero.mp (by simpa [hb] using hc m e.1 x le_rfl hx.1 hx.2)
  have hb' : 0 < b := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hb)
  left
  refine ⟨c,a,b,ha,hb',hf,Eventually.of_forall fun m => ?_,?_⟩
  · rw [hr,price,weight,mul_assoc]
  filter_upwards [eventually_ge_atTop (1:ℝ)] with m hm'
  exact hm m hm' e (b/m) (proper he) (div_pos hb' (zero_lt_one.trans_le hm')) (hc m)

theorem nodalTarget_eq (hJ : 0 < J) (f P : ℝ → ℝ) (m : ℝ) :
    nodalTarget J f P m 1 - nodalTarget J f P m 0 =
      ∫ x in (0:ℝ)..1, (|deriv (nodal J f) x| * (nodalNoise J f x)^2)^(2/3:ℝ) *
        P (log m+log ((deriv (nodal J f) x)^2/(nodalNoise J f x)^2)/3) := by
  rw [nodalTarget,nodalTarget,intervalIntegral.integral_same,sub_zero,
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  have hn : (range fun i : ℕ => ((i:ℝ) + 1) / J).Countable := countable_range _
  have h1 : ∀ᵐ x ∂unitVol, x ∉ range fun i : ℕ => ((i:ℝ) + 1) / J :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (hn.measure_zero volume))
  filter_upwards [h1,ae_restrict_mem measurableSet_Ioc] with x hx hx1
  obtain ⟨hi,h2,h3⟩ := meshTag_spec hJ hx1
  have hc : x ∈ NodalGrid.cell J (meshTag J x) := ⟨h2,h3.lt_of_ne fun h => hx ⟨_,h.symm⟩⟩
  have hd (g : ℝ → ℝ) : deriv (nodal J g) x = side J g (meshTag J x) :=
    (hatSum_hasDerivAt hi _ hc).deriv
  have he : nodalNoise J f x = side J (amp f) (meshTag J x) := hd (amp f)
  rw [step_on hi hc,hd f,he]
  rfl

end OracleCount.HaarRisk
