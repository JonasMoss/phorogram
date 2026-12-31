module
public import HistogramAIC.LikelihoodCompactDerivative
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic

/-! Distance cutoffs for invariant regions.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Metric Set Filter MeasureTheory
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.DistanceCutoff

variable {m : ℕ} {S : Set (Sample m)} {v : Sample m → Sample m}

/-- A two-sided path through each point of the excluded set suffices. -/
def Tangent (S : Set (Sample m)) (v : Sample m → Sample m) :=
  ∀ y ∈ S, ∃ p : ℝ → Sample m, p 0 = y ∧ HasDerivAt p (v y) 0 ∧ ∀ᶠ t in 𝓝 0, p t ∈ S

def ramp (S : Set (Sample m)) (k : ℕ) (x : Sample m) :=
  min ((k:ℝ) * infDist x S) 1

theorem lip (S : Set (Sample m)) (k : ℕ) : LipschitzWith (k:ℝ≥0) (ramp S k) := by
  apply LipschitzWith.min_const
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [dist_eq_norm,← mul_sub,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),
    ← dist_eq_norm,NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (by simpa using (lipschitz_infDist_pt S).dist_le_mul x y)
    (Nat.cast_nonneg _)

theorem nonneg (S : Set (Sample m)) (k : ℕ) (x) : 0 ≤ ramp S k x :=
  le_min (mul_nonneg (Nat.cast_nonneg _) infDist_nonneg) zero_le_one

theorem full {k : ℕ} {x : Sample m} (h : 1 ≤ (k:ℝ) * infDist x S) :
    fderiv ℝ (ramp S k) x = 0 := by
  have hmax : IsLocalMax (ramp S k) x := Eventually.of_forall fun y =>
    (min_le_right _ _).trans_eq (min_eq_right h).symm
  exact hmax.fderiv_eq_zero

theorem excluded (k : ℕ) {x : Sample m} (hx : x ∈ S) :
    fderiv ℝ (ramp S k) x = 0 := by
  have hmin : IsLocalMin (ramp S k) x := Eventually.of_forall fun y =>
    (show ramp S k x = 0 by simp [ramp,infDist_zero_of_mem hx]).trans_le (nonneg _ _ _)
  exact hmin.fderiv_eq_zero

theorem nearest (ht : Tangent S v) {x y : Sample m} (hy : y ∈ S)
    (he : infDist x S = dist x y) (k : ℕ) : fderiv ℝ (ramp S k) x (v y) = 0 := by
  by_cases hd : DifferentiableAt ℝ (ramp S k) x
  · obtain ⟨p,hp,hp',hs⟩ := ht y hy
    let q := fun t => x + (p t - y)
    have hz : q 0 = x := by simp [q,hp]
    have hq : HasDerivAt q (v y) 0 := (hp'.sub_const y).const_add x
    have hmax : IsLocalMax (ramp S k ∘ q) 0 := by
      filter_upwards [hs] with t ht
      simp only [Function.comp_apply,hz,ramp]
      apply min_le_min_right
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [he]
      apply (infDist_le_dist_of_mem ht).trans
      rw [dist_eq_norm,dist_eq_norm,show q t - p t = x-y by unfold q; abel]
    have h := (show DifferentiableAt ℝ (ramp S k) (q 0) by rwa [hz]).hasFDerivAt.comp_hasDerivAt 0 hq
    simpa only [hz] using hmax.hasDerivAt_eq_zero h
  rw [fderiv_zero_of_not_differentiableAt hd]
  rfl

theorem uniform (hc : IsClosed S) (hn : S.Nonempty) (ht : Tangent S v)
    (hv : LocallyLipschitz v) {R : ℝ} (hb : ∀ x ∉ S, ‖x‖ ≤ R) :
    ∃ K : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∀ x, ‖fderiv ℝ (ramp S k) x (v x)‖ ≤ K := by
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Sample m) (R+1)) hv.locallyLipschitzOn
  refine ⟨K,?_⟩
  intro k hk x
  by_cases hx : x ∈ S
  · simp [excluded k hx]
  by_cases h : 1 ≤ (k:ℝ) * infDist x S
  · simp [full h]
  obtain ⟨y,hy,he⟩ := hc.exists_infDist_eq_dist hn x
  have hxy : dist x y ≤ 1 := by
    rw [← he]
    exact (le_mul_of_one_le_left infDist_nonneg (by exact_mod_cast hk)).trans (le_of_not_ge h)
  have h1 : x ∈ closedBall (0 : Sample m) (R+1) := by
    rw [mem_closedBall,dist_zero_right]
    linarith [hb x hx]
  have h2 : y ∈ closedBall (0 : Sample m) (R+1) := by
    rw [mem_closedBall,dist_zero_right]
    rw [dist_eq_norm] at hxy
    rw [norm_sub_rev] at hxy
    linarith [norm_sub_norm_le y x,hb x hx]
  have hL := hK.dist_le_mul x h1 y h2
  rw [dist_eq_norm,← he] at hL
  have hD : ‖fderiv ℝ (ramp S k) x‖ ≤ (k:ℝ) := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀:=x) (lip S k)
  have eq : fderiv ℝ (ramp S k) x (v x-v y) = fderiv ℝ (ramp S k) x (v x) := by
    rw [map_sub,nearest ht hy he,sub_zero]
  rw [← eq]
  refine ((fderiv ℝ (ramp S k) x).le_opNorm _).trans
    ((mul_le_mul hD hL (norm_nonneg _) (Nat.cast_nonneg _)).trans ?_)
  rw [mul_left_comm]
  exact mul_le_of_le_one_right K.coe_nonneg (le_of_not_ge h)

theorem eventual (hc : IsClosed S) (hn : S.Nonempty) (x : Sample m) :
    ∀ᶠ k : ℕ in atTop, ramp S k x = Sᶜ.indicator (fun _ => (1:ℝ)) x ∧
      fderiv ℝ (ramp S k) x = 0 := by
  by_cases hx : x ∈ S
  · exact Eventually.of_forall fun k => ⟨by simp [ramp,hx,infDist_zero_of_mem hx],excluded k hx⟩
  have hp := (hc.notMem_iff_infDist_pos hn).mp hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / infDist x S)] with k hk
  have h := (div_le_iff₀ hp).mp hk
  exact ⟨by simp [ramp,min_eq_right h,hx],full h⟩

theorem ramp_mul {f : Sample m → ℝ} (hf : LocallyLipschitz f) {R : ℝ}
    (hb : ∀ x ∉ S, ‖x‖ ≤ R) (k : ℕ) :
    ∃ K, LipschitzWith K (fun x => ramp S k x * f x) := by
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Sample m) R) hf.locallyLipschitzOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Sample m) R).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hm (x) (hx : x ∉ S) : x ∈ closedBall (0 : Sample m) R := by
    simpa [mem_closedBall] using hb x hx
  have hz (x) (hx : x ∈ S) : ramp S k x = 0 := by simp [ramp,infDist_zero_of_mem hx]
  have hu (x) : ‖ramp S k x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (nonneg _ _ _)]
    exact min_le_right _ _
  refine ⟨K + (k:ℝ≥0) * Real.nnabs B,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  have h (x y : Sample m) (hx : x ∉ S) :
      dist (ramp S k x * f x) (ramp S k y * f y) ≤
        ((K:ℝ) + k * |B|) * dist x y := by
    have hl : dist (ramp S k y * f x) (ramp S k y * f y) ≤ (K:ℝ) * dist x y := by
      by_cases hy : y ∈ S
      · rw [hz _ hy,zero_mul,zero_mul,dist_self]; positivity
      rw [dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg (hu y)).trans
        (hK.dist_le_mul _ (hm x hx) _ (hm y hy))
    apply (dist_triangle _ (ramp S k y * f x) _).trans
    rw [add_mul,add_comm ((K:ℝ)*_)]
    apply add_le_add _ hl
    rw [dist_eq_norm,← sub_mul,norm_mul,← dist_eq_norm,mul_right_comm (k:ℝ)]
    exact mul_le_mul (by simpa using (lip S k).dist_le_mul x y)
      ((hB _ (hm x hx)).trans (le_abs_self B)) (norm_nonneg _) (by positivity)
  intro x y
  simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast,Real.coe_nnabs]
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · rw [hz _ hx,hz _ hy,zero_mul,zero_mul,dist_self]; positivity
    rw [dist_comm,dist_comm x]
    exact h y x hy
  exact h x y hx

def axis (i : Fin m) : Sample m := fun j => if i = j then 1 else 0

def div (v : Sample m → Sample m) (x : Sample m) :=
  ∑ i, fderiv ℝ (fun y => v y i) x (axis i)

theorem div_mul {x : Sample m} {f : Sample m → ℝ} (hf : DifferentiableAt ℝ f x)
    (hv : ∀ i, DifferentiableAt ℝ (fun y => v y i) x) :
    div (fun y i => f y * v y i) x = f x * div v x + fderiv ℝ f x (v x) := by
  have e : fderiv ℝ f x (v x) = ∑ i, v x i * fderiv ℝ f x (axis i) := by
    conv => lhs; arg 2; rw [pi_eq_sum_univ (v x)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul (fderiv ℝ f x) _ _
  rw [e,div,div,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change fderiv ℝ (f * (fun y => v y i)) x _ = _
  rw [fderiv_mul hf (hv i)]
  rfl

theorem div_ramp_integral (hv : LocallyLipschitz v) {R : ℝ}
    (hb : ∀ x ∉ S, ‖x‖ ≤ R) (k : ℕ) :
    Integrable (div (fun y i => ramp S k y * v y i)) volume ∧
      (∫ x, div (fun y i => ramp S k y * v y i) x) = 0 := by
  have h (i : Fin m) : Integrable (fun x => fderiv ℝ (fun y => ramp S k y * v y i) x (axis i)) volume ∧
      (∫ x, fderiv ℝ (fun y => ramp S k y * v y i) x (axis i)) = 0 := by
    obtain ⟨K,hK⟩ := ramp_mul (f:=fun x => v x i)
      ((LipschitzWith.eval i).locallyLipschitz.comp hv) hb k
    exact compact_derivative hK (R:=R) (fun x hx => by
      have hx' : x ∈ S := by by_contra h; exact hx.not_ge (hb x h)
      simp [ramp,infDist_zero_of_mem hx']) (axis i)
  unfold div
  constructor
  · exact integrable_finsetSum _ (fun i _ => (h i).1)
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact Finset.sum_eq_zero fun i _ => (h i).2

theorem locally_ae {f : Sample m → ℝ} (hf : LocallyLipschitz f) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ f x := by
  have h (r : ℕ) : ∀ᵐ x ∂volume, ‖x‖ < r → DifferentiableAt ℝ f x := by
    obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : Sample m) r) hf.locallyLipschitzOn
    filter_upwards [hK.ae_differentiableWithinAt_of_mem (μ:=volume)] with x hx hr
    have hmem : closedBall (0 : Sample m) r ∈ 𝓝 x :=
      closedBall_mem_nhds_of_mem (by simpa using hr)
    exact (hx (mem_of_mem_nhds hmem)).differentiableAt hmem
  filter_upwards [ae_all_iff.mpr h] with x hx
  obtain ⟨r,hr⟩ := exists_nat_gt ‖x‖
  exact hx r hr

theorem div_integrableOn (hv : LocallyLipschitz v) {R : ℝ}
    (hb : ∀ x ∉ S, ‖x‖ ≤ R) : IntegrableOn (div v) Sᶜ := by
  let B := closedBall (0 : Sample m) R
  have sub : Sᶜ ⊆ B := fun x hx => by simpa [B,mem_closedBall] using hb x hx
  apply IntegrableOn.mono_set _ sub
  have : IsFiniteMeasure (volume.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  unfold IntegrableOn div
  apply integrable_finsetSum
  intro i _
  let f := fun y => v y i
  have hl : LocallyLipschitz f := (LipschitzWith.eval i).locallyLipschitz.comp hv
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Sample m) (R+1)) hl.locallyLipschitzOn
  have hm : Measurable (fun x => fderiv ℝ f x (axis i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (axis i)).continuous.measurable.comp (measurable_fderiv ℝ f)
  apply Integrable.of_bound hm.aestronglyMeasurable ((K:ℝ)*‖axis i‖)
  filter_upwards [ae_restrict_mem (s:=B) measurableSet_closedBall] with x hx
  have hs : closedBall (0 : Sample m) (R+1) ∈ 𝓝 x :=
    closedBall_mem_nhds_of_mem (lt_add_of_le_of_pos (mem_closedBall.mp hx) zero_lt_one)
  exact ((fderiv ℝ f x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitzOn ℝ hs hK) (norm_nonneg _))

theorem cancel (hc : IsClosed S) (hn : S.Nonempty) (ht : Tangent S v)
    (hv : LocallyLipschitz v) {R : ℝ} (hb : ∀ x ∉ S, ‖x‖ ≤ R) :
    (∫ x in Sᶜ, div v x) = 0 := by
  obtain ⟨K,hK⟩ := uniform hc hn ht hv hb
  let F := fun k : ℕ => div (fun x i => ramp S (k+1) x * v x i)
  have eq : ∀ᵐ x ∂volume, ∀ k : ℕ, F k x =
      ramp S (k+1) x * div v x + fderiv ℝ (ramp S (k+1)) x (v x) := by
    have ha : ∀ᵐ x ∂volume, ∀ i, DifferentiableAt ℝ (fun y => v y i) x :=
      ae_all_iff.mpr fun i => locally_ae ((LipschitzWith.eval i).locallyLipschitz.comp hv)
    apply ae_all_iff.mpr
    intro k
    filter_upwards [ha,(lip S (k+1)).ae_differentiableAt (μ:=volume)] with x hx hx'
    exact div_mul hx' hx
  have hm := hc.measurableSet.compl
  have hi := (div_integrableOn hv hb).integrable_indicator hm
  let b := fun x => ‖Sᶜ.indicator (div v) x‖ + Sᶜ.indicator (fun _ => (K:ℝ)) x
  have hbi : Integrable b volume := by
    have he : volume Sᶜ ≠ ⊤ := (lt_of_le_of_lt
      (measure_mono (show Sᶜ ⊆ closedBall (0 : Sample m) R from
        fun x hx => by simpa [mem_closedBall] using hb x hx)) measure_closedBall_lt_top).ne
    exact hi.norm.add ((integrableOn_const he).integrable_indicator hm)
  have htend : Tendsto (fun k => ∫ x, F k x) atTop (𝓝 (∫ x, Sᶜ.indicator (div v) x)) := by
    apply tendsto_integral_of_dominated_convergence (F:=F) b
      (fun k => (div_ramp_integral hv hb (k+1)).1.aestronglyMeasurable) hbi
    · intro k
      filter_upwards [eq] with x hx
      unfold b
      rw [hx]
      by_cases xS : x ∈ S
      · simp [xS,excluded _ xS,ramp,infDist_zero_of_mem xS]
      simp only [indicator_of_mem (show x ∈ Sᶜ from xS)]
      apply (norm_add_le _ _).trans
      apply add_le_add _ (hK _ (by omega) _)
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (nonneg _ _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _)
    filter_upwards [eq] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventual hc hn x)] with k hk
    rw [hx,hk.1,hk.2]
    by_cases h : x ∈ S <;> simp [h]
  rw [integral_indicator hm] at htend
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr
    (fun k => (div_ramp_integral hv hb (k+1)).2.symm))

theorem Tangent.smul (ht : Tangent S v) (f : Sample m → ℝ) :
    Tangent S (fun x => f x • v x) := by
  intro y hy
  obtain ⟨p,hp,hd,he⟩ := ht y hy
  have h : HasDerivAt (fun t => t * f y) (f y) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (f y)
  refine ⟨p ∘ (fun t => t * f y),by simp [hp],?_,?_⟩
  · exact (show HasDerivAt p (v y) (0 * f y) by simpa using hd).scomp 0 h
  exact (show Tendsto (fun t => t * f y) (𝓝 0) (𝓝 0) by
    simpa using h.continuousAt.tendsto).eventually he

theorem product {f : Sample m → ℝ} (hf : LocallyLipschitz f) (hv : LocallyLipschitz v) :
    LocallyLipschitz (fun x => f x • v x) :=
  (show ContDiff ℝ 1 (fun p : ℝ × Sample m => p.1 • p.2) from contDiff_smul).locallyLipschitz.comp
    (hf.prodMk hv)

theorem parts (hc : IsClosed S) (hn : S.Nonempty) (ht : Tangent S v)
    (hv : LocallyLipschitz v) {R : ℝ} (hb : ∀ x ∉ S, ‖x‖ ≤ R)
    {f : Sample m → ℝ} (hf : LocallyLipschitz f) :
    IntegrableOn (fun x => fderiv ℝ f x (v x)) Sᶜ ∧
    (∫ x in Sᶜ, fderiv ℝ f x (v x)) = -(∫ x in Sᶜ, f x * div v x) := by
  let w := fun x => f x • v x
  have hw : LocallyLipschitz w := product hf hv
  have he : (fun x => fderiv ℝ f x (v x)) =ᵐ[volume.restrict Sᶜ]
      (fun x => div w x - f x * div v x) := by
    apply ae_restrict_of_ae
    have ha : ∀ᵐ x ∂volume, ∀ i, DifferentiableAt ℝ (fun y => v y i) x :=
      ae_all_iff.mpr fun i => locally_ae ((LipschitzWith.eval i).locallyLipschitz.comp hv)
    filter_upwards [ha,locally_ae hf] with x hx hx'
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (div_mul hx' hx).symm))
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Sample m) R).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hi : IntegrableOn (fun x => f x * div v x) Sᶜ :=
    (div_integrableOn hv hb).bdd_mul hf.continuous.aestronglyMeasurable (c:=B) (by
      filter_upwards [ae_restrict_mem hc.measurableSet.compl] with x hx
      exact hB x (by simpa [mem_closedBall] using hb x hx))
  have hj := div_integrableOn hw hb
  refine ⟨(hj.sub hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub hj hi,cancel hc hn (ht.smul f) hw hb,zero_sub]

theorem assemble {w : Sample m → Sample m} (h : ∀ i, LocallyLipschitz (fun x => w x i)) :
    LocallyLipschitz w := by
  intro x
  choose K hK using fun i => LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall x 1) (h i).locallyLipschitzOn
  refine ⟨∑ i, K i,closedBall x 1,closedBall_mem_nhds x (by norm_num),
    lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro y hy z hz
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  exact ((hK i).dist_le_mul _ hy _ hz).trans (mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.mpr (Finset.single_le_sum (fun j _ => (show 0 ≤ K j by positivity)) (Finset.mem_univ i)))
    dist_nonneg)

variable {n : ℕ} (D : Transport n) (a : Transport.Selector m n)

theorem speed_lip : LocallyLipschitz (D.speed a) := by
  apply assemble
  intro i
  exact D.lip.comp ((Transport.pick_lip a).locallyLipschitz.prodMk
    (LipschitzWith.eval i).locallyLipschitz)

theorem joint_lip : LocallyLipschitz (@jointDensity m) := by
  apply ContDiff.locallyLipschitz (𝕂:=ℝ)
  unfold jointDensity density
  fun_prop

theorem invariant (hp : ∀ Y, D.velocity (Y,2) = 0)
    (keep : ∀ x ∉ S, ∀ t, D.branch a t x ∉ S) : Tangent S (D.speed a) := by
  intro y hy
  have hz : D.branch a 0 y = y := funext fun _ => D.zero _ _
  refine ⟨fun t => D.branch a t y,hz,?_,Eventually.of_forall fun t => ?_⟩
  · simpa only [hz] using D.branch_deriv a hp y 0
  by_contra he
  have h := keep _ he (-t)
  rw [D.branch_add a hp,add_neg_cancel,hz] at h
  exact h hy

theorem branch_parts (hp : ∀ Y, D.velocity (Y,2) = 0)
    (hc : IsClosed S) (hn : S.Nonempty) {R : ℝ} (hb : ∀ x ∉ S, ‖x‖ ≤ R)
    (keep : ∀ x ∉ S, ∀ t, D.branch a t x ∉ S)
    {g : Sample m → ℝ} (hg : ContDiff ℝ 1 g) (t : ℝ) :
    (∫ x in Sᶜ, jointDensity x * fderiv ℝ (g ∘ D.branch a t) x (D.speed a x)) =
      -(∫ x in Sᶜ, g (D.branch a t x) * div (fun y => jointDensity y • D.speed a y) x) := by
  have ht := (invariant D a hp keep).smul jointDensity
  have hv := product joint_lip (speed_lip D a)
  have hf := hg.locallyLipschitz.comp (assemble (w:=D.branch a t) (D.coord_lip a t))
  simpa only [map_smul,smul_eq_mul,Function.comp_apply] using (parts hc hn ht hv hb hf).2
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.DistanceCutoff
