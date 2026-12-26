module
public import Penalised.FastScanRamp
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Exchange the bridges of two independent Wiener paths. Each path
keeps its own linear interpolant and all values outside the open cells. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanExchange
open MeasureTheory ProbabilityTheory Set Filter Real OracleCount.Penalised.Local
open scoped NNReal

structure Cell where
  left : ℝ
  right : ℝ
  nonneg : 0 ≤ left
  lt : left < right

def Cell.clamp (c : Cell) (t : ℝ) := min (max t c.left) c.right
def Cell.line (c : Cell) (W : Path) (t : ℝ) :=
  W c.left + (t-c.left)/(c.right-c.left) * (W c.right-W c.left)

variable (c : Cell)

theorem clamp_mem (t : ℝ) : c.clamp t ∈ Icc c.left c.right :=
  ⟨le_min (le_max_right ..) c.lt.le,min_le_right ..⟩

def bridge (W : Path) : Path :=
  ⟨fun t => W (c.clamp t) - c.line W (c.clamp t), by unfold Cell.line Cell.clamp; fun_prop⟩

def frame (W : Path) : Path := W - bridge c W

theorem bridge_meas : Measurable (bridge c) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  simp only [bridge,ContinuousMap.coe_mk,Cell.line]
  fun_prop

theorem frame_meas : Measurable (frame c) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  exact (ContinuousMap.measurable_eval t).sub
    ((ContinuousMap.measurable_eval t).comp (bridge_meas c))

theorem bridge_in {t : ℝ} (h : t ∈ Icc c.left c.right) (W : Path) :
    bridge c W t = W t - c.line W t := by
  simp only [bridge,ContinuousMap.coe_mk,Cell.clamp,max_eq_left h.1,min_eq_left h.2]

theorem bridge_out {t : ℝ} (h : t ∉ Ioo c.left c.right) (W : Path) :
    bridge c W t = 0 := by
  rcases le_or_gt t c.left with hl|hl
  · simp [bridge,Cell.clamp,max_eq_right hl,min_eq_left c.lt.le,Cell.line]
  have hr : c.right ≤ t := le_of_not_gt fun ht => h ⟨hl,ht⟩
  simp [bridge,Cell.clamp,max_eq_left hl.le,min_eq_right hr,
    Cell.line,div_self (sub_pos.mpr c.lt).ne']

theorem frame_in {t : ℝ} (h : t ∈ Icc c.left c.right) (W : Path) :
    frame c W t = c.line W t := by
  change W t - bridge c W t = _
  rw [bridge_in c h,sub_sub_cancel]

/-! For the covariance calculation evaluate the exterior at nonnegative
times. Under the stationary Wiener law this is a.s. the same path. -/

private def canonical (W : Path) : Path :=
  ⟨fun t => W (max t 0) - bridge c W t, by fun_prop⟩

private theorem canonical_meas : Measurable (canonical c) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  exact (ContinuousMap.measurable_eval (max t 0)).sub
    ((ContinuousMap.measurable_eval t).comp (bridge_meas c))

private theorem canonical_ae : canonical c =ᵐ[wiener] frame c := by
  have h : ∀ᵐ W ∂wiener, canonical c W = frame c W := by
    rw [← (stationary_shift 0).map_eq]
    apply (ae_map_iff (stationary_shift 0).measurable.aemeasurable
      (measurableSet_eq_fun (canonical_meas c) (frame_meas c))).mpr
    filter_upwards with W
    ext t
    change shift 0 W (max t 0) - _ = shift 0 W t - _
    simp [shift]
  exact h

private theorem joint :
    IsGaussianProcess (Sum.elim (fun t : ℝ => fun W => bridge c W t)
      (fun t : ℝ => fun W => canonical c W t)) wiener := by
  apply wiener_brownian.toIsPreBrownianReal.isGaussianProcess.of_isGaussianProcess
  let a : ℝ≥0 := ⟨c.left,c.nonneg⟩
  let b : ℝ≥0 := ⟨c.right,c.nonneg.trans c.lt.le⟩
  let u (t) : ℝ≥0 := ⟨c.clamp t,c.nonneg.trans (clamp_mem c t).1⟩
  let k (t) := (c.clamp t-c.left)/(c.right-c.left)
  rintro (t|t)
  · exact ⟨{a,b,u t},
      { toFun x := x ⟨u t,by simp⟩ - (x ⟨a,by simp⟩ +
          k t * (x ⟨b,by simp⟩ - x ⟨a,by simp⟩))
        map_add' x y := by simp; ring
        map_smul' r x := by simp; ring },by intro; rfl⟩
  let v : ℝ≥0 := ⟨max t 0,le_max_right ..⟩
  exact ⟨{a,b,u t,v},
    { toFun x := x ⟨v,by simp⟩ - (x ⟨u t,by simp⟩ - (x ⟨a,by simp⟩ +
        k t * (x ⟨b,by simp⟩ - x ⟨a,by simp⟩)))
      map_add' x y := by simp; ring
      map_smul' r x := by simp; ring },by intro; rfl⟩


private theorem L2 {t : ℝ} (ht : 0 ≤ t) : MemLp (fun W : Path => W t) 2 wiener :=
  (wiener_brownian.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval ⟨t,ht⟩).memLp_two

private theorem cross_out (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (h : t ∉ Ioo c.left c.right) :
    cov[fun W => bridge c W s,fun W => W t; wiener] = 0 := by
  have ha := c.nonneg
  have hb := ha.trans c.lt.le
  obtain ⟨hs,hb'⟩ := clamp_mem c s
  have hs' := ha.trans hs
  let k := (c.clamp s-c.left)/(c.right-c.left)
  have he : (fun W => bridge c W s) = fun W : Path =>
      (W (c.clamp s)-W c.left) - k*(W c.right-W c.left) := by
    ext W
    simp only [bridge,Cell.line,ContinuousMap.coe_mk,k]
    ring
  erw [he,covariance_fun_sub_left ((L2 hs').sub (L2 ha))
    (((L2 hb).sub (L2 ha)).const_mul k) (L2 ht),
    covariance_const_mul_left,covariance_fun_sub_left (L2 hs') (L2 ha) (L2 ht),
    covariance_fun_sub_left (L2 hb) (L2 ha) (L2 ht)]
  have hW := wiener_brownian.toIsPreBrownianReal
  erw [hW.covariance_eval ⟨_,hs'⟩ ⟨_,ht⟩,hW.covariance_eval ⟨_,ha⟩ ⟨_,ht⟩,
    hW.covariance_eval ⟨_,hb⟩ ⟨_,ht⟩]
  change min (c.clamp s) t - min c.left t - k * (min c.right t - min c.left t) = 0
  rcases le_or_gt t c.left with h₁|h₁
  · rw [min_eq_right (h₁.trans hs),min_eq_right h₁,min_eq_right (h₁.trans c.lt.le)]
    ring
  have h₂ := le_of_not_gt (fun h₂ => h ⟨h₁,h₂⟩)
  rw [min_eq_left (hb'.trans h₂),min_eq_left (c.lt.le.trans h₂),min_eq_left h₂]
  unfold k
  rw [div_mul_cancel₀ _ (sub_pos.mpr c.lt).ne',sub_self]

private theorem cross (s t : ℝ) :
    cov[fun W => bridge c W s,fun W => canonical c W t; wiener] = 0 := by
  by_cases h : t ∈ Ioo c.left c.right
  · have hs : MemLp (fun W => bridge c W s) 2 wiener :=
      ((joint c).hasGaussianLaw_eval (.inl s)).memLp_two
    let k := -((t-c.left)/(c.right-c.left))
    have he : (fun W => canonical c W t) = fun W : Path =>
        W c.left - k * (W c.right-W c.left) := by
      ext W
      simp only [canonical,ContinuousMap.coe_mk,max_eq_left (c.nonneg.trans h.1.le),
        bridge_in c (Ioo_subset_Icc_self h),Cell.line,k]
      ring
    have ha := c.nonneg
    have hb := ha.trans c.lt.le
    erw [he,covariance_fun_sub_right hs (L2 ha) (((L2 hb).sub (L2 ha)).const_mul k),
      covariance_const_mul_right,covariance_fun_sub_right hs (L2 hb) (L2 ha),
      cross_out c s ha (by simp),cross_out c s hb (by simp)]
    ring
  have he : (fun W => canonical c W t) = fun W : Path => W (max t 0) := by
    ext W
    simp only [canonical,ContinuousMap.coe_mk,bridge_out c h,sub_zero]
  rw [he]
  apply cross_out c s (le_max_right ..)
  by_cases ht : 0 ≤ t
  · rwa [max_eq_left ht]
  rw [max_eq_right (not_le.mp ht).le]
  exact fun h' => c.nonneg.not_gt h'.1


private theorem coord_meas (f : Path → Path) :
    Measurable[MeasurableSpace.comap (fun W : Path => fun t : ℝ => f W t) inferInstance] f := by
  let : MeasurableSpace Path :=
    MeasurableSpace.comap (fun W : Path => fun t : ℝ => f W t) inferInstance
  have hm : Measurable (fun W : Path => fun t : ℝ => f W t) :=
    measurable_iff_comap_le.mpr le_rfl
  exact ContinuousMap.measurable_iff_eval.mpr fun t => (measurable_pi_apply t).comp hm

theorem independent : IndepFun (frame c) (bridge c) wiener := by
  have hi : IndepFun (fun W : Path => fun s : ℝ => bridge c W s)
      (fun W : Path => fun t : ℝ => canonical c W t) wiener :=
    IsGaussianProcess.indepFun_of_covariance_eq_zero (joint c)
      (fun s => ((ContinuousMap.measurable_eval s).comp (bridge_meas c)).aemeasurable)
      (fun t => ((ContinuousMap.measurable_eval t).comp (canonical_meas c)).aemeasurable)
      (cross c)
  have h : IndepFun (bridge c) (canonical c) wiener :=
    (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le
      ((IndepFun_iff_Indep _ _ _).mp hi)
      (measurable_iff_comap_le.mp (coord_meas _))
      (measurable_iff_comap_le.mp (coord_meas _)))
  exact h.symm.congr (canonical_ae c) .rfl

abbrev law := wiener.prod wiener

def split (W : Path) : Path × Path := (frame c W,bridge c W)
def join (q : Path × Path) := q.1 + q.2

theorem split_law : MeasurePreserving (split c) wiener
    ((wiener.map (frame c)).prod (wiener.map (bridge c))) :=
  ⟨(frame_meas c).prodMk (bridge_meas c),
    (IndepFun.hasLaw_prod (hasLaw_map (frame_meas c).aemeasurable)
      (hasLaw_map (bridge_meas c).aemeasurable) (independent c)).map_eq⟩

theorem join_law : MeasurePreserving join
    ((wiener.map (frame c)).prod (wiener.map (bridge c))) wiener := by
  have hm : Measurable join := by
    refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
    exact ((ContinuousMap.measurable_eval t).comp measurable_fst).add
      ((ContinuousMap.measurable_eval t).comp measurable_snd)
  have he : join ∘ split c = id := by
    funext W
    simp [join,split,frame]
  refine ⟨hm,?_⟩
  rw [← (split_law c).map_eq,Measure.map_map hm (split_law c).measurable,he,Measure.map_id]


/-- On one cell, add the other motion's bridge to the original frame. -/
def single (q : Path × Path) : Path × Path :=
  (frame c q.1 + bridge c q.2,frame c q.2 + bridge c q.1)

theorem single_law : MeasurePreserving (single c) law law := by
  let F := wiener.map (frame c)
  let G := wiener.map (bridge c)
  have h₁ := (ScanRefresh.shuffle F G F G).comp ((split_law c).prod (split_law c))
  have h₂ := (MeasurePreserving.id (F.prod F)).prod
    (Measure.measurePreserving_swap (μ := G) (ν := G))
  have h₃ := (ScanRefresh.shuffle F F G G).comp (h₂.comp h₁)
  exact ((join_law c).prod (join_law c)).comp h₃

theorem single_out {t : ℝ} (h : t ∉ Ioo c.left c.right) (q : Path × Path) :
    (single c q).1 t = q.1 t ∧ (single c q).2 t = q.2 t := by
  simp [single,frame,bridge_out c h]

theorem single_in {t : ℝ} (h : t ∈ Icc c.left c.right) (q : Path × Path) :
    (single c q).1 t = c.line q.1 t + (q.2 t - c.line q.2 t) ∧
    (single c q).2 t = c.line q.2 t + (q.1 t - c.line q.1 t) := by
  simp [single,frame_in c h,bridge_in c h]

def exchange : List Cell → Path × Path → Path × Path
  | [], q => q
  | c::s, q => single c (exchange s q)

/-- Any deterministic sequence of exchanges preserves the joint law.
Disjointness is only needed for the interpolation formulas. -/
theorem exchange_law (s : List Cell) : MeasurePreserving (exchange s) law law := by
  induction s with
  | nil => exact MeasurePreserving.id _
  | cons c s ih => exact (single_law c).comp ih

def separated (s : List Cell) : Prop :=
  s.Pairwise (fun c d => Disjoint (Ioo c.left c.right) (Ioo d.left d.right))

theorem exchange_out (s : List Cell) {t : ℝ} (h : ∀ c ∈ s, t ∉ Ioo c.left c.right)
    (q : Path × Path) :
    (exchange s q).1 t = q.1 t ∧ (exchange s q).2 t = q.2 t := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons c s ih =>
    obtain ⟨h₁,h₂⟩ := single_out c (h _ (List.mem_cons_self ..)) (exchange s q)
    obtain ⟨he,hf⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    exact ⟨h₁.trans he,h₂.trans hf⟩

private theorem closed_disjoint {d : Cell}
    (h : Disjoint (Ioo c.left c.right) (Ioo d.left d.right)) :
    Disjoint (Icc c.left c.right) (Ioo d.left d.right) := by
  rw [← closure_Ioo c.lt.ne]
  exact h.closure_left isOpen_Ioo

variable {c : Cell} {s : List Cell}

theorem exchange_in (hs : separated s) (hc : c ∈ s)
    {t : ℝ} (ht : t ∈ Icc c.left c.right) (q : Path × Path) :
    (exchange s q).1 t = c.line q.1 t + (q.2 t - c.line q.2 t) ∧
    (exchange s q).2 t = c.line q.2 t + (q.1 t - c.line q.1 t) := by
  induction s with
  | nil => simp at hc
  | cons d s ih =>
    obtain ⟨hd,hsep⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hc with rfl|hc
    · have he (x : ℝ) (hx : x ∈ Icc c.left c.right) := exchange_out s (t := x)
        (fun f hf => disjoint_left.mp (closed_disjoint _ (hd f hf)) hx) q
      obtain ⟨h₁,h₂⟩ := he t ht
      obtain ⟨h₃,h₄⟩ := he c.left ⟨le_rfl,c.lt.le⟩
      obtain ⟨h₅,h₆⟩ := he c.right ⟨c.lt.le,le_rfl⟩
      simpa only [Cell.line,exchange,h₁,h₂,h₃,h₄,h₅,h₆] using single_in c ht (exchange s q)
    have hout : t ∉ Ioo d.left d.right :=
      disjoint_left.mp (closed_disjoint _ (hd _ hc).symm) ht
    obtain ⟨h₁,h₂⟩ := single_out d hout (exchange s q)
    obtain ⟨he,hf⟩ := ih hsep hc
    exact ⟨h₁.trans he,h₂.trans hf⟩


/-- In particular both endpoints, including any shared mesh knot, are
unchanged in both coordinates. -/
theorem exchange_ends (hs : separated s) (hc : c ∈ s) (q : Path × Path) :
    (exchange s q).1 c.left = q.1 c.left ∧ (exchange s q).1 c.right = q.1 c.right ∧
    (exchange s q).2 c.left = q.2 c.left ∧ (exchange s q).2 c.right = q.2 c.right := by
  have hl := exchange_in hs hc (t := c.left) ⟨le_rfl,c.lt.le⟩ q
  have hr := exchange_in hs hc (t := c.right) ⟨c.lt.le,le_rfl⟩ q
  simp [Cell.line,div_self (sub_pos.mpr c.lt).ne'] at hl hr
  exact ⟨hl.1,hr.1,hl.2,hr.2⟩

/-- The error of the second motion relative to the raw first motion
is exactly the difference of the two linear interpolants. -/
theorem short_error (hs : separated s) (hc : c ∈ s)
    {t : ℝ} (ht : t ∈ Icc c.left c.right) (q : Path × Path) :
    (exchange s q).2 t - q.1 t = c.line q.2 t - c.line q.1 t := by
  rw [(exchange_in hs hc ht q).2]
  ring

theorem long_error (hs : separated s) (hc : c ∈ s)
    {t : ℝ} (ht : t ∈ Icc c.left c.right) (q : Path × Path) :
    (exchange s q).1 t - q.1 t = bridge c q.2 t - bridge c q.1 t := by
  rw [(exchange_in hs hc ht q).1,bridge_in c ht,bridge_in c ht]
  ring

/-- Retain a third, independent source of exterior data unchanged. -/
theorem exchange_external {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) [SFinite ν]
    (s : List Cell) :
    MeasurePreserving (Prod.map id (exchange s)) (ν.prod law) (ν.prod law) :=
  (MeasurePreserving.id ν).prod (exchange_law s)

end OracleCount.Penalised.Extreme.Fast.ScanExchange
