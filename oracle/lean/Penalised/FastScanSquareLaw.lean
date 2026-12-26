module
public import Penalised.FastScanSquare
public import Penalised.Outward
public import Penalised.ClockLaw
import Mathlib.Tactic

/-! The endpoint square on a single Wiener path. The left strip is
read backwards and the right strip forwards. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanSquare
open Real Set Filter Topology MeasureTheory ProbabilityTheory
open OracleCount.Penalised.Local ScanCover ScanRecords
open scoped NNReal

abbrev Time := Icc (0:ℝ) 1
abbrev Data := Short × Short × ℝ
abbrev Q := wiener.map short
abbrev dataLaw := Q.prod (Q.prod (gaussianReal 0 1))

def left (a q : ℝ) (W : Path) : Short :=
  ⟨fun x => (W a - W (a-q*x))/√q, by fun_prop⟩
def right (b q : ℝ) (W : Path) : Short :=
  ⟨fun x => (W (b+q*x) - W b)/√q, by fun_prop⟩
def core (a r : ℝ) (W : Path) := (W (a+r) - W a)/√r
def readBox (a r q : ℝ) (W : Path) : Data :=
  (left a q W, right (a+r) q W, core a r W)
def normPath (T : ℝ) (W : Path) : Short :=
  ⟨fun x => W (T*x)/√T, by fun_prop⟩

variable {a b q r T u : ℝ}

theorem left_law (hq : 0 < q) (ha : q ≤ a) : HasLaw (left a q) Q wiener := by
  have hb := wiener_brownian.neg
  have h₀ := sub_nonneg.mpr ha
  have h : HasLaw (backwards 1) Q wiener :=
    ⟨(backwards_measurable _).aemeasurable, backwards_law_of_one_le 1 le_rfl⟩
  refine (h.comp ⟨scaledPath_aemeasurable hb h₀ hq, scaledPath_map hb h₀ hq⟩).congr ?_
  filter_upwards [scaledPath_ae hb h₀ hq] with W hw
  ext x
  change (W a - W (a-q*x.val))/√q =
    scaledPath _ _ _ W (1-x.val) - scaledPath _ _ _ W 1
  have h₁ : 0 ≤ 1-x.val := sub_nonneg.mpr x.2.2
  have h₂ : 0 ≤ a-q+q*(1-x.val) := add_nonneg h₀ (mul_nonneg hq.le h₁)
  have h₃ : 0 ≤ a-q+q*1 := by linarith
  rw [hw _ h₁,hw _ zero_le_one]
  simp only [Pi.neg_apply, Real.coe_toNNReal _ (show 0 ≤ a-q*x.val by linarith), Real.coe_toNNReal _ (show 0 ≤ a by linarith),
    show a-q+q*(1-x.val) = a-q*x.val by ring, show a-q+q*1 = a by ring]
  ring

theorem right_law (hq : 0 < q) (hb : 0 ≤ b) : HasLaw (right b q) Q wiener := by
  have h := hasLaw_map (P := wiener) short_measurable.aemeasurable
  refine (h.comp ⟨scaledPath_aemeasurable wiener_brownian hb hq,
    scaledPath_map wiener_brownian hb hq⟩).congr ?_
  filter_upwards [scaledPath_ae wiener_brownian hb hq] with W hw
  ext x
  simpa only [Real.coe_toNNReal _ hb, Real.coe_toNNReal _ (add_nonneg hb
    (mul_nonneg hq.le x.2.1)), short, right, Function.comp, ContinuousMap.coe_mk]
    using (hw _ x.2.1).symm

theorem norm_law (hT : 0 < T) : HasLaw (normPath T) Q wiener := by
  refine (right_law hT (le_refl 0)).congr ?_
  filter_upwards [wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with W h
  have h0 : W 0 = 0 := h
  ext x
  simp [right,normPath,h0]

theorem core_law_path (hr : 0 < r) (ha : 0 ≤ a) :
    HasLaw (core a r) (gaussianReal 0 1) wiener := by
  let t : Time := ⟨1,zero_le_one,le_rfl⟩
  have h : HasLaw (fun W : Short => W t) (gaussianReal 0 1) Q := by
    refine ⟨(ContinuousMap.measurable_eval _).aemeasurable, ?_⟩
    rw [Q, Measure.map_map (ContinuousMap.measurable_eval t) short_measurable]
    simpa [short,t,Function.comp_def] using
      (wiener_brownian.toIsPreBrownianReal.hasLaw_eval 1).map_eq
  refine (h.comp (right_law hr ha)).congr (Eventually.of_forall fun W => ?_)
  simp [core,right,t]


private def past (a : ℝ≥0) (W : Path) (s : Iic a) := W s.val
private def future (a : ℝ≥0) (W : Path) (s : ℝ≥0) := W (a+s : ℝ≥0) - W a

private theorem past_eval (a : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) (ha : s ≤ a) :
    Measurable[MeasurableSpace.comap (past a) inferInstance] (fun W : Path => W s) := by
  let t : Iic a := ⟨⟨s,hs⟩,ha⟩
  exact (measurable_pi_apply t).comp (show Measurable[
    MeasurableSpace.comap (past a) inferInstance] (past a) from measurable_iff_comap_le.mpr le_rfl)

private theorem future_eval (a : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    Measurable[MeasurableSpace.comap (future a) inferInstance]
      (fun W : Path => W (a.val+s) - W a) := by
  exact (measurable_pi_apply (⟨s,hs⟩ : ℝ≥0)).comp (show Measurable[
    MeasurableSpace.comap (future a) inferInstance] (future a) from measurable_iff_comap_le.mpr le_rfl)

theorem read_law (hq : 0 < q) (ha : q ≤ a) (hr : 0 < r) :
    HasLaw (readBox a r q) dataLaw wiener := by
  have ha' := hq.le.trans ha
  have hb := add_nonneg ha' hr.le
  let A : ℝ≥0 := ⟨a,ha'⟩
  let B : ℝ≥0 := ⟨a+r,hb⟩
  have hi (t) : IndepFun (past t) (future t) wiener :=
    (wiener_brownian.toIsPreBrownianReal.indepFun_shift t).symm
  have hrc : IndepFun (core a r) (right (a+r) q) wiener := by
    refine (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le ((IndepFun_iff_Indep _ _ _).mp (hi B))
        (measurable_iff_comap_le.mp ?_) (measurable_iff_comap_le.mp ?_))
    · exact ((past_eval B hb le_rfl).sub
        (past_eval B ha' (show a ≤ a+r by linarith))).div_const _
    let : MeasurableSpace Path := MeasurableSpace.comap (future B) inferInstance
    refine ContinuousMap.measurable_iff_eval.mpr fun x => ?_
    exact (future_eval B (mul_nonneg hq.le x.2.1)).div_const _
  refine IndepFun.hasLaw_prod (left_law hq ha)
    (IndepFun.hasLaw_prod (right_law hq hb) (core_law_path hr ha') hrc.symm) ?_
  refine (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le ((IndepFun_iff_Indep _ _ _).mp (hi A))
      (measurable_iff_comap_le.mp ?_) (measurable_iff_comap_le.mp ?_))
  · let : MeasurableSpace Path := MeasurableSpace.comap (past A) inferInstance
    refine ContinuousMap.measurable_iff_eval.mpr fun x => ?_
    have h := mul_le_of_le_one_right hq.le x.2.2
    exact ((past_eval A ha' le_rfl).sub
      (past_eval A (sub_nonneg.mpr (h.trans ha))
        (sub_le_self a (mul_nonneg hq.le x.2.1)))).div_const _
  refine Measurable.prodMk ?_ ((future_eval A hr.le).div_const _)
  let : MeasurableSpace Path := MeasurableSpace.comap (future A) inferInstance
  refine ContinuousMap.measurable_iff_eval.mpr fun x => ?_
  have eq : (fun W => right (a+r) q W x) =
      fun W : Path => ((W (a+(r+q*x)) - W a) - (W (a+r) - W a))/√q := by
    ext W
    simp [right, add_assoc]
  rw [eq]
  exact ((future_eval A (add_nonneg hr.le (mul_nonneg hq.le x.2.1))).sub
    (future_eval A hr.le)).div_const _


def readSample (T : ℝ) (p : Sample) : Data :=
  (normPath T p.1.1, normPath T p.1.2, p.2)

theorem sample_law (hT : 0 < T) : HasLaw (readSample T) dataLaw law := by
  have hm : Measurable (normPath T) :=
    ContinuousMap.measurable_iff_eval.mpr fun x => (ContinuousMap.measurable_eval _).div_const _
  have h := (norm_law hT).map_eq
  have he : HasLaw (Prod.map (Prod.map (normPath T) (normPath T)) (id : ℝ → ℝ))
      ((Q.prod Q).prod (gaussianReal 0 1)) law := by
    have hp : Measurable (Prod.map (normPath T) (normPath T)) := hm.prodMap hm
    refine ⟨(hp.prodMap measurable_id).aemeasurable, ?_⟩
    unfold law
    rw [← Measure.map_prod_map _ _ hp measurable_id, ← Measure.map_prod_map _ _ hm hm,
      h,Measure.map_id]
  exact (measurePreserving_prodAssoc Q Q (gaussianReal 0 1)).hasLaw.comp he

def test (T u : ℝ) : Set Data :=
  {p | ∃ i j : Time, u * √(u^2 + (T*i + T*j)) <
    u*p.2.2 + √T*p.1 i + √T*p.2.1 j}

theorem test_meas (T u : ℝ) : MeasurableSet (test T u) := by
  apply IsOpen.measurableSet
  rw [show test T u = ⋃ i : Time, ⋃ j : Time, {p : Data |
    u * √(u^2 + (T*i + T*j)) < u*p.2.2 + √T*p.1 i + √T*p.2.1 j} by
      ext p; simp only [test, mem_iUnion, mem_ofPred_eq]]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const (by fun_prop)

theorem sample_event (hT : 0 < T) (u : ℝ) :
    curved T u = readSample T ⁻¹' test T u := by
  have h (p : Sample) (i j : Time) :
      u*(readSample T p).2.2 + √T*(readSample T p).1 i + √T*(readSample T p).2.1 j =
      u*p.2 + p.1.1 (T*i) + p.1.2 (T*j) := by
    simp only [readSample,normPath,ContinuousMap.coe_mk,mul_div_cancel₀ _ (sqrt_pos.mpr hT).ne']
  ext p
  constructor
  · rintro ⟨x,hx,y,hy,hp⟩
    let i : Time := ⟨x/T,div_nonneg hx.1 hT.le,(div_le_one hT).mpr hx.2⟩
    let j : Time := ⟨y/T,div_nonneg hy.1 hT.le,(div_le_one hT).mpr hy.2⟩
    refine ⟨i,j,?_⟩
    rw [h,show T*i.val = x from mul_div_cancel₀ _ hT.ne',
      show T*j.val = y from mul_div_cancel₀ _ hT.ne']
    exact hp
  rintro ⟨i,j,hp⟩
  rw [h] at hp
  exact ⟨T*i,⟨mul_nonneg hT.le i.2.1,mul_le_of_le_one_right hT.le i.2.2⟩,
    T*j,⟨mul_nonneg hT.le j.2.1,mul_le_of_le_one_right hT.le j.2.2⟩,hp⟩


/-- Common core [a,a+r], extensions on both sides in [0,q]. -/
def box (a r q u : ℝ) : Set Path :=
  {W | ∃ i j : Time, u*√(r + (q*i+q*j)) < W (a+r+q*j) - W (a-q*i)}

theorem box_event (hT : 0 < T) (hr : 0 < r) (hu : 0 < u) (a : ℝ) :
    box a r (r*T/u^2) u = (readBox a r (r*T/u^2)) ⁻¹' test T u := by
  let q := r*T/u^2
  have eq : √q = √r*√T/u := by
    rw [show q = _ from rfl, sqrt_div (by positivity),sqrt_mul hr.le,sqrt_sq hu.le]
  have hp : 0 < u/√r := by positivity
  ext W
  apply exists_congr
  intro i
  apply exists_congr
  intro j
  have hs : √(u^2 + (T*i.val + T*j.val)) = (u/√r) * √(r+(q*i.val+q*j.val)) := by
    have h : u^2 + (T*i.val + T*j.val) = (u^2/r)*(r+(q*i.val+q*j.val)) := by
      unfold q
      field_simp
    rw [h, sqrt_mul (by positivity), sqrt_div (by positivity),sqrt_sq hu.le]
  change u*√(r + (q*i+q*j)) < W (a+r+q*j) - W (a-q*i) ↔
    u*√(u^2 + (T*i.val + T*j.val)) < u * ((W (a+r)-W a)/√r) +
    √T * ((W a-W (a-q*i))/√q) + √T * ((W (a+r+q*j)-W (a+r))/√q)
  rw [← mul_lt_mul_iff_right₀ hp,hs,eq]
  have hs₁ : 0 < √r := sqrt_pos.mpr hr
  have hs₂ : 0 < √T := sqrt_pos.mpr hT
  field_simp
  constructor <;> intro h <;> linarith

/-- Exact probability identity at any admissible core and threshold. -/
theorem box_prob (hT : 0 < T) (hr : 0 < r) (hu : 0 < u) (ha : r*T/u^2 ≤ a) :
    wiener.real (box a r (r*T/u^2) u) = law.real (curved T u) := by
  rw [box_event hT hr hu, sample_event hT]
  exact ((read_law (by positivity) ha hr).measureReal_eq (p := fun z => z ∈ test T u)
    (test_meas T u)).trans ((sample_law hT).measureReal_eq (p := fun z => z ∈ test T u)
      (test_meas T u)).symm

/-- The local limit is uniform over moving cores, including shrinking cores.
The side of the endpoint square is relative to the common core length. -/
theorem box_limit (hT : 0 < T) {u a r : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    (hr : ∀ᶠ n in atTop, 0 < r n)
    (ha : ∀ᶠ n in atTop, r n*T/(u n)^2 ≤ a n) :
    Tendsto (fun n => wiener.real (box (a n) (r n) (r n*T/(u n)^2) (u n)) /
      prefactor (u n)) atTop (𝓝 ((factor T)^2)) := by
  refine (curved_limit hT hu).congr' ?_
  filter_upwards [hr,ha,hu.eventually (eventually_gt_atTop 0)] with n hr' ha' hu'
  rw [box_prob hT hr' hu' ha']

end OracleCount.Penalised.Extreme.Fast.ScanSquare
