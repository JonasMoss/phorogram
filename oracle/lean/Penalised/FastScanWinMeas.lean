module
public import Penalised.FastScanAnalytic
public import Penalised.FastScanLowerShift
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Measurability of exterior score comparisons in the completion.
Rational separating levels allow all projections to be taken directly
on measurable sets, before using countable intersections or complements.
There is no requirement of attainment or boundedness of the scores. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanWinMeas
open MeasureTheory Set ScanWinShift ScanReveal
open OracleCount.Penalised.Local hiding value

variable {Ξ X P : Type*} [MeasurableSpace Ξ] [MeasurableSpace X] [MeasurableSpace P]
  {D : Ξ → Table} {μ : Measure X}

/-- Each feasible parameter specifies an anchor and its complete
exterior contribution. Different parameters can share endpoints. -/
structure Params (D : Ξ → Table) (P : Type*) [MeasurableSpace P] where
  clock : Measurable (fun i => (D i).τ)
  endpoint : Measurable (fun i => (D i).ξ)
  trend : Measurable (fun i => (D i).g)
  skip : Measurable (fun i => (D i).skip)
  domain : Set (Ξ × P)
  feasible : MeasurableSet domain
  anchor : Ξ × P → Anchor
  left : Measurable (fun q => (anchor q).A)
  right : Measurable (fun q => (anchor q).B)
  u : Measurable (fun q => (anchor q).u)
  w : Measurable (fun q => (anchor q).w)
  cost : Measurable (fun q => (anchor q).D)
  mem : ∀ i a, a ∈ (D i).anchors ↔ ∃ p, (i,p) ∈ domain ∧ anchor (i,p) = a

/-- The only projection property used below. -/
def Projects (μ : Measure X) (P : Type*) [MeasurableSpace P] : Prop :=
  ∀ s : Set (X × P), MeasurableSet s → NullMeasurableSet {x | ∃ p, (x,p) ∈ s} μ

private theorem both {f g : X → Prop}
    (hf : MeasurableSet {x | f x}) (hg : MeasurableSet {x | g x}) :
    MeasurableSet {x | f x ∧ g x} := hf.inter hg

private theorem null_exists {ι : Type*} [Countable ι] {f : X → ι → Prop}
    (h : ∀ i, NullMeasurableSet {x | f x i} μ) :
    NullMeasurableSet {x | ∃ i, f x i} μ := by
  rw [show {x | ∃ i, f x i} = ⋃ i, {x | f x i} by ext; simp]
  exact NullMeasurableSet.iUnion h

private theorem null_forall {ι : Type*} [Countable ι] {f : X → ι → Prop}
    (h : ∀ i, NullMeasurableSet {x | f x i} μ) :
    NullMeasurableSet {x | ∀ i, f x i} μ := by
  rw [show {x | ∀ i, f x i} = ⋂ i, {x | f x i} by ext; simp]
  exact NullMeasurableSet.iInter h

variable {i : X → Ξ} {W : X → ℝ → ℝ} {z : X → ℝ} {C : Set ℝ}

/-- A measurable time or an auxiliary time coordinate may be substituted
for z. Only joint measurability of the motion as a real function is used. -/
theorem error_meas (d : Params D P) (hi : Measurable i)
    (hw : Measurable (Function.uncurry W)) (hz : Measurable z) :
    Measurable (fun x => error (D (i x)) (W x) (z x)) := by
  have hu (t : X → ℝ) (ht : Measurable t) : Measurable (fun x => W x (t x)) :=
    hw.comp (measurable_id.prodMk ht)
  have hτ : Measurable (fun x => (D (i x)).τ) := d.clock.comp hi
  exact (hu z hz).add ((((d.endpoint.comp hi).sub (hu _ hτ)).div hτ).mul hz)

theorem score_meas (d : Params D P) (hi : Measurable i)
    (hw : Measurable (Function.uncurry W)) (hz : Measurable z)
    {p : X → P} (hp : Measurable p) :
    Measurable (fun x => value (D (i x)) (W x) (z x) (d.anchor (i x,p x))) := by
  have ha : Measurable (fun x => (d.anchor (i x,p x)).A) := d.left.comp (hi.prodMk hp)
  have hb : Measurable (fun x => (d.anchor (i x,p x)).B) := d.right.comp (hi.prodMk hp)
  have hu : Measurable (fun x => (d.anchor (i x,p x)).u) := d.u.comp (hi.prodMk hp)
  have hv : Measurable (fun x => (d.anchor (i x,p x)).w) := d.w.comp (hi.prodMk hp)
  have hd : Measurable (fun x => (d.anchor (i x,p x)).D) := d.cost.comp (hi.prodMk hp)
  have hg : Measurable (fun x => (D (i x)).g) := d.trend.comp hi
  have he := error_meas d hi hw hz
  unfold value ScanProxy.score
  fun_prop

private theorem lift_motion {Y : Type*} [MeasurableSpace Y]
    (hw : Measurable (Function.uncurry W)) :
    Measurable (Function.uncurry (fun q : X × Y => W q.1)) :=
  hw.comp (measurable_fst.fst.prodMk measurable_snd)

theorem exceeds_at (d : Params D P) (h : Projects μ P) (hi : Measurable i)
    (hw : Measurable (Function.uncurry W)) (hz : Measurable z) (v : ℝ) :
    NullMeasurableSet {x | ∃ a ∈ (D (i x)).anchors, v < value (D (i x)) (W x) (z x) a} μ := by
  let s := {q : X × P | (i q.1,q.2) ∈ d.domain ∧
    v < value (D (i q.1)) (W q.1) (z q.1) (d.anchor (i q.1,q.2))}
  have hm : MeasurableSet s := both (((hi.comp measurable_fst).prodMk measurable_snd) d.feasible)
    (measurableSet_lt measurable_const (score_meas d (hi.comp measurable_fst)
      (lift_motion hw) (hz.comp measurable_fst) measurable_snd))
  convert h s hm using 1
  ext x
  constructor
  · rintro ⟨a,ha,hv⟩
    obtain ⟨p,hp,rfl⟩ := (d.mem _ _).mp ha
    exact ⟨p,hp,hv⟩
  rintro ⟨p,hp,hv⟩
  exact ⟨_,(d.mem _ _).mpr ⟨p,hp,rfl⟩,hv⟩


theorem exceeds_in (d : Params D P) (h : Projects μ (ℝ × P)) (hi : Measurable i)
    (hw : Measurable (Function.uncurry W)) (hc : MeasurableSet C) (v : ℝ) :
    NullMeasurableSet {x | ∃ t ∈ C, t ∈ Icc 0 (D (i x)).τ ∧
      ∃ a ∈ (D (i x)).anchors, v < value (D (i x)) (W x) t a} μ := by
  let s := {q : X × ℝ × P | q.2.1 ∈ C ∧
    (0 ≤ q.2.1 ∧ q.2.1 ≤ (D (i q.1)).τ) ∧ (i q.1,q.2.2) ∈ d.domain ∧
    v < value (D (i q.1)) (W q.1) q.2.1 (d.anchor (i q.1,q.2.2))}
  have hm : MeasurableSet s := by
    refine both (measurable_snd.fst hc) (both (both ?_ ?_) (both ?_ ?_))
    · exact measurableSet_le measurable_const measurable_snd.fst
    · exact measurableSet_le measurable_snd.fst (d.clock.comp (hi.comp measurable_fst))
    · exact ((hi.comp measurable_fst).prodMk measurable_snd.snd) d.feasible
    exact measurableSet_lt measurable_const (score_meas d (hi.comp measurable_fst)
      (lift_motion hw) measurable_snd.fst measurable_snd.snd)
  convert h s hm using 1
  ext x
  constructor
  · rintro ⟨t,ht,ht',a,ha,hv⟩
    obtain ⟨p,hp,rfl⟩ := (d.mem _ _).mp ha
    exact ⟨(t,p),ht,ht',hp,hv⟩
  rintro ⟨⟨t,p⟩,ht,ht',hp,hv⟩
  exact ⟨t,ht,ht',_,(d.mem _ _).mpr ⟨p,hp,rfl⟩,hv⟩

def ceiling (d : Table) (U : ℝ → ℝ) (C : Set ℝ) (v : ℝ) : Prop :=
  ∀ y ∈ rivals d U C, y ≤ v

theorem ceiling_null (d : Params D P) (h : Projects μ (ℝ × P)) (hi : Measurable i)
    (hw : Measurable (Function.uncurry W)) (hc : MeasurableSet C) (v : ℝ) :
    NullMeasurableSet {x | ceiling (D (i x)) (W x) C v} μ := by
  have hm : MeasurableSet {x | (D (i x)).skip ≤ v} :=
    measurableSet_le (d.skip.comp hi) measurable_const
  convert hm.nullMeasurableSet.inter (exceeds_in d h hi hw hc.compl v).compl using 1
  ext x
  constructor
  · intro hx
    refine ⟨hx _ (.inl rfl),?_⟩
    rintro ⟨t,ht,ht',a,ha,hv⟩
    exact (hx _ (.inr ⟨t,ht',ht,a,ha,rfl⟩)).not_gt hv
  rintro ⟨hs,ht⟩ _ (rfl|⟨t,ht',hc',a,ha,rfl⟩)
  · exact hs
  exact le_of_not_gt fun hlt => ht ⟨t,hc',ht',a,ha,hlt⟩

theorem trend_null (d : Params D P) (h : Projects μ P) (hi : Measurable i)
    (hw : Measurable (Function.uncurry W)) (hz : Measurable z) (r H : ℝ) :
    NullMeasurableSet {x | trend (D (i x)) (W x) (z x) r H} μ := by
  let ok := fun (x : X) (a : Anchor) =>
    r ≤ z x - a.A ∧ r ≤ a.B - z x ∧
    |error (D (i x)) (W x) (z x) - a.u| ≤ H ∧ |a.w - error (D (i x)) (W x) (z x)| ≤ H
  let s := {q : X × P | (i q.1,q.2) ∈ d.domain ∧ ¬ok q.1 (d.anchor (i q.1,q.2))}
  have hm : MeasurableSet s := by
    have hv : Measurable (fun q : X × P => (i q.1,q.2)) :=
      (hi.comp measurable_fst).prodMk measurable_snd
    have hu : MeasurableSet {q : X × P | ok q.1 (d.anchor (i q.1,q.2))} := by
      have he : Measurable (fun q : X × P => error (D (i q.1)) (W q.1) (z q.1)) :=
        (error_meas d hi hw hz).comp measurable_fst
      unfold ok
      refine both ?_ (both ?_ (both ?_ ?_))
      · exact measurableSet_le measurable_const ((hz.comp measurable_fst).sub (d.left.comp hv))
      · exact measurableSet_le measurable_const ((d.right.comp hv).sub (hz.comp measurable_fst))
      · exact measurableSet_le (continuous_abs.measurable.comp (he.sub (d.u.comp hv))) measurable_const
      exact measurableSet_le (continuous_abs.measurable.comp ((d.w.comp hv).sub he)) measurable_const
    exact (hv d.feasible).inter hu.compl
  have hg : MeasurableSet {x | 0 ≤ (D (i x)).g} :=
    measurableSet_le measurable_const (d.trend.comp hi)
  convert hg.nullMeasurableSet.inter (h s hm).compl using 1
  ext x
  constructor
  · rintro ⟨hg',ho⟩
    refine ⟨hg',?_⟩
    rintro ⟨p,hp,hbad⟩
    exact hbad (ho _ ((d.mem _ _).mpr ⟨p,hp,rfl⟩))
  rintro ⟨hg',ho⟩
  refine ⟨hg',fun a ha => ?_⟩
  obtain ⟨p,hp,rfl⟩ := (d.mem _ _).mp ha
  exact of_not_not fun h' => ho ⟨p,hp,h'⟩


theorem wins_iff (d : Table) (U : ℝ → ℝ) (C : Set ℝ) (t ε : ℝ) :
    winsAt d U C t ε ↔
      ∃ q : ℚ, ceiling d U C q ∧ ∃ a ∈ d.anchors, (q:ℝ)+ε < value d U t a := by
  constructor
  · rintro ⟨a,ha,η,hη,hh⟩
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
      (sub_lt_self (value d U t a - ε) hη)
    exact ⟨q,fun y hy => by linarith [hh y hy],a,ha,by linarith⟩
  rintro ⟨q,hq,a,ha,hv⟩
  refine ⟨a,ha,value d U t a - (q+ε),sub_pos.mpr hv,?_⟩
  intro y hy
  linarith [hq y hy]

theorem near_rat_iff (d : Table) (U : ℝ → ℝ) (C : Set ℝ) (t ε : ℝ) :
    near d U C t ε ↔ ∀ η : {x : ℚ // 0 < (x:ℝ)}, ∃ q : ℚ, ceiling d U C q ∧
      ∃ a ∈ d.anchors, (q:ℝ)-ε-η.val < value d U t a := by
  constructor
  · intro hn η
    obtain ⟨a,ha,hh⟩ := hn (η.val/2) (half_pos η.property)
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show value d U t a + ε + η.val/2 <
      value d U t a + ε + η.val by linarith [η.property])
    exact ⟨q,fun y hy => (hh y hy).trans hq.le,a,ha,by linarith⟩
  intro hn s hs
  obtain ⟨η,hη,hη'⟩ := exists_rat_btwn hs
  obtain ⟨q,hq,a,ha,hv⟩ := hn ⟨η,hη⟩
  refine ⟨a,ha,fun y hy => ?_⟩
  change (q:ℝ)-ε-η < value d U t a at hv
  linarith [hq y hy]


theorem winsAt_null (d : Params D P) (hp : Projects μ P) (h : Projects μ (ℝ × P))
    (hi : Measurable i) (hw : Measurable (Function.uncurry W))
    (hc : MeasurableSet C) (hz : Measurable z) (ε : ℝ) :
    NullMeasurableSet {x | winsAt (D (i x)) (W x) C (z x) ε} μ := by
  simp_rw [wins_iff]
  apply null_exists
  intro q
  exact (ceiling_null d h hi hw hc q).inter (exceeds_at d hp hi hw hz (q+ε))

theorem near_null (d : Params D P) (hp : Projects μ P) (h : Projects μ (ℝ × P))
    (hi : Measurable i) (hw : Measurable (Function.uncurry W))
    (hc : MeasurableSet C) (hz : Measurable z) (ε : ℝ) :
    NullMeasurableSet {x | near (D (i x)) (W x) C (z x) ε} μ := by
  simp_rw [near_rat_iff]
  apply null_forall
  intro η
  apply null_exists
  intro q
  exact (ceiling_null d h hi hw hc q).inter (exceeds_at d hp hi hw hz (q-ε-η.val))

theorem win_somewhere_null (d : Params D P) (h : Projects μ (ℝ × P))
    (hi : Measurable i) (hw : Measurable (Function.uncurry W))
    (hc : MeasurableSet C) (ε : ℝ) :
    NullMeasurableSet {x | ∃ t ∈ C, t ∈ Icc 0 (D (i x)).τ ∧
      winsAt (D (i x)) (W x) C t ε} μ := by
  have hm : NullMeasurableSet {x | ∃ q : ℚ, ceiling (D (i x)) (W x) C q ∧
      ∃ t ∈ C, t ∈ Icc 0 (D (i x)).τ ∧
      ∃ a ∈ (D (i x)).anchors, (q:ℝ)+ε < value (D (i x)) (W x) t a} μ := by
    apply null_exists
    intro q
    exact (ceiling_null d h hi hw hc q).inter (exceeds_in d h hi hw hc (q+ε))
  convert hm using 1
  ext x
  simp only [mem_ofPred_eq,wins_iff]
  constructor
  · rintro ⟨t,ht,hτ,q,hq,hv⟩
    exact ⟨q,hq,t,ht,hτ,hv⟩
  rintro ⟨q,hq,t,ht,hτ,hv⟩
  exact ⟨t,ht,hτ,q,hq,hv⟩


theorem projects [StandardBorelSpace X] [SFinite μ] [StandardBorelSpace P] :
    Projects μ P := by
  let := upgradeStandardBorel X
  exact fun _ hs => ScanAnalytic.exists_mem hs

private theorem eval_meas {p : X → Path} {t : X → ℝ} (hp : Measurable p)
    (ht : Measurable t) : Measurable (fun x => p x (t x)) :=
  (show Continuous (fun q : Path × ℝ => q.1 q.2) by fun_prop).measurable.comp
    (hp.prodMk ht)

theorem point_meas {y : X → View} (hy : Measurable y) (u : ℝ) :
    Measurable (fun x => point u (y x)) :=
  measurable_const.add hy.snd.snd.snd

theorem replay_meas {y : X → View} {t : X → ℝ} (hy : Measurable y)
    (ht : Measurable t) (u T : ℝ) : Measurable (fun x => replay u T (y x) (t x)) := by
  have hu := (ContinuousMap.measurable_eval u).comp hy.fst.fst
  refine Measurable.ite (measurableSet_eq_fun ht (point_meas hy u)) (hu.add hy.snd.snd.fst) ?_
  refine Measurable.ite (measurableSet_le ht measurable_const) (eval_meas hy.fst.fst ht) ?_
  exact (hu.add hy.snd.fst).add (eval_meas hy.fst.snd (ht.sub_const _))

theorem replay_joint (u T : ℝ) :
    Measurable (Function.uncurry (fun q : Ξ × View => replay u T q.2)) :=
  replay_meas measurable_fst.snd measurable_snd u T

variable [StandardBorelSpace Ξ] [StandardBorelSpace P]

theorem strict_null (d : Params D P) {ν : Measure (Ξ × Path)} [SFinite ν]
    (hc : MeasurableSet C) (ε : ℝ) : NullMeasurableSet (strict D C ε) ν := by
  have hm : Measurable (Function.uncurry (fun q : Ξ × Path => (q.2 : ℝ → ℝ))) :=
    eval_meas measurable_fst.snd measurable_snd
  exact win_somewhere_null d projects measurable_fst hm hc ε

theorem decisive_null (d : Params D P) {ν : Measure (Ξ × View)} [SFinite ν]
    (o T L B V ε : ℝ) :
    NullMeasurableSet (ScanLowerShift.decisive D o T L B V ε) ν := by
  have hm : MeasurableSet {q : Ξ × View | o+T ≤ (D q.1).τ} :=
    measurableSet_le measurable_const (d.clock.comp measurable_fst)
  have hp : MeasurableSet {q : Ξ × View | point o q.2 ∈ Ioo o (o+T)} :=
    (point_meas measurable_snd o) measurableSet_Ioo
  have hi : MeasurableSet {q : Ξ × View | ScanEnvelope.inside T L B V q.2.2} :=
    measurable_snd.snd (ScanEnvelope.inside_meas ..)
  exact hm.nullMeasurableSet.inter (hp.nullMeasurableSet.inter (hi.nullMeasurableSet.inter
    (winsAt_null d projects projects measurable_fst (replay_joint o T)
      measurableSet_Ioo (point_meas measurable_snd o) ε)))


theorem revealed_null (d : Params D P) {ν : Measure (Ξ × View)} [SFinite ν]
    (o T b δ ε r H A : ℝ) :
    NullMeasurableSet (revealed D o T b δ ε r H A) ν := by
  let U := fun q : Ξ × View => replay (o+b) T q.2
  let z := fun q : Ξ × View => point (o+b) q.2
  let p := o+b+T
  have hz : Measurable z := point_meas measurable_snd _
  have hu : Measurable (Function.uncurry U) := replay_joint _ _
  have ht : MeasurableSet {q : Ξ × View | p+b ≤ (D q.1).τ} :=
    measurableSet_le measurable_const (d.clock.comp measurable_fst)
  have hg : MeasurableSet {q : Ξ × View | 2*ε < δ * ((D q.1).g * (2*r) - 4*H/r)} :=
    measurableSet_lt measurable_const
      (measurable_const.mul (((d.trend.comp measurable_fst).mul_const _).sub_const _))
  have hi (x y : ℝ) : MeasurableSet {q : Ξ × View | |U q x - U q y| ≤ A} := by
    have hm (s : ℝ) : Measurable (fun q => U q s) :=
      replay_meas measurable_snd measurable_const _ _
    exact measurableSet_le (continuous_abs.measurable.comp ((hm x).sub (hm y))) measurable_const
  exact ht.nullMeasurableSet.inter (hg.nullMeasurableSet.inter
    (((hi (o+b) o).inter (hi (p+b) p)).nullMeasurableSet.inter
      ((trend_null d projects measurable_fst hu hz r H).inter
        (near_null d projects projects measurable_fst hu measurableSet_Ioo hz ε))))

end OracleCount.Penalised.Extreme.Fast.ScanWinMeas
