module
public import Penalised.FastOuterCompare
public import Penalised.FastOuterCode
public import Penalised.FastScanWinMeas
public import Penalised.Select
import Mathlib.Tactic

/-! Events for actual selected cuts. We use joint measurability of
membership in the fitted partition, up to a null set of samples. This
holds for the countably coded estimator and for a measurable sequence
of real endpoints. Testing membership separately at each fixed bin,
as in the default measurable space on Finset, would be weaker. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EventMeas
open MeasureTheory Set Real OuterCode ShapeInterface ShapeReplace

variable {n : ℕ}

def cuts (fit : (Fin n → ℝ) → Bins) (d y h : ℝ) (I : Set ℝ) :=
  {X | ∃ t ∈ I, OuterCompare.Has (fit X) d y h t}

def marks (fit : (Fin n → ℝ) → Bins) (d y h : ℝ) (I : Set ℝ) :=
  {X | ∃ t ∈ I, ∃ l u r, Cut (fit X) d l (y+h*t) u r ∧ u ≠ y+h*t}

def failure (fit : (Fin n → ℝ) → Bins) (d y h : ℝ) (I : Set ℝ) (w δ α z : ℝ) :=
  {X | ∃ t ∈ I, ∃ l u r, Cut (fit X) d l (y+h*t) u r ∧
    ¬ ShapeSwap.Optimal w δ α z X l r (y+h*t) u}

/-- A Borel graph version of all bins simultaneously on one conull set. -/
def Observable (fit : (Fin n → ℝ) → Bins) (μ : Measure (Fin n → ℝ)) : Prop :=
  ∃ F : (Fin n → ℝ) → Bins, fit =ᵐ[μ] F ∧
    MeasurableSet {q : (Fin n → ℝ) × (ℝ × ℝ) | q.2 ∈ F q.1}

variable {μ : Measure (Fin n → ℝ)} {fit : (Fin n → ℝ) → Bins}
  {d y h w δ α z : ℝ} {I : Set ℝ}

theorem of_code {c : (Fin n → ℝ) → Code} (hc : AEMeasurable c μ)
    (he : fit =ᵐ[μ] (fun X => decode (c X))) : Observable fit μ := by
  refine ⟨fun X => decode (hc.mk c X),?_,
    mem_of_meas (hc.measurable_mk.comp measurable_fst) measurable_snd⟩
  filter_upwards [he,hc.ae_eq_mk] with X hx hc' using hx.trans (congrArg decode hc')

theorem of_coded (hc : Coded fit) (μ : Measure (Fin n → ℝ)) : Observable fit μ := by
  obtain ⟨grid,index,hi,he⟩ := hc
  apply of_code (((measurable_of_countable fun k => encode (grid k)).comp hi).aemeasurable)
  exact Filter.Eventually.of_forall fun X => by simp [he]

/-- For an estimator using a countable menu of possible bins, the
ordinary Finset-valued measurability assumption also suffices. -/
theorem of_menu (hf : AEMeasurable fit μ) {E : Set (ℝ × ℝ)} (hE : E.Countable)
    (he : ∀ᵐ X ∂μ, ∀ e ∈ fit X, e ∈ E) : Observable fit μ := by
  classical
  let F := fun X => (hf.mk fit X).filter fun e => e ∈ E
  refine ⟨F,?_,?_⟩
  · filter_upwards [hf.ae_eq_mk,he] with X hx h
    unfold F
    rw [← hx,Finset.filter_true_of_mem h]
  have heq : {q : (Fin n → ℝ) × (ℝ × ℝ) | q.2 ∈ F q.1} =
      ⋃ e ∈ E, {q | q.2 = e ∧ e ∈ hf.mk fit q.1} := by
    ext q
    simp [F,Finset.mem_filter,and_comm]
  rw [heq]
  refine MeasurableSet.biUnion hE fun e _ => ?_
  have hm := measurableSet_setOfPred.mpr (measurable_finset_iff.mp hf.measurable_mk e)
  exact (measurableSet_eq_fun measurable_snd measurable_const).inter (measurable_fst hm)

theorem of_countable (hf : AEMeasurable fit μ) (hr : (range fit).Countable) :
    Observable fit μ :=
  of_menu hf (hr.biUnion fun D _ => D.countable_toSet)
    (Filter.Eventually.of_forall fun X _ he => mem_biUnion (mem_range_self X) he)

private theorem coded_set (hc : Coded fit) (P : Bins → Prop) :
    MeasurableSet {X | P (fit X)} := by
  obtain ⟨grid,index,hi,he⟩ := hc
  simp_rw [he]
  exact hi (Set.to_countable {j | P (grid j)}).measurableSet

theorem coded_cuts (hc : Coded fit) (d y h : ℝ) (I : Set ℝ) :
    MeasurableSet (cuts fit d y h I) :=
  coded_set hc fun D => ∃ t ∈ I, OuterCompare.Has D d y h t

theorem coded_marks (hc : Coded fit) (d y h : ℝ) (I : Set ℝ) :
    MeasurableSet (marks fit d y h I) :=
  coded_set hc fun D => ∃ t ∈ I, ∃ l u r, Cut D d l (y+h*t) u r ∧ u ≠ y+h*t

section Feasibility

private def hit (D : Bins) (x : ℝ) := ∃ a ∈ D, a.1 ≤ x ∧ x < a.2

/-- For a variable patch the left endpoint, when the interval is
nonempty, and the right endpoints below r suffice to test coverage. -/
private theorem feasible_iff (w l r : ℝ) (D : Bins) :
    Feasible w l r D ↔
      (∀ a ∈ D, l ≤ a.1 ∧ a.1 < a.2 ∧ a.2 ≤ r ∧ w ≤ a.2-a.1) ∧
      (∀ a ∈ D, ∀ b ∈ D, a = b ∨ a.2 ≤ b.1 ∨ b.2 ≤ a.1) ∧
      (r ≤ l ∨ hit D l) ∧ ∀ a ∈ D, r ≤ a.2 ∨ hit D a.2 := by
  constructor
  · intro h
    refine ⟨fun a ha => ?_,h.1.sep,?_,fun a ha => ?_⟩
    · obtain ⟨hp,hq,hr⟩ := h.1.proper a ha
      exact ⟨hp,hq,hr,h.2 _ ha⟩
    · exact (le_or_gt r l).imp_right fun hlt => h.1.covers l ⟨le_rfl,hlt⟩
    · obtain ⟨hp,hq,_⟩ := h.1.proper a ha
      exact (le_or_gt r a.2).imp_right fun hlt => h.1.covers _ ⟨hp.trans hq.le,hlt⟩
  rintro ⟨hp,hs,hl,hr⟩
  refine ⟨⟨fun x hx => ?_,fun _ _ => ⟨trivial,trivial⟩,hs,?_⟩,fun x hx => (hp x hx).2.2.2⟩
  · obtain ⟨hl,he,hb,_⟩ := hp x hx
    exact ⟨hl,he,hb⟩
  intro t ht
  obtain ⟨a,ha,ha₀,_⟩ := hl.resolve_left (ht.1.trans_lt ht.2).not_ge
  let T := D.filter fun x => x.1 ≤ t
  have hn : T.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,ha₀.trans ht.1⟩⟩
  obtain ⟨x,hx,hmax⟩ := T.exists_max_image Prod.snd hn
  obtain ⟨hd,hxt⟩ := Finset.mem_filter.mp hx
  refine ⟨x,hd,hxt,?_⟩
  by_contra! hu
  obtain ⟨y,hy,hyx,hxy⟩ := (hr x hd).resolve_left (hu.trans_lt ht.2).not_ge
  exact hxy.not_ge (hmax y (Finset.mem_filter.mpr ⟨hy,hyx.trans hu⟩))

variable {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Code} {l t u r : Ω → ℝ} {X : Ω → Fin n → ℝ}

private theorem hit_meas (hc : Measurable c) (ht : Measurable t) :
    MeasurableSet {ω | hit (decode (c ω)) (t ω)} :=
  exists_meas hc fun _ he =>
    (measurableSet_le he.fst ht).inter (measurableSet_lt ht he.snd)

theorem feasible_meas (w : ℝ) (hl : Measurable l) (hr : Measurable r) (hc : Measurable c) :
    MeasurableSet {ω | Feasible w (l ω) (r ω) (decode (c ω))} := by
  simp only [feasible_iff]
  refine MeasurableSet.inter (forall_meas hc ?_) (MeasurableSet.inter (forall_meas hc ?_)
    (MeasurableSet.inter ((measurableSet_le hr hl).union (hit_meas hc hl)) (forall_meas hc ?_)))
  · intro a ha
    exact (measurableSet_le hl ha.fst).inter
      ((measurableSet_lt ha.fst ha.snd).inter ((measurableSet_le ha.snd hr).inter
        (measurableSet_le measurable_const (ha.snd.sub ha.fst))))
  · intro a ha
    exact forall_meas hc fun _ hb => (measurableSet_eq_fun ha hb).union
      ((measurableSet_le ha.snd hb.fst).union (measurableSet_le hb.snd ha.fst))
  · intro a ha
    exact (measurableSet_le hr ha.snd).union (hit_meas hc ha.snd)

private theorem actual_meas (α z : ℝ) (hX : Measurable X) (hl : Measurable l) (hr : Measurable r) :
    Measurable fun ω => ScanPower.actual α z 1 (X ω) (l ω) (r ω) := by
  have hm := mass_meas hX hl hr
  have hh := height_meas hX hl hr
  unfold ScanPower.actual
  exact (((measurable_const.mul (hr.sub hl)).mul ((phi_meas α).comp hh)).sub
    (measurable_const.mul ((hh.pow_const α).mul (measurable_const.sub hm)))).div_const _

private theorem value_meas (α z : ℝ) (hX : Measurable X)
    (hl : Measurable l) (ht : Measurable t) (hu : Measurable u) (hr : Measurable r) :
    Measurable fun ω => ShapeSwap.value α z 1 (X ω) (l ω) (r ω) (t ω) (u ω) :=
  ((actual_meas α z hX hl ht).add (Measurable.ite (measurableSet_eq_fun hu ht)
    measurable_const (actual_meas α z hX ht hu))).add (actual_meas α z hX hu hr)

private theorem fits_meas (w : ℝ) (hl : Measurable l) (ht : Measurable t)
    (hu : Measurable u) (hr : Measurable r) :
    MeasurableSet {ω | ShapeSwap.Fits w (l ω) (r ω) (t ω) (u ω)} := by
  have hf (ω) : ShapeSwap.Fits w (l ω) (r ω) (t ω) (u ω) ↔
      w ≤ t ω-l ω ∧ (u ω = t ω ∨ w ≤ u ω-t ω) ∧ w ≤ r ω-u ω :=
    ⟨fun h => ⟨h.left,h.middle,h.right⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  simp only [hf]
  exact (measurableSet_le measurable_const (ht.sub hl)).inter
    (((measurableSet_eq_fun hu ht).union (measurableSet_le measurable_const (hu.sub ht))).inter
      (measurableSet_le measurable_const (hr.sub hu)))

private def bad (w δ α z : ℝ) (X : Fin n → ℝ) (l t u r : ℝ) (c : Code) :=
  ¬ ShapeSwap.Fits w l r t u ∨
    Feasible w l r (decode c) ∧
      ShapeSwap.value α z 1 X l r t u + δ < criterion α z X (decode c)

private theorem bad_iff (hw : 0 < w) (X : Fin n → ℝ) (l t u r δ α z : ℝ) :
    (∃ c, bad w δ α z X l t u r c) ↔ ¬ ShapeSwap.Optimal w δ α z X l r t u := by
  by_cases h : ShapeSwap.Fits w l r t u
  · have he := h.rescale hw α z 1 X
    rw [one_rpow,div_one] at he
    constructor
    · rintro ⟨c,hc|⟨hf,hlt⟩⟩ ho
      · exact hc h
      · rw [← he] at hlt
        exact hlt.not_ge (ho.bound _ hf)
    intro hn
    by_contra! hh
    exact hn ⟨h,fun F hf => le_of_not_gt fun hlt => hh (encode F)
      (.inr ⟨by simpa using hf,by simpa only [decode_encode,← he] using hlt⟩)⟩
  exact ⟨fun _ ho => h ho.fits,fun _ => ⟨encode ∅,.inl h⟩⟩

private theorem bad_meas (w δ α z : ℝ) (hX : Measurable X) (hl : Measurable l)
    (ht : Measurable t) (hu : Measurable u) (hr : Measurable r) (hc : Measurable c) :
    MeasurableSet {ω | bad w δ α z (X ω) (l ω) (t ω) (u ω) (r ω) (c ω)} :=
  (fits_meas w hl ht hu hr).compl.union ((feasible_meas w hl hr hc).inter
    (measurableSet_lt ((value_meas α z hX hl ht hu hr).add_const δ)
      (criterion_of_meas α measurable_const hX hc)))

end Feasibility

private theorem cut_meas {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Fin n → ℝ}
    {l t u r : Ω → ℝ} (d : ℝ)
    (hf : MeasurableSet {q : (Fin n → ℝ) × (ℝ × ℝ) | q.2 ∈ fit q.1})
    (hX : Measurable X) (hl : Measurable l) (ht : Measurable t)
    (hu : Measurable u) (hr : Measurable r) :
    MeasurableSet {ω | Cut (fit (X ω)) d (l ω) (t ω) (u ω) (r ω)} :=
  (hX.prodMk (hl.prodMk ht) hf).inter ((hX.prodMk (hu.prodMk hr) hf).inter
    ((measurableSet_lt measurable_const (ht.sub hl)).inter
      ((measurableSet_lt measurable_const (hr.sub hu)).inter
        ((measurableSet_eq_fun hu ht).union ((hX.prodMk (ht.prodMk hu) hf).inter
          (measurableSet_le (hu.sub ht) measurable_const))))))

private abbrev Witness := ℝ × ℝ × ℝ × ℝ × Code

variable [SFinite μ]

/-- Project the cut location, both neighbouring bins, and a possible
replacement patch in a single step. In particular no projection of a
completed measurable set is used. -/
private theorem projected (hf : Observable fit μ) (hI : MeasurableSet I) (d y h : ℝ)
    (P : (Fin n → ℝ) → ℝ → ℝ → ℝ → ℝ → Code → Prop)
    (hm : ∀ {Ω : Type} [MeasurableSpace Ω] {X : Ω → Fin n → ℝ} {l t u r : Ω → ℝ}
      {c : Ω → Code}, Measurable X → Measurable l → Measurable t → Measurable u →
        Measurable r → Measurable c →
        MeasurableSet {ω | P (X ω) (l ω) (t ω) (u ω) (r ω) (c ω)}) :
    NullMeasurableSet {X | ∃ t ∈ I, ∃ l u r,
      Cut (fit X) d l (y+h*t) u r ∧ ∃ c, P X l (y+h*t) u r c} μ := by
  obtain ⟨F,he,hF⟩ := hf
  let S := {q : (Fin n → ℝ) × Witness | q.2.1 ∈ I ∧
    Cut (F q.1) d q.2.2.1 (y+h*q.2.1) q.2.2.2.1 q.2.2.2.2.1 ∧
    P q.1 q.2.2.1 (y+h*q.2.1) q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2}
  have ht : Measurable fun q : (Fin n → ℝ) × Witness => y+h*q.2.1 := by fun_prop
  have hs : MeasurableSet S := (measurable_snd.fst hI).inter
    ((cut_meas d hF measurable_fst measurable_snd.snd.fst ht
      measurable_snd.snd.snd.fst measurable_snd.snd.snd.snd.fst).inter
      (hm measurable_fst measurable_snd.snd.fst ht measurable_snd.snd.snd.fst
        measurable_snd.snd.snd.snd.fst measurable_snd.snd.snd.snd.snd))
  let : StandardBorelSpace (ℝ × ℝ × Code) := by infer_instance
  refine (ScanWinMeas.projects (μ := μ) S hs).congr ?_
  filter_upwards [he] with X hx
  simp only [hx]
  constructor
  · rintro ⟨⟨t,l,u,r,c⟩,ht',hcut,hc⟩
    exact ⟨t,ht',l,u,r,hcut,c,hc⟩
  · rintro ⟨t,ht',l,u,r,hcut,c,hc⟩
    exact ⟨(t,l,u,r,c),ht',hcut,hc⟩

theorem cuts_null (hf : Observable fit μ) (d y h : ℝ) (hI : MeasurableSet I) :
    NullMeasurableSet (cuts fit d y h I) μ := by
  have hp := projected hf hI d y h (fun _ _ _ _ _ _ => True)
    (by intros; simp)
  simpa only [exists_const, and_true,cuts,OuterCompare.Has] using hp

theorem marks_null (hf : Observable fit μ) (d y h : ℝ) (hI : MeasurableSet I) :
    NullMeasurableSet (marks fit d y h I) μ := by
  have hp := projected hf hI d y h (fun _ _ t u _ _ => u ≠ t)
    (fun _ _ ht hu _ _ => (measurableSet_eq_fun hu ht).compl)
  simpa only [exists_const,marks] using hp

theorem failure_null (hf : Observable fit μ) (d y h : ℝ) (hI : MeasurableSet I)
    (hw : 0 < w) (δ α z : ℝ) :
    NullMeasurableSet (failure fit d y h I w δ α z) μ := by
  have hp := projected hf hI d y h (bad w δ α z) (bad_meas w δ α z)
  simpa only [bad_iff hw,failure] using hp

end OracleCount.Penalised.Extreme.Fast.EventMeas
