module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Amplification on many disjoint trials

The conditional trial selection can be made separately at each good exterior.
Only the event of success somewhere among all available trials needs to be
measurable jointly in the exterior and child paths. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {ι β X : Type*} [Fintype ι] [Fintype β] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

/-- Flatten an independent rectangular array. -/
theorem trial_array (ι β : Type*) [Fintype ι] [Fintype β] (μ : Measure X)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (MeasurableEquiv.curry ι β X).symm
      (Measure.pi (fun _ : ι => Measure.pi (fun _ : β => μ)))
      (Measure.pi (fun _ : ι × β => μ)) := by
  refine ⟨(MeasurableEquiv.curry ι β X).symm.measurable, Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  rw [Measure.map_apply (MeasurableEquiv.curry ι β X).symm.measurable
    (MeasurableSet.univ_pi hs)]
  have he : (MeasurableEquiv.curry ι β X).symm ⁻¹' univ.pi s =
      univ.pi (fun i => univ.pi (fun j => s (i,j))) := by
    ext x
    simp [Set.mem_pi,Prod.forall]
  rw [he,Measure.pi_pi,Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun _ _ => Measure.pi_pi _ _

theorem trial_subarray {α : Type*} [Fintype α] (μ : Measure X) [IsProbabilityMeasure μ]
    {g : α → β} (hg : Function.Injective g) :
    MeasurePreserving (fun ω i => ω (g i)) (Measure.pi (fun _ : β => μ))
      (Measure.pi (fun _ : α => μ)) := by
  have hi : iIndepFun (fun i (ω : β → X) => ω i) (Measure.pi (fun _ : β => μ)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨Measurable.of_eval fun _ => measurable_pi_apply _,?_⟩
  rw [(hi.precomp hg).map_fun_eq_pi_map (fun i => (measurable_pi_apply _).aemeasurable)]
  exact congrArg Measure.pi (funext fun i => (measurePreserving_eval _ (g i)).map_eq)

/-- Different trials may use the same child number in different rows.
Within each row every selected child must be distinct. -/
theorem trial_selection (μ : Measure X) [IsProbabilityMeasure μ] (S : Finset (ι → β))
    (hs : ∀ i, Set.InjOn (fun x : ι → β => x i) S) :
    MeasurePreserving (fun ω (x : S) i => ω i (x.val i))
      (Measure.pi (fun _ : ι => Measure.pi (fun _ : β => μ)))
      (Measure.pi (fun _ : S => Measure.pi (fun _ : ι => μ))) := by
  let g := fun p : S × ι => (p.2, p.1.val p.2)
  have hg : Function.Injective g := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    change (i,x.val i) = (j,y.val j) at he
    obtain ⟨rfl,h⟩ := Prod.mk.inj he
    rw [Subtype.ext (hs _ x.property y.property h)]
  exact (trial_array S ι μ).symm.comp ((trial_subarray μ hg).comp (trial_array ι β μ))

/-- Failure for a single perturbation vector requires failure in all selected
trials. Different trials may have different measurable acceptance regions. -/
theorem trial_failure (μ : Measure X) [IsProbabilityMeasure μ] (S : Finset (ι → β))
    (hs : ∀ i, Set.InjOn (fun x : ι → β => x i) S)
    (A : S → Set (ι → X)) (ha : ∀ x, MeasurableSet (A x)) {p : ℝ}
    (hp : ∀ x, p ≤ (Measure.pi (fun _ : ι => μ)).real (A x)) :
    (Measure.pi (fun _ : ι => Measure.pi (fun _ : β => μ))).real
      {ω | ∀ x : S, (fun i => ω i (x.val i)) ∉ A x} ≤ (1-p)^S.card := by
  let E := univ.pi fun x : S => (A x)ᶜ
  have hm : MeasurableSet E := MeasurableSet.univ_pi fun x => (ha x).compl
  have he : {ω : ι → β → X | ∀ x : S, (fun i => ω i (x.val i)) ∉ A x} =
      (fun ω (x : S) i => ω i (x.val i)) ⁻¹' E := by
    ext ω
    simp [E,Set.mem_pi]
  rw [he,measureReal_def,(trial_selection μ S hs).measure_preimage hm.nullMeasurableSet,
    Measure.pi_pi,ENNReal.toReal_prod]
  refine (Finset.prod_le_prod₀ (g := fun _ => 1-p) (fun _ _ => ENNReal.toReal_nonneg)
    (fun x _ => ?_)).trans_eq ?_
  · change (Measure.pi _).real (A x)ᶜ ≤ _
    rw [probReal_compl_eq_one_sub (ha x)]
    exact sub_le_sub_left (hp x) _
  simp

variable {N : Type*} [Fintype N]

/-- A common lower bound for any measurable event B guaranteed by one
successful trial per net point. Successes for different points may use
different trials. -/
theorem trial_amplify (μ : Measure X) [IsProbabilityMeasure μ] (S : Finset (ι → β))
    (hs : ∀ i, Set.InjOn (fun x : ι → β => x i) S)
    (A : N → S → Set (ι → X)) (ha : ∀ v x, MeasurableSet (A v x)) {p : ℝ}
    (hp : ∀ v x, p ≤ (Measure.pi (fun _ : ι => μ)).real (A v x))
    {B : Set (ι → β → X)} (hb : MeasurableSet B)
    (hsucc : ∀ ω : ι → β → X, (∀ v, ∃ x : S, (fun i => ω i (x.val i)) ∈ A v x) → ω ∈ B) :
    1 - Fintype.card N * (1-p)^S.card ≤
      (Measure.pi (fun _ : ι => Measure.pi (fun _ : β => μ))).real B := by
  let Q := Measure.pi (fun _ : ι => Measure.pi (fun _ : β => μ))
  let E := fun v : N => {ω : ι → β → X | ∀ x : S, (fun i => ω i (x.val i)) ∉ A v x}
  have he : Bᶜ ⊆ ⋃ v, E v := by
    intro ω hω
    have hn := mt (hsucc ω) hω
    push Not at hn
    exact mem_iUnion.mpr hn
  have h : Q.real Bᶜ ≤ Fintype.card N * (1-p)^S.card := calc
    _ ≤ Q.real (⋃ v, E v) := measureReal_mono he
    _ ≤ ∑ v, Q.real (E v) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _v : N, (1-p)^S.card :=
      Finset.sum_le_sum fun v _ => trial_failure μ S hs _ (ha v) (hp v)
    _ = _ := by simp
  rw [probReal_compl_eq_one_sub hb] at h
  exact sub_le_comm.mp h

/-- A lower bound on the fibers over a good exterior set gives a lower
bound on the unconditional probability by Fubini. -/
theorem exterior_lower {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Y} {Q : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {E : Set Y} (he : MeasurableSet E) {B : Set (Y × Z)} (hb : MeasurableSet B)
    {q : ℝ} (hq : 0 ≤ q) (hf : ∀ y ∈ E, q ≤ Q.real (Prod.mk y ⁻¹' B)) :
    P.real E * q ≤ (P.prod Q).real B := by
  have hle : P E * ENNReal.ofReal q ≤ (P.prod Q) B := by
    rw [Measure.prod_apply hb, mul_comm, ← setLIntegral_const, ← lintegral_indicator he]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy]
      exact ENNReal.ofReal_le_of_le_toReal (hf y hy)
    rw [indicator_of_notMem hy]
    exact zero_le
  have h := ENNReal.toReal_mono (measure_ne_top _ _) hle
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hq] at h

/-- Selection requires no measurability in y. Both S and the acceptance
regions may be chosen afresh after fixing the exterior. The event B can
for instance allow any active trial, including those outside S. -/
theorem trial_amplify_prod {Y : Type*} [MeasurableSpace Y] {P : Measure Y}
    [IsProbabilityMeasure P] (μ : Measure X) [IsProbabilityMeasure μ]
    {E : Set Y} (he : MeasurableSet E)
    {B : Set (Y × (ι → β → X))} (hb : MeasurableSet B)
    {p q : ℝ} (hq : 0 ≤ q)
    (hw : ∀ y ∈ E, ∃ S : Finset (ι → β),
      (∀ i, Set.InjOn (fun x : ι → β => x i) S) ∧
      q ≤ 1 - Fintype.card N * (1-p)^S.card ∧
      ∃ A : N → S → Set (ι → X), (∀ v x, MeasurableSet (A v x)) ∧
        (∀ v x, p ≤ (Measure.pi (fun _ : ι => μ)).real (A v x)) ∧
        ∀ ω : ι → β → X, (∀ v, ∃ x : S, (fun i => ω i (x.val i)) ∈ A v x) → (y,ω) ∈ B) :
    P.real E * q ≤ (P.prod (Measure.pi (fun _ : ι => Measure.pi (fun _ : β => μ)))).real B := by
  refine exterior_lower he hb hq fun y hy => ?_
  obtain ⟨S,hs,hl,A,ha,hp,hsucc⟩ := hw y hy
  exact hl.trans (trial_amplify μ S hs A ha hp (measurable_prodMk_left hb) hsucc)

end OracleCount.PseudoRegular
