module
public import Penalised.FastScore
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-! A Polish parameter space for exterior partitions. A code stores a
finite prefix of a sequence of endpoint pairs. Repetitions are allowed
and decoded only once, even in sums that depend on the sample. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterCode
open MeasureTheory Real Set

abbrev Code := ℕ × (ℕ → ℝ × ℝ)

def decode (c : Code) : Bins := (Finset.range c.1).image c.2

/-- A right inverse, including for the empty set of bins. -/
def encode (D : Bins) : Code :=
  (D.card,fun i => if h : i < D.card then (D.equivFin.symm ⟨i,h⟩).val else (0,0))

@[simp] theorem decode_encode (D : Bins) : decode (encode D) = D := by
  ext e
  simp only [decode,encode,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [dite_eq_left hi]
    exact Subtype.property _
  intro he
  let i := D.equivFin ⟨e,he⟩
  refine ⟨i.val,i.isLt,?_⟩
  rw [dite_eq_left i.isLt]
  exact congrArg Subtype.val (D.equivFin.symm_apply_apply ⟨e,he⟩)

theorem decode_surjective : Function.Surjective decode :=
  fun D => ⟨encode D,decode_encode D⟩

variable {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Code}
  {P : Ω → ℝ × ℝ → Prop} {e : Ω → ℝ × ℝ}

theorem exists_meas (hc : Measurable c)
    (hp : ∀ e : Ω → ℝ × ℝ, Measurable e → MeasurableSet {ω | P ω (e ω)}) :
    MeasurableSet {ω | ∃ a ∈ decode (c ω), P ω a} := by
  simp only [decode,Finset.mem_image,Finset.mem_range,exists_exists_and_eq_and,ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  exact (measurableSet_lt measurable_const hc.fst).inter
    (hp _ ((measurable_pi_apply i).comp hc.snd))

theorem forall_meas (hc : Measurable c)
    (hp : ∀ e : Ω → ℝ × ℝ, Measurable e → MeasurableSet {ω | P ω (e ω)}) :
    MeasurableSet {ω | ∀ a ∈ decode (c ω), P ω a} := by
  simp only [decode,Finset.forall_mem_image,Finset.mem_range,ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurableSet_lt measurable_const hc.fst).imp
    (hp _ ((measurable_pi_apply i).comp hc.snd))

theorem mem_of_meas (hc : Measurable c) (he : Measurable e) :
    MeasurableSet {ω | e ω ∈ decode (c ω)} := by
  have hm := exists_meas (P := fun ω u => e ω = u) hc
    (fun _ hu => measurableSet_eq_fun he hu)
  simpa using hm

theorem mem_meas : MeasurableSet {z : Code × (ℝ × ℝ) | z.2 ∈ decode z.1} :=
  mem_of_meas measurable_fst measurable_snd

theorem decode_meas : Measurable decode := by
  rw [measurable_finset_iff]
  exact fun a => measurableSet_setOfPred.mp (mem_of_meas measurable_id (measurable_const (a := a)))


private def hit (D : Bins) (x : ℝ) := ∃ a ∈ D, a.1 ≤ x ∧ x < a.2

/-- It is enough to check coverage at zero and the right endpoints
strictly below one. For an arbitrary t, maximise the right endpoint among
the bins starting at or before t. -/
private theorem valid_iff (w : ℝ) (D : Bins) :
    Valid w D ↔
      (∀ a ∈ D, 0 ≤ a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 1 ∧ w ≤ a.2-a.1) ∧
      (∀ a ∈ D, ∀ b ∈ D, a = b ∨ a.2 ≤ b.1 ∨ b.2 ≤ a.1) ∧
      hit D 0 ∧ ∀ a ∈ D, 1 ≤ a.2 ∨ hit D a.2 := by
  constructor
  · intro h
    refine ⟨fun a ha => ?_,h.1.sep,h.1.covers 0 ⟨le_rfl,zero_lt_one⟩,fun a ha => ?_⟩
    · obtain ⟨hp,hq,hr⟩ := h.1.proper a ha
      exact ⟨hp,hq,hr,h.2 _ ha⟩
    rcases le_or_gt 1 a.2 with h1|h1
    · exact Or.inl h1
    obtain ⟨hp,hq,_⟩ := h.1.proper a ha
    exact Or.inr (h.1.covers _ ⟨hp.trans hq.le,h1⟩)
  rintro ⟨hp,hs,⟨a,ha,ha₀,_⟩,hr⟩
  refine ⟨⟨fun x hx => ?_,fun _ _ => ⟨trivial,trivial⟩,hs,?_⟩,fun x hx => (hp x hx).2.2.2⟩
  · obtain ⟨hl,he,hb,_⟩ := hp x hx
    exact ⟨hl,he,hb⟩
  intro t ht
  let T := D.filter fun x => x.1 ≤ t
  have hn : T.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,ha₀.trans ht.1⟩⟩
  obtain ⟨x,hx,hmax⟩ := T.exists_max_image Prod.snd hn
  obtain ⟨hd,hxt⟩ := Finset.mem_filter.mp hx
  refine ⟨x,hd,hxt,?_⟩
  by_contra! hu
  obtain ⟨y,hy,hyx,hxy⟩ := (hr x hd).resolve_left (hu.trans_lt ht.2).not_ge
  exact hxy.not_ge (hmax y (Finset.mem_filter.mpr ⟨hy,hyx.trans hu⟩))

private theorem hit_meas (hc : Measurable c) {x : Ω → ℝ} (hx : Measurable x) :
    MeasurableSet {ω | hit (decode (c ω)) (x ω)} :=
  exists_meas hc fun _ ha =>
    (measurableSet_le ha.fst hx).inter (measurableSet_lt hx ha.snd)

/-- The width constraint may also vary with the parameters. -/
theorem valid_of_meas (hc : Measurable c) {w : Ω → ℝ} (hw : Measurable w) :
    MeasurableSet {ω | Valid (w ω) (decode (c ω))} := by
  simp only [valid_iff]
  refine MeasurableSet.inter (forall_meas hc ?_) (MeasurableSet.inter (forall_meas hc ?_)
    (MeasurableSet.inter (hit_meas hc measurable_const) (forall_meas hc ?_)))
  · intro a ha
    exact (measurableSet_le measurable_const ha.fst).inter
      ((measurableSet_lt ha.fst ha.snd).inter ((measurableSet_le ha.snd measurable_const).inter
        (measurableSet_le hw (ha.snd.sub ha.fst))))
  · intro a ha
    exact forall_meas hc fun _ hb => (measurableSet_eq_fun ha hb).union
      ((measurableSet_le ha.snd hb.fst).union (measurableSet_le hb.snd ha.fst))
  · intro a ha
    exact (measurableSet_le measurable_const ha.snd).union (hit_meas hc ha.snd)

theorem valid_meas (w : ℝ) : MeasurableSet {c : Code | Valid w (decode c)} :=
  valid_of_meas measurable_id measurable_const

theorem skip_of_meas (hc : Measurable c) {w y b : Ω → ℝ}
    (hw : Measurable w) (hy : Measurable y) (hb : Measurable b) :
    MeasurableSet {ω | Valid (w ω) (decode (c ω)) ∧
      ∃ a ∈ decode (c ω), a.1 ≤ y ω ∧ b ω ≤ a.2} :=
  (valid_of_meas hc hw).inter (exists_meas hc fun _ ha =>
    (measurableSet_le ha.fst hy).inter (measurableSet_le hb ha.snd))

theorem skip_meas (w y b : ℝ) :
    MeasurableSet {c : Code | Valid w (decode c) ∧
      ∃ e ∈ decode c, e.1 ≤ y ∧ b ≤ e.2} :=
  skip_of_meas measurable_id measurable_const measurable_const measurable_const


private theorem sum_image_meas {u : Ω → ℕ → ℝ × ℝ} (hu : Measurable u)
    {g : Ω → ℝ × ℝ → ℝ}
    (hg : ∀ x : Ω → ℝ × ℝ, Measurable x → Measurable fun ω => g ω (x ω))
    (s : Finset ℕ) :
    Measurable fun ω => ∑ e ∈ s.image (u ω), g ω e := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    have hm (j) := (measurable_pi_apply j).comp hu
    have hi : MeasurableSet {ω | u ω i ∈ s.image (u ω)} := by
      simp only [Finset.mem_image,ofPred_exists]
      exact MeasurableSet.iUnion fun j =>
        (measurableSet_setOfPred.mpr measurable_const).inter (measurableSet_eq_fun (hm j) (hm i))
    have he : (fun ω => ∑ e ∈ (insert i s).image (u ω), g ω e) =
        fun ω => if u ω i ∈ s.image (u ω) then ∑ e ∈ s.image (u ω), g ω e
          else g ω (u ω i) + ∑ e ∈ s.image (u ω), g ω e := by
      funext ω
      rw [Finset.image_insert]
      split
      · rwa [Finset.insert_eq_of_mem]
      · exact Finset.sum_insert ‹_›
    rw [he]
    exact Measurable.ite hi ih ((hg _ (hm i)).add ih)

/-- Measurable summation over the decoded set, including codes with
duplicate entries. The kernel may depend jointly on all parameters. -/
theorem sum_meas (hc : Measurable c) {g : Ω → ℝ × ℝ → ℝ}
    (hg : ∀ x : Ω → ℝ × ℝ, Measurable x → Measurable fun ω => g ω (x ω)) :
    Measurable fun ω => ∑ e ∈ decode (c ω), g ω e := by
  have h : Measurable (fun p : Ω × ℕ =>
      ∑ e ∈ (Finset.range p.2).image (c p.1).2, g p.1 e) :=
    measurable_from_prod_countable_left fun k => sum_image_meas hc.snd hg (Finset.range k)
  exact h.comp (measurable_id.prodMk hc.fst)

variable {n : ℕ} {X : Ω → Fin n → ℝ} {l r : Ω → ℝ}

theorem mass_meas (hX : Measurable X) (hl : Measurable l) (hr : Measurable r) :
    Measurable fun ω => sampleMass (X ω) (l ω) (r ω) := by
  unfold sampleMass
  refine Measurable.div_const (Finset.measurable_fun_sum _ fun i _ => ?_) _
  have hi := (measurable_pi_apply i).comp hX
  exact Measurable.ite ((measurableSet_le hl hi).inter (measurableSet_lt hi hr))
    measurable_const measurable_const

theorem height_meas (hX : Measurable X) (hl : Measurable l) (hr : Measurable r) :
    Measurable fun ω => sampleHeight (X ω) (l ω) (r ω) :=
  (mass_meas hX hl hr).div (hr.sub hl)

theorem phi_meas (α : ℝ) : Measurable (Bias.phi α) := by
  unfold Bias.phi
  by_cases ha : α = 0 <;> simp only [ha,↓reduceIte] <;> fun_prop

theorem criterion_of_meas (α : ℝ) {price : Ω → ℝ} (hp : Measurable price)
    (hX : Measurable X) (hc : Measurable c) :
    Measurable fun ω => criterion α (price ω) (X ω) (decode (c ω)) := by
  unfold criterion penalty
  refine (measurable_const.mul (sum_meas hc ?_)).sub (hp.mul (sum_meas hc ?_))
  · exact fun _ he => (he.snd.sub he.fst).mul ((phi_meas α).comp (height_meas hX he.fst he.snd))
  · exact fun _ he => ((height_meas hX he.fst he.snd).pow_const α).mul
      (measurable_const.sub (mass_meas hX he.fst he.snd))

theorem criterion_meas (α price : ℝ) (n : ℕ) :
    Measurable fun z : (Fin n → ℝ) × Code => criterion α price z.1 (decode z.2) :=
  criterion_of_meas α measurable_const measurable_fst measurable_snd

end OracleCount.Penalised.Extreme.Fast.OuterCode
