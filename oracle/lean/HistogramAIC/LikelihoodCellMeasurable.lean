module
public import HistogramAIC.LikelihoodCellInverse
import Mathlib.Tactic

/-! Measurability of the short shift via a countable partition.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Rule

variable {n m : ℕ} {X : Sample n} {g : Rule} {L R l r : ℝ} {f : ℝ → ℝ}

open PoissonGrid MeasureTheory

def rep (X : Sample n) (i : Fin n) : Fin n :=
  (show ∃ j, X j = X i from ⟨i,rfl⟩).choose

theorem rep_eq (X : Sample n) (i : Fin n) : X (rep X i) = X i :=
  (show ∃ j, X j = X i from ⟨i,rfl⟩).choose_spec

theorem rep_congr {Y : Sample n} {i j : Fin n} (h : ∀ k, X k = X i ↔ Y k = Y j) :
    rep X i = rep Y j := by
  unfold rep
  congr 1
  exact funext fun k => propext (h k)

def labels (X : Sample n) (L R : ℝ) :=
  Finset.univ.filter fun i => X i ∈ Ioo L R ∧ rep X i = i

theorem labels_inj (X : Sample n) (L R : ℝ) : InjOn X ↑(labels X L R) := by
  intro i hi j hj hij
  have he : rep X i = rep X j := rep_congr fun k => by rw [hij]
  exact (Finset.mem_filter.mp hi).2.2.symm.trans (he.trans (Finset.mem_filter.mp hj).2.2)

theorem place_label (Y : Sample n) {i : Fin n} (hi : i ∈ labels X L R) :
    place X Y (X i) = Y i := by
  have h : ∃ j, X j = X i := ⟨i,rfl⟩
  rw [place,dite_eq_left h]
  exact congrArg Y (Finset.mem_filter.mp hi).2.2

theorem guard_labels (g : Rule) (X Y : Sample n) (hl : l ≤ L) (hr : R ≤ r) :
    g.guardAt X L R l r Y =
      ∏ i ∈ labels X L R, ∏ j ∈ labels X L R,
        if X i < X j then pairSwitch n g.δ (Y j-Y i) else 1 := by
  let s := (labels X L R).image X
  have sub : s ⊆ cuts X l r := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a,b⟩ := (Finset.mem_filter.mp hi).2.1
    exact mem_cuts ⟨hl.trans a.le,b.le.trans hr⟩ (.inr (.inr ⟨i,rfl⟩))
  have mem (x : ℝ) (hx : x ∈ cuts X l r) (a : L < x) (b : x < R) : x ∈ s := by
    simp only [cuts,Finset.mem_insert,Finset.mem_filter,Finset.mem_image] at hx
    rcases hx with rfl|rfl|⟨⟨i,_,rfl⟩,_⟩
    · exact (hl.not_gt a).elim
    · exact (hr.not_gt b).elim
    refine Finset.mem_image.mpr ⟨rep X i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,?_,rep_congr fun k => by rw [rep_eq X i]⟩,rep_eq X i⟩
    rw [rep_eq X i]
    exact ⟨a,b⟩
  unfold guardAt
  rw [← Finset.prod_subset sub]
  · unfold s
    rw [Finset.prod_image (labels_inj X L R)]
    apply Finset.prod_congr rfl
    intro i hi
    rw [← Finset.prod_subset sub]
    · unfold s
      rw [Finset.prod_image (labels_inj X L R)]
      apply Finset.prod_congr rfl
      intro j hj
      simp only [place_label Y hi,place_label Y hj,(Finset.mem_filter.mp hi).2.1.1,
        (Finset.mem_filter.mp hj).2.1.2,true_and,and_true]
    intro y hy hn
    exact ite_eq_right fun h => hn (mem y hy (h.1.trans h.2.1) h.2.2)
  intro x hx hn
  apply Finset.prod_eq_one
  intro y _
  exact ite_eq_right fun h => hn (mem x hx h.1 (h.2.1.trans h.2.2))


abbrev Code (n : ℕ) := ℕ × (Index n → ℕ) × (Index n → Prop) ×
  (Fin n → Prop) × (Fin n → Prop) × (Fin n → Fin n → Prop)

def code (g : Rule) (L R : ℝ) (X : Sample n) : Code n :=
  (binCount X L R,fun z => binCount X (X z.1) (X z.2),g.eligible X L R,
    fun i => X i ∈ Icc L R,fun i => X i ∈ Ioo L R,fun i j => X i < X j)

theorem code_meas (g : Rule) (L R : ℝ) : Measurable (g.code (n:=n) L R) := by
  have h (i : Fin n) : Measurable (fun X : Sample n => X i) := measurable_pi_apply _
  unfold code
  refine Measurable.prodMk (count_meas measurable_const measurable_const) ?_
  refine Measurable.prodMk (Measurable.of_eval fun z => count_meas (h z.1) (h z.2)) ?_
  refine Measurable.prodMk (Measurable.of_eval fun z =>
    measurableSet_setOfPred.mp (g.eligible_meas z)) ?_
  refine Measurable.prodMk (Measurable.of_eval fun i =>
    measurableSet_setOfPred.mp ((h i) measurableSet_Icc)) ?_
  refine Measurable.prodMk (Measurable.of_eval fun i =>
    measurableSet_setOfPred.mp ((h i) measurableSet_Ioo)) ?_
  exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
    measurableSet_setOfPred.mp (measurableSet_lt (h i) (h j))

variable {Y : Sample n}

theorem labels_eq (h : g.code L R X = g.code L R Y) : labels X L R = labels Y L R := by
  have ho (i j : Fin n) : X i < X j ↔ Y i < Y j :=
    iff_of_eq (congrArg (fun c : Code n => c.2.2.2.2.2 i j) h)
  have hr (i : Fin n) : rep X i = rep Y i := by
    apply rep_congr
    intro k
    simp only [le_antisymm_iff,← not_lt,ho]
  have hm (i : Fin n) : X i ∈ Ioo L R ↔ Y i ∈ Ioo L R :=
    iff_of_eq (congrArg (fun c : Code n => c.2.2.2.2.1 i) h)
  simp only [labels,hm,hr]

theorem guard_code (h : g.code L R X = g.code L R Y) (hl : l ≤ L) (hr : R ≤ r)
    (Z : Sample n) : g.guardAt X L R l r Z = g.guardAt Y L R l r Z := by
  have ho (i j : Fin n) : X i < X j ↔ Y i < Y j :=
    iff_of_eq (congrArg (fun c : Code n => c.2.2.2.2.2 i j) h)
  simp only [guard_labels g _ _ hl hr,labels_eq h,ho]

theorem pulse_code (h : g.code L R X = g.code L R Y) (u : Index n) (s : State n) :
    g.pulse X L R u s = g.pulse Y L R u s := by
  have hc (z : Index n) : rankAt X z = rankAt Y z :=
    congrArg (fun c : Code n => (c.2.1 z : ℝ)) h
  have he (z : Index n) : g.eligible X L R z ↔ g.eligible Y L R z :=
    iff_of_eq (congrArg (fun c : Code n => c.2.2.1 z) h)
  have hm (i : Fin n) : X i ∈ Icc L R ↔ Y i ∈ Icc L R :=
    iff_of_eq (congrArg (fun c : Code n => c.2.2.2.1 i) h)
  simp only [pulse,strength,value,hc,hm]
  iterate 9 congr 1
  apply Finset.prod_congr rfl
  intro v _
  by_cases a : v ≠ u ∧ g.eligible X L R v
  · rw [ite_eq_left a,ite_eq_left ⟨a.1,(he v).mp a.2⟩]
  rw [ite_eq_right a,ite_eq_right (fun b => a ⟨b.1,(he v).mpr b.2⟩)]


variable {A B : Fin m → ℝ}

theorem transport_code [NeZero n] (h : Layout A B l r)
    (e : ∀ i, g.code (A i) (B i) X = g.code (A i) (B i) Y) :
    g.transport X A B l r = g.transport Y A B l r := by
  have ht : g.total X A B l r = g.total Y A B l r := by
    funext s
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨a,b⟩ := h.inside i
    apply congrArg₂ (· * ·) (guard_code (e i) a b _)
    apply Finset.sum_congr rfl
    intro u _
    have hc : binCount X (A i) (B i) = binCount Y (A i) (B i) := congrArg Prod.fst (e i)
    have he : g.eligible X (A i) (B i) u ↔ g.eligible Y (A i) (B i) u :=
      iff_of_eq (congrArg (fun c : Code n => c.2.2.1 u) (e i))
    split
    next hu => rw [ite_eq_left ⟨hc.symm.trans_le hu.1,he.mp hu.2⟩,pulse_code (e i)]
    next hu => rw [ite_eq_right fun k => hu ⟨hc.trans_le k.1,he.mpr k.2⟩]
  unfold transport
  congr 1
  rw [ht]

variable {j : ℕ} {i : Fin (j+1)}

private theorem select {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Countable γ] [MeasurableSingletonClass γ] {C : Sample n → γ}
    (hc : Measurable C) (D : Sample n → Transport n) (eq : ∀ X Y, C X = C Y → D X = D Y)
    (F : Transport n → α → β) (hf : ∀ d, Measurable (F d))
    {Z : α → Sample n} (hz : Measurable Z) : Measurable (fun x => F (D (Z x)) x) := by
  let G : γ × α → β := fun p => F (D (Function.invFun C p.1)) p.2
  have hm : Measurable G := measurable_from_prod_countable_right fun c => hf (D (Function.invFun C c))
  have he : (fun x => F (D (Z x)) x) = fun x => G (C (Z x),x) := by
    funext x
    dsimp only [G]
    rw [eq (Function.invFun C (C (Z x))) (Z x) Function.apply_invFun_apply]
  rw [he]
  exact hm.comp ((hc.comp hz).prodMk measurable_id)

theorem select_transport {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (g : Rule) (n : ℕ) [NeZero n] (h : Layout A B l r)
    (F : Transport n → α → β) (hf : ∀ d, Measurable (F d))
    {Z : α → Sample n} (hz : Measurable Z) :
    Measurable (fun x => F (g.transport (Z x) A B l r) x) := by
  let C : Sample n → Fin m → Code n := fun X k => g.code (A k) (B k) X
  have hc : Measurable C := Measurable.of_eval fun _ => g.code_meas _ _
  exact select hc (fun X => g.transport X A B l r)
    (fun _ _ e => transport_code h (congrFun e)) F hf hz

theorem move_meas (g : Rule) (n : ℕ) [NeZero n] (h : Layout A B (start i) (stop i)) (t : ℝ) :
    Measurable (g.move n A B i t) :=
  g.select_transport n h (fun d => d.shift i t) (fun d => d.shift_meas i t)
    ((decode_meas n).comp (record_meas i))

theorem path_meas (g : Rule) (n : ℕ) [NeZero n] (h : Layout A B l r) (t : ℝ) :
    Measurable (fun X : Sample n => g.path X A B l r t ∘ X) :=
  g.select_transport n h (fun d X => d.motion X t ∘ X) (fun d => d.measurable t) measurable_id


variable [NeZero n] {M : Moves n j} {b : Fin 2}

theorem after_move (h : Layout A B (start i) (stop i))
    (act : ∀ z, M.φ b i z = g.path (decode n z) A B (start i) (stop i))
    (K : ℕ) (p t : ℝ) (w : Batch) :
    M.after K p t b i w = M.initial K p i (g.move n A B i t w) := by
  let D := g.transport (decode n (record i w)) A B (start i) (stop i)
  have hs : D.Stops i := g.stops _ h
  unfold Moves.after Moves.moved Moves.initial clipped move
  rw [act,D.decode_shift hs,D.sample_eq]

theorem comparison {K : ℕ} {C N p H E J q T δ η : ℝ} {bad : Set Batch}
    (h : Layout A B (start i) (stop i))
    (act : ∀ z, M.φ b i z = g.path (decode n z) A B (start i) (stop i))
    (change : ∀ f : Batch → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      |(∫ x, f x ∂law n) - ∫ x, f (g.move n A B i (-M.step) x) ∂law n| ≤ δ)
    (meas : MeasurableSet bad) (prob : (law n).real bad ≤ η)
    (tests : ∀ w ∉ bad, BlockTest (decode n (record i w)) K (start i) (stop i) C N p H E)
    (count : ∀ w ∉ bad, let X := decode n (record i w)
      ∀ x y, start i ≤ x → y ≤ stop i → Bin X x y → (binCount X x y:ℝ) ≤ 3*n*(y-x)+6*J)
    (hj : 0 ≤ J) (hu : M.step ≤ 1)
    (margin : M.step*charge J (radius g.cap) ≤ p-E) (hp : p ≤ q)
    (cost : M.step*(charge J (radius g.cap)*max H N) ≤ T) :
    M.Comparison (2*K) q T δ η b i := by
  refine ⟨bad,g.move n A B i (-M.step),meas,prob,⟨g.move_meas _ h _,change⟩,?_,?_⟩
  · intro w _
    rw [after_move h act,after_move h act]
    have inv := g.move_inverse n h (-M.step) w
    rw [neg_neg] at inv
    rw [inv]
    exact ⟨rfl,rfl⟩
  intro w hw
  have hl : 0 ≤ start i := by unfold start; positivity
  have hr : stop i ≤ 1 := by
    unfold stop
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast i.isLt
  have hv := g.path_speed (2*K) h hl hr ((equal_blocks j).2 i).le hj M.pos hu (count w hw)
  have hs (t : ℝ) := g.motion_stable (decode n (record i w)) A B _ _ h t
  unfold path at hv
  unfold path at act
  rw [← act (record i w)] at hv
  have bound (t) (ht : t ∈ Icc (-M.step) M.step) := by
    have st := hs t
    rw [← act (record i w)] at st
    have hi := M.increment w b (tests w hw) hv ht st margin hp
    rw [add_zero] at hi
    exact hi.trans cost
  rw [abs_sub_comm (M.initial _ _ _ w)]
  exact ⟨bound _ ⟨by linarith [M.pos],le_rfl⟩,bound _ ⟨le_rfl,by linarith [M.pos]⟩⟩

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Rule
