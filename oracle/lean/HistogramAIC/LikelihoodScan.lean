module
public import HistogramAIC.LikelihoodBracket
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Tactic

/-! Disjoint witnesses in the likelihood pair scan.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory ProbabilityTheory
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment

/-- One possible stopping outcome. Only the gaps in its support are read. -/
structure Witness where
  support : Set ℕ
  test : Set (support → ℝ)
  meas : MeasurableSet test

namespace Witness
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {G : ℕ → Ω → ℝ} {ι : Type} {N : ℕ} {D : Type} [Fintype D]

def event (G : ℕ → Ω → ℝ) (w : Witness) : Set Ω :=
  (fun ω (i : w.support) => G i ω) ⁻¹' w.test

theorem measurable (h : ∀ i, Measurable (G i)) (w : Witness) :
    MeasurableSet (event G w) :=
  w.meas.preimage (Measurable.of_eval fun i => h i)

theorem factor (h : ∀ i, Measurable (G i)) (ind : iIndepFun G μ)
    (w : ι → Witness) (s : Finset ι)
    (hd : (↑s : Set ι).PairwiseDisjoint fun i => (w i).support) :
    μ.real (⋂ i ∈ s, event G (w i)) = ∏ i ∈ s, μ.real (event G (w i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let T := ⋃ j ∈ s, (w j).support
    have incl (j : s) : (w j).support ⊆ T :=
      fun _ hx => mem_iUnion₂.mpr ⟨j,j.property,hx⟩
    have dis : Disjoint (w i).support T := by
      apply Set.disjoint_left.mpr
      intro x hx ht
      obtain ⟨j,hj,hx'⟩ := mem_iUnion₂.mp ht
      exact Set.disjoint_left.mp (hd (by simp : i ∈ (↑(insert i s) : Set ι))
        (show j ∈ (↑(insert i s) : Set ι) by simp [hj]) (by rintro rfl; contradiction)) hx hx'
    let proj := fun (j : s) (z : T → ℝ) (k : (w j).support) => z ⟨k,incl j k.property⟩
    let B := ⋂ j : s, proj j ⁻¹' (w j).test
    have hm : MeasurableSet B := MeasurableSet.iInter fun j =>
      (w j).meas.preimage (Measurable.of_eval fun k => measurable_pi_apply (⟨k,incl j k.property⟩ : T))
    have he : (fun ω (k : T) => G k ω) ⁻¹' B = ⋂ j ∈ s, event G (w j) := by
      ext ω
      simp [B,proj,event]
    have hp := (iIndepFun.indepFun_set _ _ dis ind h).measure_inter_preimage_eq_mul
      (w i).test B (w i).meas hm
    rw [he] at hp
    rw [Finset.prod_insert hi,← ih (Set.Pairwise.mono (by simp) hd),Finset.set_biInter_insert]
    simp only [Measure.real_def]
    rw [show μ (event G (w i) ∩ ⋂ j ∈ s, event G (w j)) = _ from hp,ENNReal.toReal_mul]
    rfl

def joint (G : ℕ → Ω → ℝ) [Fintype ι] (w : ι → Witness) : Set Ω := by
  classical
  exact if Pairwise (fun i j => Disjoint (w i).support (w j).support)
    then ⋂ i, event G (w i) else ∅

def hits (G : ℕ → Ω → ℝ) (W : Fin N → D → Witness) (s : Finset (Fin N)) :=
  ⋃ f : s → D, joint G (fun i : s => W i (f i))

theorem hits_bound (h : ∀ i, Measurable (G i)) (ind : iIndepFun G μ)
    (W : Fin N → D → Witness) (s : Finset (Fin N)) {q : ℝ}
    (budget : ∀ i, (∑ j, μ.real (event G (W i j))) ≤ q) :
    μ.real (hits G W s) ≤ q^s.card := by
  classical
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ f : s → D, ∏ i : s, μ.real (event G (W i (f i))) := by
      apply Finset.sum_le_sum
      intro f _
      unfold joint
      split
      · rename_i hd
        have he := factor h ind (fun i : s => W i (f i)) Finset.univ (fun _ _ _ _ hij => hd hij)
        simpa using he.le
      · simp only [measureReal_empty]
        exact Finset.prod_nonneg fun _ _ => measureReal_nonneg
    _ = ∏ i : s, ∑ j, μ.real (event G (W i j)) :=
      (Fintype.prod_sum (fun (i : s) (j : D) => μ.real (event G (W i j)))).symm
    _ ≤ ∏ _i : s, q := Finset.prod_le_prod₀
      (fun _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg) (fun i _ => budget i)
    _ = _ := by simp

def bad (G : ℕ → Ω → ℝ) (W : Fin N → D → Witness) (m : ℕ) :=
  ⋃ s ∈ Finset.univ.powersetCard m, hits G W s

theorem meas_bad (h : ∀ i, Measurable (G i)) (W : Fin N → D → Witness) (m : ℕ) :
    MeasurableSet (bad G W m) := by
  apply MeasurableSet.iUnion
  intro s
  apply MeasurableSet.iUnion
  intro _
  apply MeasurableSet.iUnion
  intro f
  unfold joint
  split
  · exact MeasurableSet.iInter fun _ => measurable h _
  exact MeasurableSet.empty

theorem factorial (h : ∀ i, Measurable (G i)) (ind : iIndepFun G μ)
    (W : Fin N → D → Witness) {q : ℝ} (hq : 0 ≤ q)
    (budget : ∀ i, (∑ j, μ.real (event G (W i j))) ≤ q) (m : ℕ) :
    μ.real (bad G W m) ≤ ((N:ℝ)*q)^m / m.factorial := by
  refine (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (q^m) (fun s hs => ?_)).trans ?_)
  · rw [← (Finset.mem_powersetCard.mp hs).2]
    exact hits_bound h ind W s budget
  rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow,
    mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div m N) (pow_nonneg hq m)

omit [MeasurableSpace Ω] [Fintype D] in
theorem exclude {W : Fin N → D → Witness} {m : ℕ} {ω : Ω} (good : ω ∉ bad G W m)
    (s : Finset (Fin N)) (f : Fin N → D)
    (he : ∀ i ∈ s, ω ∈ event G (W i (f i)))
    (hd : (↑s : Set (Fin N)).PairwiseDisjoint fun i => (W i (f i)).support) :
    s.card < m := by
  classical
  by_contra! h
  obtain ⟨t,ht,hc⟩ := Finset.exists_subset_card_eq h
  apply good
  refine mem_iUnion₂.mpr ⟨t,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩,
    mem_iUnion.mpr ⟨fun i : t => f i,?_⟩⟩
  unfold joint
  split
  · exact mem_iInter.mpr (fun i => he i (ht i.property))
  rename_i hn
  exact (hn (fun i j hij => hd (ht i.property) (ht j.property)
    (fun h => hij (Subtype.ext h)))).elim

end Witness

variable {Ω D : Type} {G : ℕ → Ω → ℝ} {ω : Ω} {n N K : ℕ}
  {W : Fin N → D → Witness} {X : Sample n} {ok : ℝ → Prop}
  {a b l r t C : ℝ} {U : ℝ → ℝ} {center : Fin N → ℝ} {loc : ℕ → ℝ}

/-- A charge U covers deterministic leftovers, including block ends.
Other excess must expose a witness inside the pair, at cost at most C. -/
def Covers (X : Sample n) (K : ℕ) (ok : ℝ → Prop) (a b C : ℝ) (U : ℝ → ℝ)
    (center : Fin N → ℝ) (loc : ℕ → ℝ) (W : Fin N → D → Witness)
    (G : ℕ → Ω → ℝ) (ω : Ω) (l r : ℝ) :=
  ∀ {x y z}, l ≤ x → z ≤ r → ok x → ok z → Bin X x y → Bin X y z →
    cap X K x y → cap X K y z → (∃ i, X i = y) →
    let e := max 0 (gain X x y + gain X y z - 2*a + b*(z-x))
    e ≤ U z-U x ∨ (e ≤ U z-U x+C ∧ ∃ i j, center i = y ∧
      ω ∈ Witness.event G (W i j) ∧ ∀ k ∈ (W i j).support, loc k ∈ Ioc x z)

theorem Pack.ord (p : Pack X K ok a b l r t) : l ≤ r := by
  induction p with
  | empty h => exact h
  | add h _ _ e f _ _ _ _ ih => exact h.trans (e.lt.le.trans (f.lt.le.trans ih))

theorem Pack.extract [Nonempty D] (p : Pack X K ok a b l r t)
    (mono : Monotone U) (cover : Covers X K ok a b C U center loc W G ω l r) :
    ∃ (s : Finset (Fin N)) (f : Fin N → D), t ≤ U r-U l+C*s.card ∧
      (∀ i ∈ s, l < center i ∧ ω ∈ Witness.event G (W i (f i)) ∧
        ∀ k ∈ (W i (f i)).support, l < loc k) ∧
      (↑s : Set (Fin N)).PairwiseDisjoint fun i => (W i (f i)).support := by
  classical
  induction p with
  | empty h =>
    refine ⟨∅,fun _ => Classical.arbitrary D,?_,by simp,by simp⟩
    simpa using sub_nonneg.mpr (mono h)
  | @add x y z l r v hx ox oz e g c d cut tail ih =>
    have hl := hx.trans (e.lt.le.trans g.lt.le)
    obtain ⟨s,f,ht,hs,hd⟩ := ih (fun h => cover (hl.trans h))
    have hu := mono hx
    rcases cover hx tail.ord ox oz e g c d cut with he|⟨he,i,j,hi,hj,hk⟩
    · refine ⟨s,f,by linarith,?_,hd⟩
      intro u h
      obtain ⟨ha,hb,hc⟩ := hs u h
      exact ⟨hl.trans_lt ha,hb,fun k h => hl.trans_lt (hc k h)⟩
    have hn : i ∉ s := fun h => by linarith [(hs i h).1,g.lt]
    refine ⟨insert i s,Function.update f i j,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hn]
      push_cast
      linarith
    · intro u h
      rcases Finset.mem_insert.mp h with rfl|h
      · rw [Function.update_self]
        exact ⟨by linarith [e.lt],hj,fun k h => hx.trans_lt (hk k h).1⟩
      rw [Function.update_of_ne (show u ≠ i by rintro rfl; contradiction)]
      obtain ⟨ha,hb,hc⟩ := hs u h
      exact ⟨hl.trans_lt ha,hb,fun k h => hl.trans_lt (hc k h)⟩
    · intro u hu0 v hv0 huv
      change Disjoint (W u _).support (W v _).support
      rcases Finset.mem_insert.mp hu0 with rfl|hu <;>
        rcases Finset.mem_insert.mp hv0 with rfl|hv
      · contradiction
      · rw [Function.update_self,Function.update_of_ne huv.symm]
        exact disjoint_left.mpr fun k h h' => (not_lt.mpr (hk k h).2) ((hs v hv).2.2 k h')
      · rw [Function.update_self,Function.update_of_ne huv]
        exact disjoint_left.mpr fun k h h' => (not_lt.mpr (hk k h').2) ((hs u hu).2.2 k h)
      · rw [Function.update_of_ne (show u ≠ i by rintro rfl; contradiction),
          Function.update_of_ne (show v ≠ i by rintro rfl; contradiction)]
        exact hd hu hv huv

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The exceptional set depends only on the witness family, so the bound
holds simultaneously for every covered path, including a selected one. -/
theorem pair_scan [Fintype D] [Nonempty D]
    (h : ∀ i, Measurable (G i)) (ind : iIndepFun G μ)
    (W : Fin N → D → Witness) {q : ℝ} (hq : 0 ≤ q)
    (budget : ∀ i, (∑ j, μ.real (Witness.event G (W i j))) ≤ q) (m : ℕ) :
    ∃ F : Set Ω, MeasurableSet F ∧ μ.real F ≤ ((N:ℝ)*q)^(m+1) / (m+1).factorial ∧
      ∀ ω ∉ F, ∀ {n K : ℕ} {X : Sample n} {ok : ℝ → Prop} {a b l r t C : ℝ}
        {U : ℝ → ℝ} {center : Fin N → ℝ} {loc : ℕ → ℝ},
        Monotone U → 0 ≤ C → Covers X K ok a b C U center loc W G ω l r →
        Pack X K ok a b l r t → t ≤ U r-U l+C*m := by
  refine ⟨_,Witness.meas_bad h W (m+1),Witness.factorial h ind W hq budget _,?_⟩
  intro ω hw n K X ok a b l r t C U center loc mono hC cover p
  obtain ⟨s,f,ht,hs,hd⟩ := p.extract mono cover
  have hc : s.card ≤ m := Nat.le_of_lt_succ
    (Witness.exclude hw s f (fun i hi => (hs i hi).2.1) hd)
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hC))

namespace Witness

def both (u v : Witness) : Witness where
  support := u.support ∪ v.support
  test := (fun z (i : u.support) => z ⟨i,Or.inl i.property⟩) ⁻¹' u.test ∩
    (fun z (i : v.support) => z ⟨i,Or.inr i.property⟩) ⁻¹' v.test
  meas := (u.meas.preimage (Measurable.of_eval fun i =>
    measurable_pi_apply (⟨i,Or.inl i.property⟩ : ↥(u.support ∪ v.support)))).inter
    (v.meas.preimage (Measurable.of_eval fun i =>
      measurable_pi_apply (⟨i,Or.inr i.property⟩ : ↥(u.support ∪ v.support))))

omit [IsProbabilityMeasure μ] in
theorem both_prob (h : ∀ i, Measurable (G i)) (ind : iIndepFun G μ)
    (u v : Witness) (hd : Disjoint u.support v.support) :
    μ.real (event G (both u v)) = μ.real (event G u) * μ.real (event G v) := by
  have he := (iIndepFun.indepFun_set _ _ hd ind h).measure_inter_preimage_eq_mul
    u.test v.test u.meas v.meas
  change μ.real (event G u ∩ event G v) = _
  simp only [Measure.real_def,event]
  rw [he,ENNReal.toReal_mul]

/-- For each level split the stopping ranks on a given side are exclusive.
Summation over ranks therefore costs no factor proportional to their number. -/
theorem level_budget {I J : Type} [Fintype I] [Fintype J]
    (h : ∀ i, Measurable (G i)) (ind : iIndepFun G μ)
    (L R : I → J → Witness)
    (sep : ∀ i j k, Disjoint (L i j).support (R i k).support)
    (dl : ∀ i, Pairwise fun j k => Disjoint (event G (L i j)) (event G (L i k)))
    (dr : ∀ i, Pairwise fun j k => Disjoint (event G (R i j)) (event G (R i k)))
    {q : ℝ} (side : ∀ i, μ.real (⋃ j, event G (L i j)) *
      μ.real (⋃ k, event G (R i k)) ≤ q) :
    (∑ x : I × J × J, μ.real (event G (both (L x.1 x.2.1) (R x.1 x.2.2)))) ≤
      Fintype.card I * q := by
  classical
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_card_nsmul _ _ q ?_).trans (by simp [nsmul_eq_mul])
  intro i _
  rw [Fintype.sum_prod_type]
  have union (A : J → Witness)
      (d : Pairwise fun j k => Disjoint (event G (A j)) (event G (A k))) :
      μ.real (⋃ j, event G (A j)) = ∑ j, μ.real (event G (A j)) := by
    simpa using measureReal_biUnion_finset (μ:=μ) (s:=Finset.univ)
      (f:=fun j => event G (A j)) (fun _ _ _ _ h => d h) (fun j _ => measurable h _)
  have hi := side i
  rw [union _ (dl i),union _ (dr i),Finset.sum_mul] at hi
  refine le_trans ?_ hi
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (both_prob h ind _ _ (sep i j k)).le

end Witness
/-- A one-sided scan covered by R nonnegative test processes. -/
structure Side (μ : Measure Ω) (E : Set Ω) (R : ℕ) (s : ℝ) where
  filtration : Filtration ℕ (inferInstance : MeasurableSpace Ω)
  f : Fin R → ℕ → Ω → ℝ
  horizon : ℕ
  sub : ∀ i, Submartingale (f i) filtration μ
  pos : ∀ i, 0 ≤ f i
  mean : ∀ i, (∫ ω, f i horizon ω ∂μ) ≤ 1
  cross : ∀ ω ∈ E, ∃ i k, k ≤ horizon ∧ Real.exp s ≤ f i k ω

theorem Side.tail {E : Set Ω} {R : ℕ} {s : ℝ} (H : Side μ E R s) :
    μ.real E ≤ R * Real.exp (-s) := by
  let ε : NNReal := ⟨Real.exp s,(Real.exp_pos _).le⟩
  let A := fun i => {ω | (ε:ℝ) ≤ (Finset.range (H.horizon+1)).sup'
    Finset.nonempty_range_add_one (fun k => H.f i k ω)}
  have incl : E ⊆ ⋃ i, A i := by
    intro ω hw
    obtain ⟨i,k,hk,he⟩ := H.cross ω hw
    exact mem_iUnion.mpr ⟨i,he.trans (Finset.le_sup' (fun k => H.f i k ω)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))⟩
  have one (i) : μ.real (A i) ≤ Real.exp (-s) := by
    have hb : (ε : ENNReal) * μ (A i) ≤ ENNReal.ofReal 1 :=
      (maximal_ineq (ε:=ε) (H.sub i) (H.pos i) H.horizon).trans
        (ENNReal.ofReal_le_ofReal ((setIntegral_le_integral ((H.sub i).integrable _)
          (Filter.Eventually.of_forall (H.pos i H.horizon))).trans (H.mean i)))
    have ht := ENNReal.toReal_mono (by finiteness) hb
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)] at ht
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
    exact ht
  refine (measureReal_mono incl).trans ((measureReal_iUnion_fintype_le A).trans ?_)
  simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ
    (fun i => μ.real (A i)) (Real.exp (-s)) (fun i _ => one i)

theorem side_product {E F : Set Ω} {R S : ℕ} {s t x : ℝ}
    (left : Side μ E R s) (right : Side μ F S t) (hx : x ≤ s+t) :
    μ.real E * μ.real F ≤ (R:ℝ)*S*Real.exp (-x) := by
  refine (mul_le_mul left.tail right.tail measureReal_nonneg (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

/-- Two one-sided rate meshes, then level splits, then anchor subsets. -/
theorem stopped_scan {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {R S : ℕ} {x : ℝ} (h : ∀ i, Measurable (G i)) (ind : iIndepFun G μ)
    (L V : Fin N → I → J → Witness)
    (sep : ∀ i u j k, Disjoint (L i u j).support (V i u k).support)
    (dl : ∀ i u, Pairwise fun j k =>
      Disjoint (Witness.event G (L i u j)) (Witness.event G (L i u k)))
    (dr : ∀ i u, Pairwise fun j k =>
      Disjoint (Witness.event G (V i u j)) (Witness.event G (V i u k)))
    (s t : I → ℝ) (levels : ∀ u, x ≤ s u+t u)
    (left : ∀ i u, Side μ (⋃ j, Witness.event G (L i u j)) R (s u))
    (right : ∀ i u, Side μ (⋃ j, Witness.event G (V i u j)) S (t u)) (m : ℕ) :
    let W := fun i (d : I × J × J) => Witness.both (L i d.1 d.2.1) (V i d.1 d.2.2)
    let q := (Fintype.card I:ℝ)*((R:ℝ)*S*Real.exp (-x))
    ∃ F : Set Ω, MeasurableSet F ∧ μ.real F ≤ ((N:ℝ)*q)^(m+1) / (m+1).factorial ∧
      ∀ ω ∉ F, ∀ {n K : ℕ} {X : Sample n} {ok : ℝ → Prop} {a b l r v C : ℝ}
        {U : ℝ → ℝ} {center : Fin N → ℝ} {loc : ℕ → ℝ},
        Monotone U → 0 ≤ C → Covers X K ok a b C U center loc W G ω l r →
        Pack X K ok a b l r v → v ≤ U r-U l+C*m := by
  intro W q
  apply pair_scan h ind W (q:=q) (by unfold q; positivity)
  intro i
  exact Witness.level_budget h ind (L i) (V i) (sep i) (dl i) (dr i)
    (fun u => side_product (left i u) (right i u) (levels u))

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment
