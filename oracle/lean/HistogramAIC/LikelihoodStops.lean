module
public import HistogramAIC.LikelihoodRates
import Mathlib.Tactic

/-! First crossings of exponential spacing scans.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory ProbabilityTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate

variable {Ω : Type} {G : ℕ → Ω → ℝ} {n s : ℝ} {H : ℕ} {ω : Ω}

def accept (n s : ℝ) (k : ℕ) (y : ℝ) : Prop :=
  1 ≤ (k:ℝ) ∧ (k:ℝ) ≤ n ∧ 1/2 ≤ y ∧ y ≤ n ∧ s ≤ dev k y

def initial (σ : ℕ → ℕ) (k : ℕ) := σ '' Iio k

def partialSum (σ : ℕ → ℕ) (k j : ℕ) (x : initial σ k → ℝ) :=
  ∑ i ∈ Finset.range j, if h : i < k then x ⟨σ i,i,h,rfl⟩ else 0

theorem meas_hit (σ : ℕ → ℕ) (k j : ℕ) (n s : ℝ) :
    MeasurableSet {x | accept n s j (partialSum σ k j x)} := by
  have hm : Measurable (partialSum σ k j) := by
    apply Finset.measurable_fun_sum
    intro i _
    by_cases h : i < k
    · simp only [dite_eq_left h]
      exact measurable_pi_apply _
    simp only [dite_eq_right h]
    exact measurable_const
  have hd : Measurable fun x => dev j (partialSum σ k j x) := by unfold dev; fun_prop
  simp only [accept,Set.ofPred_and]
  exact (measurableSet_le measurable_const measurable_const).inter ((measurableSet_le measurable_const measurable_const).inter
    ((measurableSet_le measurable_const hm).inter ((measurableSet_le hm measurable_const).inter
      (measurableSet_le measurable_const hd))))

def first (σ : ℕ → ℕ) (n s : ℝ) (k : ℕ) : Witness where
  support := initial σ k
  test := {x | accept n s k (partialSum σ k k x)} ∩
    ⋂ j ∈ Finset.range k, {x | accept n s j (partialSum σ k j x)}ᶜ
  meas := (meas_hit _ _ _ _ _).inter (MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => (meas_hit _ _ _ _ _).compl)

theorem first_iff (σ : ℕ → ℕ) (k : ℕ) :
    ω ∈ Witness.event G (first σ n s k) ↔
      accept n s k (length (G ∘ σ) k ω) ∧
      ∀ j < k, ¬accept n s j (length (G ∘ σ) j ω) := by
  have eq (j : ℕ) (hj : j ≤ k) :
      partialSum σ k j (fun i => G i ω) = length (G ∘ σ) j ω := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [dite_eq_left ((Finset.mem_range.mp hi).trans_le hj)]
    rfl
  simp only [Witness.event,first,mem_preimage,mem_inter_iff,mem_ofPred_eq,mem_iInter,
    mem_compl_iff,Finset.mem_range,eq k le_rfl]
  exact and_congr_right fun _ => forall_congr' fun j =>
    forall_congr' fun hj => by rw [eq j hj.le]

theorem exclusive (σ : ℕ → ℕ) (n s : ℝ) (H : ℕ) :
    Pairwise fun i j : Fin (H+1) => Disjoint (Witness.event G (first σ n s i))
      (Witness.event G (first σ n s j)) := by
  intro i j h
  apply disjoint_left.mpr
  intro ω hi hj
  rw [first_iff] at hi hj
  rcases lt_or_gt_of_ne h with lt|gt
  · exact hj.2 _ lt hi.1
  exact hi.2 _ gt hj.1

theorem shrink_hit (σ : ℕ → ℕ) {k : ℕ} (hit : accept n s k (length (G ∘ σ) k ω)) :
    ∃ j ≤ k, ω ∈ Witness.event G (first σ n s j) := by
  classical
  have he : ∃ j, accept n s j (length (G ∘ σ) j ω) := ⟨k,hit⟩
  exact ⟨Nat.find he,Nat.find_min' he hit,(first_iff _ _).mpr
    ⟨Nat.find_spec he,fun _ hj => Nat.find_min he hj⟩⟩

theorem union_eq (σ : ℕ → ℕ) (n s : ℝ) (H : ℕ) :
    (⋃ j : Fin (H+1), Witness.event G (first σ n s j)) = crossing (G ∘ σ) n s H := by
  ext ω
  constructor
  · intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact ⟨j,Nat.le_of_lt_succ j.isLt,((first_iff σ j).mp hj).1⟩
  · rintro ⟨k,hk,hit⟩
    obtain ⟨j,hj,h⟩ := shrink_hit σ (G:=G) (ω:=ω) (k:=k) (n:=n) (s:=s) hit
    exact mem_iUnion.mpr ⟨⟨j,Nat.lt_succ_of_le (hj.trans hk)⟩,h⟩

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- For levels below one use time zero. This costs at most one log unit. -/
noncomputable def stoppedSide (h : ∀ i, Measurable (G i)) (ind : iIndepFun G μ)
    (law : ∀ i, HasLaw (G i) (expMeasure 1) μ) (σ : ℕ → ℕ) (inj : Function.Injective σ)
    {δ : ℝ} {M : ℕ} (hd : 0 < δ) (hu : δ ≤ 1)
    (size : log (2*n*n) ≤ M*δ) (H : ℕ) (s : ℝ) :
    Side μ (⋃ j : Fin (H+1), Witness.event G (first σ n s j))
      (Fintype.card (Bool × Fin (M+1))) ((1-δ)*s-1) := by
  have hm : ∀ i, Measurable ((G ∘ σ) i) := fun i => h _
  have hi : iIndepFun (G ∘ σ) μ := ind.precomp (g:=σ) inj
  have hl : ∀ i, HasLaw ((G ∘ σ) i) (expMeasure 1) μ := fun i => law _
  let rate := fun i => grid n δ ((Fintype.equivFin (Bool × Fin (M+1))).symm i)
  refine ⟨history hm,fun i => wealth (G ∘ σ) (rate i),H,
    fun i => (martingale hm hi hl _).submartingale,fun _ _ _ => (exp_pos _).le,
    fun i => (expectation hm hi hl _ _).le,?_⟩
  intro ω hw
  rw [union_eq] at hw
  by_cases hs : 1 ≤ s
  · obtain ⟨i,k,hk,he⟩ := (side hm hi hl hs hd hu size H (Set.Subset.refl _)).cross ω hw
    exact ⟨i,k,hk,(exp_le_exp.mpr (by linarith : (1-δ)*s-1 ≤ (1-δ)*s)).trans he⟩
  refine ⟨Fintype.equivFin _ (true,(0 : Fin (M+1))),0,Nat.zero_le _,?_⟩
  have hz : ∀ θ, wealth (G ∘ σ) θ 0 ω = 1 := by intro θ; simp [wealth,score,length]
  rw [hz,exp_le_one_iff]
  linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hs) (sub_nonneg.mpr hu)]

abbrev Choice (p H : ℕ) := Fin (p+1) × Fin (H+1) × Fin (H+1)

def pair (n : ℝ) (p H : ℕ) (L R : ℕ → ℕ) (c : Choice p H) :=
  Witness.both (first L n c.1.val c.2.1) (first R n (p-(c.1.val:ℝ)) c.2.2)

theorem initial_mono {i j : ℕ} (σ : ℕ → ℕ) (h : i ≤ j) :
    initial σ i ⊆ initial σ j := image_mono (Iio_subset_Iio h)

theorem anchors {N p M : ℕ} {δ : ℝ}
    (h : ∀ i, Measurable (G i)) (ind : iIndepFun G μ)
    (law : ∀ i, HasLaw (G i) (expMeasure 1) μ)
    (L R : Fin N → ℕ → ℕ) (il : ∀ i, Function.Injective (L i))
    (ir : ∀ i, Function.Injective (R i))
    (sep : ∀ i, Disjoint (initial (L i) H) (initial (R i) H))
    (hd : 0 < δ) (hu : δ ≤ 1) (size : log (2*n*n) ≤ M*δ) (m : ℕ) :
    let W := fun i => pair n p H (L i) (R i)
    let q := ((p:ℝ)+1)*((2*((M:ℝ)+1))^2*exp (-((1-δ)*p-2)))
    ∃ F : Set Ω, MeasurableSet F ∧ μ.real F ≤ ((N:ℝ)*q)^(m+1) / (m+1).factorial ∧
      ∀ ω ∉ F, ∀ {n' K : ℕ} {X : Sample n'} {ok : ℝ → Prop} {a b l r v C : ℝ}
        {U : ℝ → ℝ} {center : Fin N → ℝ} {loc : ℕ → ℝ},
        Monotone U → 0 ≤ C → Covers X K ok a b C U center loc W G ω l r →
        Pack X K ok a b l r v → v ≤ U r-U l+C*m := by
  let A := fun i (u : Fin (p+1)) (j : Fin (H+1)) => first (L i) n u.val j
  let B := fun i (u : Fin (p+1)) (j : Fin (H+1)) => first (R i) n (p-(u.val:ℝ)) j
  have hs (i) (u : Fin (p+1)) (j k : Fin (H+1)) :
      Disjoint (A i u j).support (B i u k).support :=
    (sep i).mono (initial_mono _ (Nat.le_of_lt_succ j.isLt))
      (initial_mono _ (Nat.le_of_lt_succ k.isLt))
  have he := stopped_scan (x:=(1-δ)*p-2) h ind A B hs
    (fun i u => exclusive _ _ _ _) (fun i u => exclusive _ _ _ _)
    (fun u => (1-δ)*u.val-1) (fun u => (1-δ)*(p-(u.val:ℝ))-1) (fun u => by linarith)
    (fun i u => stoppedSide h ind law _ (il i) hd hu size H _)
    (fun i u => stoppedSide h ind law _ (ir i) hd hu size H _) m
  simpa only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat,pow_two,A,B] using! he

theorem dev_nonneg {k y : ℝ} (hk : 0 < k) (hy : 0 < y) : 0 ≤ dev k y := by
  have h := log_le_sub_one_of_pos (show 0 < y/k by positivity)
  rw [log_div hy.ne' hk.ne',← neg_sub,← log_div hk.ne' hy.ne'] at h
  have hu := mul_le_mul_of_nonneg_right h hk.le
  rw [sub_mul,div_mul_cancel₀ _ hk.ne'] at hu
  unfold dev
  linarith

theorem split_level {x y : ℝ} {p : ℕ} (hy : 0 ≤ y) (hit : (p:ℝ)+1 ≤ x+y)
    (hx : 0 ≤ x) : ∃ u : Fin (p+1), (u.val:ℝ) ≤ x ∧ (p:ℝ)-u.val ≤ y := by
  by_cases h : (p:ℝ) ≤ x
  · exact ⟨Fin.last p,h,by simpa using hy⟩
  have hp : (⌊x⌋₊:ℝ) ≤ p := (Nat.floor_le hx).trans (le_of_not_ge h)
  refine ⟨⟨⌊x⌋₊,Nat.lt_succ_of_le (by exact_mod_cast hp)⟩,Nat.floor_le hx,?_⟩
  change (p:ℝ)-(⌊x⌋₊:ℝ) ≤ y
  linarith [Nat.lt_floor_add_one x]

omit mΩ in
theorem localize {L R : ℕ → ℕ} {p j k : ℕ} (hj : j ≤ H) (hk : k ≤ H)
    (hl : accept n 0 j (length (G ∘ L) j ω)) (hr : accept n 0 k (length (G ∘ R) k ω))
    (hit : (p:ℝ)+1 ≤ dev j (length (G ∘ L) j ω) + dev k (length (G ∘ R) k ω)) :
    ∃ c : Choice p H, ω ∈ Witness.event G (pair n p H L R c) ∧
      (pair n p H L R c).support ⊆ initial L j ∪ initial R k := by
  obtain ⟨u,hu,hv⟩ := split_level hr.2.2.2.2 hit hl.2.2.2.2
  obtain ⟨i,hi,h1⟩ := shrink_hit L (G:=G) (n:=n) (ω:=ω) (k:=j) (s:=u.val)
    ⟨hl.1,hl.2.1,hl.2.2.1,hl.2.2.2.1,hu⟩
  obtain ⟨v,hw,h2⟩ := shrink_hit R (G:=G) (n:=n) (ω:=ω) (k:=k) (s:=(p:ℝ)-u.val)
    ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hv⟩
  exact ⟨(u,⟨i,Nat.lt_succ_of_le (hi.trans hj)⟩,⟨v,Nat.lt_succ_of_le (hw.trans hk)⟩),
    ⟨h1,h2⟩,union_subset_union (initial_mono _ hi) (initial_mono _ hw)⟩

/-- No histogram assumption. Ranks and anchors may be selected after sampling. -/
theorem disjoint_pairs {N p M : ℕ} {δ : ℝ}
    (h : ∀ i, Measurable (G i)) (ind : iIndepFun G μ)
    (law : ∀ i, HasLaw (G i) (expMeasure 1) μ)
    (L R : Fin N → ℕ → ℕ) (il : ∀ i, Function.Injective (L i))
    (ir : ∀ i, Function.Injective (R i))
    (sep : ∀ i, Disjoint (initial (L i) H) (initial (R i) H))
    (hd : 0 < δ) (hu : δ ≤ 1) (size : log (2*n*n) ≤ M*δ) (m : ℕ) :
    let q := ((p:ℝ)+1)*((2*((M:ℝ)+1))^2*exp (-((1-δ)*p-2)))
    ∃ F : Set Ω, MeasurableSet F ∧ μ.real F ≤ ((N:ℝ)*q)^m / m.factorial ∧
      ∀ ω ∉ F, ∀ (S : Finset (Fin N)) (j k : Fin N → ℕ),
        (∀ i ∈ S, j i ≤ H ∧ k i ≤ H ∧
          accept n 0 (j i) (length (G ∘ L i) (j i) ω) ∧
          accept n 0 (k i) (length (G ∘ R i) (k i) ω) ∧
          (p:ℝ)+1 ≤ dev (j i) (length (G ∘ L i) (j i) ω) +
            dev (k i) (length (G ∘ R i) (k i) ω)) →
        (↑S : Set (Fin N)).PairwiseDisjoint (fun i =>
          initial (L i) (j i) ∪ initial (R i) (k i)) → S.card < m := by
  classical
  intro q
  let W := fun i => pair n p H (L i) (R i)
  have budget (i) : (∑ c, μ.real (Witness.event G (W i c))) ≤ q := by
    let A := fun (u : Fin (p+1)) (j : Fin (H+1)) => first (L i) n u.val j
    let B := fun (u : Fin (p+1)) (j : Fin (H+1)) => first (R i) n (p-(u.val:ℝ)) j
    have hs (u : Fin (p+1)) (j k : Fin (H+1)) :
        Disjoint (A u j).support (B u k).support :=
      (sep i).mono (initial_mono _ (Nat.le_of_lt_succ j.isLt))
        (initial_mono _ (Nat.le_of_lt_succ k.isLt))
    have he := Witness.level_budget h ind A B hs (fun u => exclusive _ _ _ _)
      (fun u => exclusive _ _ _ _) (fun u =>
        side_product (stoppedSide h ind law _ (il i) hd hu size H u.val)
          (stoppedSide h ind law _ (ir i) hd hu size H (p-(u.val:ℝ)))
          (x:=(1-δ)*p-2) (by linarith))
    simpa only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,Nat.cast_ofNat,pow_two,A,B,q] using! he
  refine ⟨_,Witness.meas_bad h W m,Witness.factorial h ind W (q:=q) (by unfold q; positivity)
    budget m,?_⟩
  intro ω hw S j k hits dis
  have ex (i) (hi : i ∈ S) := localize (L:=L i) (R:=R i) (G:=G) (ω:=ω) (n:=n)
    (hits i hi).1 (hits i hi).2.1 (hits i hi).2.2.1 (hits i hi).2.2.2.1 (hits i hi).2.2.2.2
  choose! c hc sub using ex
  exact Witness.exclude hw S c hc (fun i hi j hj ne =>
    (dis hi hj ne).mono (sub i hi) (sub j hj))

/-- Pad the left side with H unused positions before the first anchor.
The continuation beyond the horizon only ensures injectivity. -/
def backward (H i j : ℕ) := if j < H then i+(H-1-j) else i+j
def forward (H i j : ℕ) := i+H+j

theorem backward_inj (H i : ℕ) : Function.Injective (backward H i) := by
  intro j k h
  unfold backward at h
  split_ifs at h <;> omega

theorem forward_inj (H i : ℕ) : Function.Injective (forward H i) := by
  intro j k h
  exact Nat.add_left_cancel h

theorem separate (H i : ℕ) :
    Disjoint (initial (backward H i) H) (initial (forward H i) H) := by
  apply disjoint_left.mpr
  rintro _ ⟨j,hj,rfl⟩ ⟨k,_,hk⟩
  rw [backward,ite_eq_left (show j < H from hj),forward] at hk
  change j < H at hj
  omega

/-- Raw evidence, before either scan is stopped. -/
def large (G : ℕ → Ω → ℝ) (ω : Ω) (n : ℝ) (H p i j k : ℕ) :=
  let y := length (G ∘ backward H i) j ω
  let z := length (G ∘ forward H i) k ω
  j ≤ H ∧ k ≤ H ∧ accept n 0 j y ∧ accept n 0 k z ∧ (p:ℝ)+1 ≤ dev j y + dev k z

theorem conditional_pairs {N p M r : ℕ} {δ α : ℝ}
    (h : ∀ i, Measurable (G i)) (ind : iIndepFun G μ)
    (law : ∀ i, HasLaw (G i) (expMeasure 1) μ)
    (hd : 0 < δ) (hu : δ ≤ 1) (size : log (2*n*n) ≤ M*δ) (m : ℕ)
    {hit : Set Ω} {X : Ω → Sample r} (ha : 0 < α)
    (rep : ∀ s, MeasurableSet s → μ.real (hit ∩ X ⁻¹' s) = α*(iid r).real s)
    {E : Set (Sample r)} (me : MeasurableSet E)
    (evidence : ∀ᵐ ω ∂μ, ω ∈ hit → X ω ∈ E →
      ∃ (S : Finset (Fin N)) (j k : Fin N → ℕ), m ≤ S.card ∧
        (∀ i ∈ S, large G ω n H p i (j i) (k i)) ∧
        (↑S : Set (Fin N)).PairwiseDisjoint (fun i =>
          initial (backward H i) (j i) ∪ initial (forward H i) (k i))) :
    let q := ((p:ℝ)+1)*((2*((M:ℝ)+1))^2*exp (-((1-δ)*p-2)))
    (iid r).real E ≤ ((N:ℝ)*q)^m / m.factorial / α := by
  intro q
  obtain ⟨F,_,hf,good⟩ := disjoint_pairs (p:=p) h ind law
    (fun i : Fin N => backward H i) (fun i => forward H i)
    (fun i => backward_inj _ _) (fun i => forward_inj _ _) (fun i => separate _ _)
    hd hu size m
  have sub : hit ∩ X ⁻¹' E ≤ᵐ[μ] F := by
    filter_upwards [evidence] with ω he
    intro hw
    by_contra bad
    obtain ⟨S,j,k,hs,hl,dis⟩ := he hw.1 hw.2
    exact (good ω bad S j k hl dis).not_ge hs
  rw [le_div_iff₀ ha,mul_comm,← rep E me]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans hf

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate
