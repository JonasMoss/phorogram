module

public import GridH1.BandProbability

/-! Count only disjoint excursions of the fitted histogram between selected bins. -/
open Set MeasureTheory OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

/-- Consecutive intervals may share an endpoint index. -/
inductive Packed (E : ℕ → ℕ → Prop) : ℕ → ℕ → Prop
  | nil (r : ℕ) : Packed E r 0
  | step {i j r k : ℕ} : Packed E i k → i < j → E i j → j ≤ r → Packed E r (k+1)

def packRank (E : ℕ → ℕ → Prop) (r : ℕ) := Nat.findGreatest (Packed E r) r

variable {E : ℕ → ℕ → Prop} {i j k m : ℕ}

theorem Packed.le (p : Packed E i k) : k ≤ i := by
  induction p with
  | nil => omega
  | step => omega

theorem packRank_spec (E : ℕ → ℕ → Prop) (i : ℕ) : Packed E i (packRank E i) :=
  Nat.findGreatest_spec (Nat.zero_le _) (.nil i)

theorem packRank_mono (E : ℕ → ℕ → Prop) : Monotone (packRank E) := by
  intro i j hij
  have h : ∀ k, Packed E i k → Packed E j k := by
    intro k p
    cases p with
    | nil => exact .nil _
    | step prev lt e le => exact .step prev lt e (le.trans hij)
  have p := h _ (packRank_spec E i)
  exact Nat.le_findGreatest p.le p

theorem packRank_lt (hij : i < j) (e : E i j) : packRank E i < packRank E j := by
  have p := Packed.step (packRank_spec E i) hij e le_rfl
  exact Nat.le_findGreatest p.le p

/-- A charging argument only needs to compare successive, disjoint excursions. -/
theorem packRank_le {D : ℕ} (b : ℕ → ℕ)
    (last : ∀ i j, i < j → E i j → b i < D)
    (next : ∀ i j l r, i < j → E i j → j ≤ l → l < r → E l r → b i < b l) :
    packRank E m ≤ D := by
  suffices ∀ t k, Packed E t k → k ≤ D ∧ ∀ l r, t ≤ l → l < r → E l r → k ≤ b l from
    (this _ _ (packRank_spec E m)).1
  intro t k p
  induction p with
  | nil => exact ⟨Nat.zero_le _, fun _ _ _ _ _ => Nat.zero_le _⟩
  | @step i j t k _ lt e le ih =>
    have h := ih.2 i j le_rfl lt e
    exact ⟨h.trans_lt (last i j lt e),fun l r hl lr el =>
      h.trans_lt (next i j l r lt e (le.trans hl) lr el)⟩

variable {n G N z Q K : ℕ} {X : Fin n → ℝ} {P : Bins} {s : ℕ → ℕ}
  {f g : ℝ → ℝ} {A B C R v w H η a M : ℝ} {O : Set ℝ} {S : Finset ℕ}

def FittedExcursion (X : Fin n → ℝ) (P : Bins) (G m N : ℕ) (s : ℕ → ℕ)
    (A B C R v w H η : ℝ) (O : Set ℝ) (S : Finset ℕ) (z i j : ℕ) : Prop :=
  (∃ x ∈ S, BandSite X P G m s A B C R v w H O i x) ∧
  (∃ y ∈ S, BandSite X P G m s A B C R v w H O j y) ∧
  knotCell G N s i = z ∧ knotCell G N s j = z ∧ (s (j+1):ℝ)/G ≤ right N z ∧
  ∃ x ∈ Ico ((s i:ℝ)/G) ((s (j+1):ℝ)/G), ∃ y ∈ Ico ((s i:ℝ)/G) ((s (j+1):ℝ)/G),
    v+η < |histogram X P x - histogram X P y|

def fittedCharge (X : Fin n → ℝ) (P : Bins) (G m N : ℕ) (s : ℕ → ℕ)
    (A B C R v w H η : ℝ) (O : Set ℝ) (S : Finset ℕ) : ℝ :=
  ∑ z ∈ patchCells P N A B, (packRank (FittedExcursion X P G m N s A B C R v w H η O S z) m : ℝ)

theorem fitted_run_cover
    (geom : BandGeometry n G N a C R v η w H)
    (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (calm : OracleCount.Calm g a A B O) (hg : 0 < G) (hA : 0 < A)
    (sites : ∀ x ∈ S, ∃ i, BandSite X P G m s A B C R v w H O i x) :
    ∃ (I : Finset ℕ) (T : ℕ → Finset ℕ), S = I.biUnion T ∧
      (∀ j ∈ I, RunSelection g A B O X P G w H 0 (T j)) ∧
      (I.card:ℝ) ≤ 2*((patchCells P N A B).card:ℝ) +
        fittedCharge X P G m N s A B C R v w H η O S := by
  choose! bin good using sites
  let E := FittedExcursion X P G m N s A B C R v w H η O S
  let cell := knotCell G N s
  let label (i : ℕ) := Nat.pair (cell i) (if (s (i+1):ℝ)/G ≤ right N (cell i) then
    packRank (E (cell i)) i + 1 else 0)
  let T (j : ℕ) := S.filter fun x => label (bin x) = j
  let Z := patchCells P N A B
  let I := Z.biUnion fun z => (Finset.range (2+packRank (E z) m)).image (Nat.pair z)
  have inside (x) (hx : x ∈ S) : label (bin x) ∈ I := by
    have b := good x hx
    have hp := hA.trans_le b.left
    have hz : cell (bin x) ∈ (posKnots P).image (cellOf N) :=
      Finset.mem_image_of_mem _ (Finset.mem_image.mpr
        ⟨_,Finset.mem_filter.mpr ⟨seq.mem _ b.idx,hp⟩,rfl⟩)
    have mem : (s (bin x):ℝ)/G ∈ Ioc (left N (cell (bin x))) (right N (cell (bin x))) :=
      cellOf_mem hp
    have patch : cell (bin x) ∈ Z := by
      refine Finset.mem_filter.mpr ⟨hz,?_⟩
      have len := right_sub_left N (cell (bin x))
      constructor <;> linarith [mem.1,mem.2,b.left,b.loc.1,b.loc.2,b.right]
    refine Finset.mem_biUnion.mpr ⟨_,patch,Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr ?_,rfl⟩⟩
    have := packRank_mono (E (cell (bin x))) b.idx.le
    split <;> omega
  have cover : S = I.biUnion T := by
    ext x
    simp only [Finset.mem_biUnion,T,Finset.mem_filter]
    exact ⟨fun hx => ⟨_,inside x hx,hx,rfl⟩,fun ⟨_,_,hx,_⟩ => hx⟩
  have sel (j) (_ : j ∈ I) : RunSelection g A B O X P G w H 0 (T j) := by
    refine geom.group_of_span seq fit calm hg _ bin
      (fun x hx => good x (Finset.mem_filter.mp hx).1) ?_
    intro x hx y hy hxy
    obtain ⟨hx,lx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,ly⟩ := Finset.mem_filter.mp hy
    have bi := good x hx
    have bj := good y hy
    have hv := geom.thick
    have he := geom.budget
    rcases hxy.eq_or_lt with eq|lt
    · have hH := (abs_nonneg _).trans bi.small
      refine ⟨0,le_rfl,by positivity,by simpa,?_⟩
      rw [← eq]
      intro t ht u hu
      rw [fit.1.histogram_eq X (seq.mem _ bi.idx) ht,
        fit.1.histogram_eq X (seq.mem _ bi.idx) hu,sub_self,abs_zero]
    have mi : (s (bin x):ℝ)/G ∈ Ioc (left N (cell (bin x))) (right N (cell (bin x))) :=
      cellOf_mem (hA.trans_le bi.left)
    have mj : (s (bin y):ℝ)/G ∈ Ioc (left N (cell (bin y))) (right N (cell (bin y))) :=
      cellOf_mem (hA.trans_le bj.left)
    obtain ⟨eq,lab⟩ := Nat.pair_eq_pair.mp (lx.trans ly.symm)
    rw [← eq] at lab mj
    have h1 := (grid_le G (seq.le_of_le (show bin x+1 ≤ bin y from lt) bj.idx.le)).trans mj.2
    rw [ite_eq_left h1] at lab
    split at lab
    · next endpt =>
      have len := (sub_le_sub endpt mi.1.le).trans_eq (right_sub_left _ _)
      refine ⟨v+η,by positivity,le_rfl,
        (mul_le_mul_of_nonneg_left len (by positivity)).trans geom.chord,?_⟩
      intro t ht u hu
      by_contra! bad
      have exc : E (cell (bin x)) (bin x) (bin y) :=
        ⟨⟨x,hx,bi⟩,⟨y,hy,bj⟩,rfl,eq.symm,endpt,t,ht,u,hu,bad⟩
      exact (packRank_lt lt exc).ne (Nat.add_right_cancel lab)
    · omega
  have card : I.card ≤ ∑ z ∈ Z, (2+packRank (E z) m) := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => ?_)
    exact Finset.card_image_le.trans (Finset.card_range _).le
  refine ⟨I,T,cover,sel,?_⟩
  refine (Nat.cast_le.mpr card).trans_eq ?_
  simp only [Nat.cast_sum,Nat.cast_add,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,fittedCharge,E,Z,mul_comm]
  push_cast
  ring

theorem RunVisits.fitted_sites (event : RunVisits f g A B O X G Q k K w H)
    (geom : BandGeometry n G N a C R v η w H)
    (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (calm : OracleCount.Calm g a A B O) (hg : 0 < G) (hA : 0 < A)
    (sites : ∀ x ∈ S, ∃ i, BandSite X P G m s A B C R v w H O i x) :
    (S.card:ℝ) ≤ (2*((patchCells P N A B).card:ℝ) +
      fittedCharge X P G m N s A B C R v w H η O S) *
      (2*(K:ℝ)+2*Q*k) + 2*Q*(n*lossOf f X P) := by
  obtain ⟨I,T,cover,sel,card⟩ := fitted_run_cover geom seq fit calm hg hA sites
  refine le_trans (by rw [cover]; exact event P fit I T sel)
    (add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) le_rfl)
  exact card

theorem BandVisits.fitted_sites (event : BandVisits f g A B O X G Q k K N w H M)
    (geom : BandGeometry n G N a C R v η w H)
    (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (calm : OracleCount.Calm g a A B O) (hg : 0 < G) (hA : 0 < A)
    (sites : ∀ x ∈ S, ∃ i, BandSite X P G m s A B C R v w H O i x) :
    (S.card:ℝ) ≤ (2*M + fittedCharge X P G m N s A B C R v w H η O S) *
      (2*(K:ℝ)+2*Q*k) + 2*Q*(n*lossOf f X P) := by
  refine (event.runs.fitted_sites geom seq fit calm hg hA sites).trans ?_
  have := event.cells P fit
  gcongr

theorem fittedCharge_le (geom : BandGeometry n G N a C R v η w H)
    (seq : GridSeq P G m s) (fit : GridFit f X G P)
    (hf : Dens f g) (calm : OracleCount.Calm g a A B O)
    (hn : 0 < n) (hg : 0 < G) (hA : 0 < A) :
    fittedCharge X P G m N s A B C R v w H η O S ≤ extraRuns f g P N A B η := by
  obtain ⟨u,p⟩ := run_points fit hf.cont seq
  apply Finset.sum_le_sum
  intro z _
  let b (i : ℕ) := ⌊reversal f g (left N z) (u i) / η⌋₊
  let E := FittedExcursion X P G m N s A B C R v w H η O S z
  have mono (x y : ℝ) (h : x ≤ y) :
      ⌊reversal f g (left N z) x / η⌋₊ ≤ ⌊reversal f g (left N z) y / η⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (reversal_mono hf le_rfl h) geom.budget.le)
  have step (i j) (lt : i < j) (e : E i j) : b i < b j := by
    obtain ⟨⟨_,_,bi⟩,⟨_,_,bj⟩,ci,cj,endpt,x,hx,y,hy,bad⟩ := e
    refine lt_of_le_of_ne (mono _ _ (p.ordered seq lt.le bj.idx)) ?_
    intro eq
    have hi := (grid_le G (seq.le_of_le (Nat.succ_le_succ lt.le) bj.idx)).trans endpt
    have same : runLabel f g G N s u η i = runLabel f g G N s u η j := by
      unfold runLabel
      unfold b at eq
      simp only [ci,cj,ite_eq_left hi,ite_eq_left endpt,eq]
    obtain ⟨_,_,le,_,osc⟩ := geom.span p seq fit hf calm hn hg hA bi bj lt.le same
    exact bad.not_ge ((osc x hx y hy).trans le)
  apply Nat.cast_le.mpr
  refine packRank_le b ?_ ?_
  · intro i j lt e
    exact (step i j lt e).trans_le (mono _ _ ((p j e.2.1.choose_spec.2.idx).1.2.le.trans e.2.2.2.2.1))
  · intro i j l r lt e jl lr er
    exact (step i j lt e).trans_le (mono _ _ (p.ordered seq jl er.1.choose_spec.2.idx))

end OracleCount.GridH1
