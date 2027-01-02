module
public import HistogramAIC.LikelihoodArrival
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-! Disjoint pairs of observed mass spacings at fixed sample size.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory ProbabilityTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate

variable {n p m : ℕ}

def get (g : Sample n) (t : ℕ) := if ht : t < n then g ⟨t,ht⟩ else 0
def span (g : Sample n) (a b : ℕ) := ∑ t ∈ Finset.Ico a b, get g t

def exceeds (p i j k : ℕ) (g : Sample n) :=
  let y := span g (i-j) i
  let z := span g i (i+k)
  accept n 0 j y ∧ accept n 0 k z ∧ (p:ℝ)+1 ≤ dev j y + dev k z

def many (n p m a N : ℕ) : Set (Sample n) :=
  {g | ∃ (S : Finset (Fin N)) (j k : Fin N → ℕ), m ≤ S.card ∧
    (↑S : Set (Fin N)).PairwiseDisjoint (fun i => Ico (a+i.val-j i) (a+i.val+k i)) ∧
    ∀ i ∈ S, j i ≤ a+i.val ∧ a+i.val+k i ≤ n ∧ exceeds p (a+i.val) (j i) (k i) g}

theorem measurable_span (a b : ℕ) : Measurable (fun g : Sample n => span g a b) := by
  apply Finset.measurable_fun_sum
  intro t _
  unfold get
  split <;> fun_prop

theorem measurable_exceeds (p i j k : ℕ) :
    MeasurableSet {g : Sample n | exceeds p i j k g} := by
  have hm (a b : ℕ) := measurable_span (n:=n) a b
  have hd (a b c : ℕ) : Measurable fun g : Sample n => dev c (span g a b) := by
    unfold dev
    have := hm a b
    fun_prop
  have ha (a b c : ℕ) : MeasurableSet {g : Sample n | accept n 0 c (span g a b)} := by
    simp only [accept,Set.ofPred_and]
    exact (measurableSet_le measurable_const measurable_const).inter
      ((measurableSet_le measurable_const measurable_const).inter
      ((measurableSet_le measurable_const (hm a b)).inter
      ((measurableSet_le (hm a b) measurable_const).inter
      (measurableSet_le measurable_const (hd a b c)))))
  simp only [exceeds,Set.ofPred_and]
  exact (ha _ _ _).inter ((ha _ _ _).inter
    (measurableSet_le measurable_const ((hd _ _ _).add (hd _ _ _))))

theorem measurable_many (n p m a N : ℕ) : MeasurableSet (many n p m a N) := by
  classical
  have const (P : Prop) : MeasurableSet { _g : Sample n | P } := by
    by_cases h : P <;> simp [h]
  simp only [many,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
  exact MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun k => (const _).inter ((const _).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        (const _).inter ((const _).inter (measurable_exceeds _ _ _ _))))

def block (n : ℕ) (ω : ℕ → ℝ) : Sample n := fun i => ω (n+i.val)
def coord (t : ℕ) (ω : ℕ → ℝ) := ω t

theorem left_eq (ω : ℕ → ℝ) {i j : ℕ} (hj : j ≤ i) (hi : i ≤ n) :
    length (coord ∘ backward n i) j ω = span (block n ω) (i-j) i := by
  apply Finset.sum_bij (fun t _ => i-1-t)
  · intro t ht
    simp only [Finset.mem_range,Finset.mem_Ico] at *
    omega
  · intro t ht u hu he
    simp only [Finset.mem_range] at *
    omega
  · intro t ht
    simp only [Finset.mem_Ico] at ht
    exact ⟨i-1-t,Finset.mem_range.mpr (by omega),by omega⟩
  intro t ht
  have ht' := Finset.mem_range.mp ht
  simp only [Function.comp_apply,backward,ite_eq_left (show t < n by omega),
    get,dite_eq_left (show i-1-t < n by omega),block,coord]
  congr 1
  omega

theorem right_eq (ω : ℕ → ℝ) {i k : ℕ} (hk : i+k ≤ n) :
    length (coord ∘ forward n i) k ω = span (block n ω) i (i+k) := by
  apply Finset.sum_bij (fun t _ => i+t)
  · intro t ht
    simp only [Finset.mem_range,Finset.mem_Ico] at *
    omega
  · intro t _ u _ he
    omega
  · intro t ht
    simp only [Finset.mem_Ico] at ht
    exact ⟨t-i,Finset.mem_range.mpr (by omega),by omega⟩
  intro t ht
  have ht' := Finset.mem_range.mp ht
  simp only [Function.comp_apply,forward,get,dite_eq_left (show i+t < n by omega),
    block,coord]
  congr 1
  omega

theorem inside {i j k t : ℕ} (hj : j ≤ i) (hi : i ≤ n)
    (ht : t ∈ initial (backward n i) j ∪ initial (forward n i) k) :
    t-n ∈ Ico (i-j) (i+k) := by
  rcases ht with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
  · change u < j at hu
    rw [backward,ite_eq_left (show u < n by omega),mem_Ico]
    omega
  change u < k at hu
  rw [forward,mem_Ico]
  omega

def charge (p M : ℕ) (δ : ℝ) :=
  ((p:ℝ)+1)*((2*((M:ℝ)+1))^2*exp (-((1-δ)*p-2)))

theorem gap_pairs {M : ℕ} {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
    (size : log (2*(n:ℝ)*n) ≤ M*δ) (p m a N : ℕ) :
    (gaps n).real (many n p m a N) ≤ ((N:ℝ)*charge p M δ)^m / m.factorial := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  let μ := Measure.infinitePi (fun _ : ℕ => expMeasure 1)
  have h : ∀ i, Measurable (coord i) := fun i => measurable_pi_apply _
  have ind : iIndepFun coord μ :=
    iIndepFun_infinitePi (X:=fun _ x => x) (fun _ => measurable_id)
  have law : ∀ i, HasLaw (coord i) (expMeasure 1) μ := fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) i).hasLaw
  have hb : μ.map (block n) = gaps n := by
    have hi : iIndepFun (fun i : Fin n => coord (n+i.val)) μ :=
      ind.precomp (g:=fun i : Fin n => n+i.val) (by intro i j he; exact Fin.ext (Nat.add_left_cancel he))
    have he := hi.map_fun_eq_pi_map (fun i => (h _).aemeasurable)
    simp only [(fun i => (law i).map_eq)] at he
    exact he
  obtain ⟨F,_,hf,good⟩ := disjoint_pairs (p:=p) h ind law
    (fun i : Fin N => backward n (a+i.val)) (fun i => forward n (a+i.val))
    (fun _ => backward_inj _ _) (fun _ => forward_inj _ _) (fun _ => separate _ _)
    hd hu size m
  have hs : block n ⁻¹' many n p m a N ⊆ F := by
    rintro ω ⟨S,j,k,hm,dis,ex⟩
    by_contra bad
    apply (not_lt.mpr hm)
    apply good ω bad S j k
    · intro i hi
      obtain ⟨hj,hk,he⟩ := ex i hi
      have hi : a+i.val ≤ n := by omega
      rw [left_eq ω hj hi,right_eq ω hk]
      exact ⟨hj.trans hi,by omega,he⟩
    intro i hi u hu ne
    apply disjoint_left.mpr
    intro t ht ht'
    exact disjoint_left.mp (dis hi hu ne) (inside (ex i hi).1 (by have := (ex i hi).2.1; omega) ht)
      (inside (ex u hu).1 (by have := (ex u hu).2.1; omega) ht')
  have hm : Measurable (block n) := Measurable.of_eval fun _ => measurable_pi_apply _
  rw [Measure.real_def,← hb,Measure.map_apply hm (measurable_many _ _ _ _ _)]
  exact (measureReal_mono hs).trans hf

theorem iid_pairs [NeZero n] {M : ℕ} {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
    (size : log (2*(n:ℝ)*n) ≤ M*δ) (p m a N : ℕ) :
    (iid n).real {x | spacing (sortedMass x) ∈ many n p m a N} ≤
      exp 1 * √(n:ℝ) * (((N:ℝ)*charge p M δ)^m / m.factorial) := by
  exact (iid_transfer (measurable_many _ _ _ _ _)).trans
    (mul_le_mul cost_bound (gap_pairs hd hu size p m a N) measureReal_nonneg (by positivity))

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate
