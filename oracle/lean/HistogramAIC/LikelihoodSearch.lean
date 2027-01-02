module
public import HistogramAIC.LikelihoodOccupied
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Exact observed-cut likelihood search for oracle/notes/likelihood-count.md,
"A finite-sample comparison in Lean". The finite index is a list of observation
labels. Testing the widths orders the chosen observations without sorting. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search

variable {S I : Type} [MeasurableSpace S] [MeasurableSpace I]
  [Fintype I] [Nonempty I] [MeasurableSingletonClass I]

omit [MeasurableSingletonClass I] in
theorem finite_min (f : S → I → ℝ) (hf : ∀ i, Measurable fun x => f x i) :
    ∃ a : S → I, Measurable a ∧ ∀ x i, f x (a x) ≤ f x i := by
  classical
  obtain ⟨u,hu⟩ := exists_surjective_nat I
  let p := fun x n => ∀ i, f x (u n) ≤ f x i
  have he (x : S) : ∃ n, p x n := by
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image _ (f x) Finset.univ_nonempty
    obtain ⟨n,rfl⟩ := hu j
    exact ⟨n, fun i => hj i (Finset.mem_univ _)⟩
  have hm : Measurable fun x => Nat.find (he x) := by
    apply measurable_find he
    intro n
    unfold p
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (hf _) (hf i)
  exact ⟨_, (measurable_of_countable u).comp hm, fun x => Nat.find_spec (he x)⟩

omit [Nonempty I] in
theorem pick {α : Type} [MeasurableSpace α] {a : S → I} (ha : Measurable a)
    {f : S → I → α} (hf : ∀ i, Measurable fun x => f x i) :
    Measurable fun x => f x (a x) :=
  (measurable_from_prod_countable_left (f := fun p : S × I => f p.1 p.2) hf).comp
    (measurable_id.prodMk ha)

variable {n k : ℕ}
abbrev Sample (n : ℕ) := Fin n → ℝ
abbrev Cuts (n k : ℕ) := Fin k → Fin n

def left (c : Cuts n k) (X : Sample n) : Fin (k+1) → ℝ :=
  Fin.cases 0 (fun i => X (c i))
def right (c : Cuts n k) (X : Sample n) : Fin (k+1) → ℝ :=
  Fin.lastCases 1 (fun i => X (c i))

theorem meas_left (c : Cuts n k) (i : Fin (k+1)) : Measurable fun X => left c X i := by
  cases i using Fin.cases <;> simp [left]; fun_prop

theorem meas_right (c : Cuts n k) (i : Fin (k+1)) : Measurable fun X => right c X i := by
  cases i using Fin.lastCases <;> simp [right]; fun_prop

def Valid (c : Cuts n k) (X : Sample n) : Prop :=
  (∀ t, X t ∈ Ioc (0:ℝ) 1) ∧
  (∀ i, 1 / (n:ℝ) ≤ right c X i - left c X i) ∧
  (∀ i, ∃ t, X t ∈ Ioc (left c X i) (right c X i))

theorem measurable_valid (c : Cuts n k) : MeasurableSet {X | Valid c X} := by
  simp only [Valid, ofPred_and, ofPred_forall, ofPred_exists]
  refine (MeasurableSet.iInter fun t => (measurable_pi_apply t) measurableSet_Ioc).inter
    ((MeasurableSet.iInter fun i => measurableSet_le measurable_const
      ((meas_right c i).sub (meas_left c i))).inter ?_)
  refine MeasurableSet.iInter fun i => MeasurableSet.iUnion fun t => ?_
  exact (measurableSet_lt (meas_left c i) (measurable_pi_apply t)).inter
    (measurableSet_le (measurable_pi_apply t) (meas_right c i))

variable [NeZero n]

theorem cover {c : Cuts n k} {X : Sample n} (h : Valid c X) :
    ∀ x ∈ Ioc (0:ℝ) 1, ∃! i, x ∈ Ioc (left c X i) (right c X i) := by
  intro x hx
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have gap (i : Fin (k+1)) : left c X i < right c X i :=
    sub_pos.mp (lt_of_lt_of_le (by positivity) (h.2.1 i))
  have join (i : Fin k) : left c X i.succ = right c X i.castSucc := by simp [left,right]
  have mono : StrictMono (right c X) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    rw [← join]
    exact gap _
  let s := Finset.univ.filter (fun i => x ≤ right c X i)
  have mem (i) : i ∈ s ↔ x ≤ right c X i := by simp [s]
  have ne : s.Nonempty := ⟨Fin.last k, (mem _).mpr (by simpa [right] using hx.2)⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image s id ne
  have small (j) (hj : x ≤ right c X j) : i ≤ j := hm j ((mem j).mpr hj)
  refine ⟨i, ⟨?_, (mem _).mp hi⟩, ?_⟩
  · revert hi hm small
    cases i using Fin.cases with
    | zero => intros; simpa [left] using hx.1
    | succ j =>
      intro _ _ hmin
      rw [join]
      exact lt_of_not_ge fun bad => Fin.castSucc_lt_succ.not_ge (hmin _ bad)
  · intro j hj
    apply le_antisymm _ (small j hj.2)
    by_contra! hij
    have hu := (mem _).mp hi
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i hij).elim
    | succ j =>
      have hij' : i ≤ j.castSucc := by simpa [Fin.le_def, Fin.lt_def] using hij
      exact (hj.1.not_ge (by rw [join]; exact hu.trans (mono.monotone hij'))).elim

def bins {c : Cuts n k} {X : Sample n} (h : Valid c X) : Occupied n (k+1) :=
  fromSample (NeZero.pos n) X h.1 (left c X) (right c X)
    (by intro i; cases i using Fin.cases with
        | zero => simp [left]
        | succ j => simpa [left] using (h.1 (c j)).1.le)
    (by intro i; cases i using Fin.lastCases with
        | last => simp [right]
        | cast j => simpa [right] using (h.1 (c j)).2)
    h.2.1 (cover h) h.2.2

def hist (c : Cuts n k) (X : Sample n) (x : ℝ) :=
  ∑ i, (Ioc (left c X i) (right c X i)).indicator
    (fun _ => (binCount X (left c X i) (right c X i) : ℝ) / n /
      (right c X i - left c X i)) x

omit [NeZero n] in
theorem meas_hist (c : Cuts n k) : Measurable fun z : Sample n × ℝ =>
    hist c z.1 z.2 := by
  apply Finset.measurable_fun_sum
  intro i _
  have hm : Measurable fun X : Sample n => binCount X (left c X i) (right c X i) := by
    apply Finset.measurable_fun_sum
    intro j _
    exact Measurable.ite ((measurableSet_lt (meas_left c i) (measurable_pi_apply j)).inter
      (measurableSet_le (measurable_pi_apply j) (meas_right c i))) measurable_const measurable_const
  simp only [indicator_apply]
  apply Measurable.ite _ _ measurable_const
  · exact (measurableSet_lt ((meas_left c i).comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd ((meas_right c i).comp measurable_fst))
  · exact ((((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hm).div measurable_const).div ((meas_right c i).sub (meas_left c i))).comp
      measurable_fst

def loglik (c : Cuts n k) (X : Sample n) := ∑ t, Real.log (hist c X (X t))

open scoped Classical in
def cost (X : Sample n) (c : Cuts n k) :=
  if Valid c X then -Real.exp (loglik c X) else 0

omit [NeZero n] in
theorem meas_cost (c : Cuts n k) : Measurable fun X => cost X c := by
  have h : Measurable (loglik c) := Finset.measurable_fun_sum _ fun i _ =>
    ((meas_hist c).comp (measurable_id.prodMk (measurable_pi_apply i))).log
  exact Measurable.ite (measurable_valid c) h.exp.neg measurable_const

def mle (n k : ℕ) [NeZero n] : Sample n → Cuts n k :=
  (finite_min (cost (n := n) (k := k)) meas_cost).choose

theorem meas_mle : Measurable (mle n k) := (finite_min (cost (n := n) (k := k)) meas_cost).choose_spec.1

/-- Exponentiation separates valid fits from the zero sentinel, even
when a feasible fit has a negative log likelihood. -/
theorem exact_mle {X : Sample n} {c : Cuts n k} (hc : Valid c X) :
    Valid (mle n k X) X ∧ loglik c X ≤ loglik (mle n k X) X := by
  have h : cost X (mle n k X) ≤ cost X c := (finite_min (cost (n := n) (k := k)) meas_cost).choose_spec.2 X c
  unfold cost at h
  rw [ite_eq_left hc] at h
  split at h
  · exact ⟨by assumption, Real.exp_le_exp.mp (neg_le_neg_iff.mp h)⟩
  · linarith [Real.exp_pos (loglik c X)]

def oneBin (n : ℕ) [NeZero n] : Occupied n 1 where
  left _ := 0
  right _ := 1
  count _ := n
  pos := NeZero.pos n
  nonempty _ := NeZero.pos n
  total := by simp
  lo _ := le_rfl
  hi _ := le_rfl
  width _ := by
    have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
    simpa using div_le_one_of_le₀ hn (by positivity)
  cover _ hx := ⟨0,hx,fun i _ => Subsingleton.elim i 0⟩

open scoped Classical in
/-- p is the price per observation as a function of the bin count. An
unavailable index duplicates the one-bin candidate with its own price. -/
def entry (p : ℕ → ℝ) (k : ℕ) : Rule n := fun X =>
  if h : Valid (mle n k X) X then ⟨k+1, bins h, p (k+1)⟩
  else ⟨1, oneBin n, p 1⟩

theorem entry_exact (p : ℕ → ℝ) {X : Sample n} {c : Cuts n k} (hc : Valid c X) :
    (entry p k X).k = k+1 ∧ (entry p k X).price = p (k+1) ∧
    loglik c X ≤ ∑ t, Real.log ((entry p k X).bins.hist (X t)) := by
  obtain ⟨hv,hm⟩ := exact_mle hc
  unfold entry
  rw [dite_eq_left hv]
  exact ⟨rfl,rfl,hm⟩

theorem meas_available (n k : ℕ) [NeZero n] :
    MeasurableSet {X | Valid (mle n k X) X} := by
  rw [measurableSet_setOfPred]
  exact pick (f := fun X c => Valid c X) meas_mle fun c =>
    measurableSet_setOfPred.mp (measurable_valid c)

theorem entry_price (p : ℕ → ℝ) (k : ℕ) (X : Sample n) :
    (entry p k X).price = p (entry p k X).k := by
  unfold entry
  split <;> rfl

theorem meas_count (p : ℕ → ℝ) (k : ℕ) :
    Measurable fun X : Sample n => (entry p k X).k := by
  classical
  convert Measurable.ite (meas_available n k) (measurable_const (a := k+1))
    (measurable_const (a := (1:ℕ))) using 1
  funext X
  unfold entry
  by_cases h : Valid (mle n k X) X <;> simp [h]
  exact fun _ => Classical.propDecidable _

theorem meas_entry (p : ℕ → ℝ) (k : ℕ) :
    Measurable fun z : Sample n × ℝ => (entry p k z.1).bins.hist z.2 := by
  classical
  have hm : Measurable fun z : Sample n × ℝ => hist (mle n k z.1) z.1 z.2 :=
    pick (f := fun z c => hist c z.1 z.2) (meas_mle.comp measurable_fst) meas_hist
  have ho : Measurable fun z : Sample n × ℝ => (oneBin n).hist z.2 := by
    unfold Occupied.hist
    exact Finset.measurable_fun_sum _ fun i _ =>
      (measurable_const.indicator measurableSet_Ioc).comp measurable_snd
  convert Measurable.ite (measurable_fst (meas_available n k)) hm ho using 1
  funext z
  by_cases h : Valid (mle n k z.1) z.1
  · unfold entry
    rw [dite_eq_left h]
    simp only [mem_ofPred_eq, h, ite_true]
    rfl
  · unfold entry
    rw [dite_eq_right h]
    simp [h]
  exact fun _ => Classical.propDecidable _

def logRatio (a : Rule n) (z : Sample n × ℝ) :=
  Real.log ((a z.1).bins.hist z.2 / density z.2)

omit [NeZero n] in
theorem loss_int (a : Rule n) (hm : Measurable (logRatio a)) :
    Integrable (loss a) (iid n) := by
  have hl : Measurable (loss a) := hm.stronglyMeasurable.integral_prod_right'.measurable.neg
  apply (integrable_const (2 + Real.log n)).mono' hl.aestronglyMeasurable
  filter_upwards with X
  let v := (a X).bins.fit (slope (sampleMean X))
  change ‖-(∫ x, Real.log (v.v x) ∂linearLaw)‖ ≤ _
  rw [norm_neg, Real.norm_eq_abs]
  refine abs_integral_le_integral_abs.trans ?_
  have h : ∀ᵐ x ∂linearLaw, |Real.log (v.v x)| ≤ 2 + Real.log n :=
    support.mono fun x hx => ((a X).bins.log_bounds hx).2
  simpa using integral_mono_ae v.logInt.abs (integrable_const (2 + Real.log n)) h

theorem meas_log (p : ℕ → ℝ) (k : ℕ) : Measurable (logRatio (entry (n:=n) p k)) :=
  ((meas_entry p k).div (show Measurable (fun z : Sample n × ℝ => density z.2) by
    unfold density; fun_prop)).log

theorem price_int (p : ℕ → ℝ) (k : ℕ) :
    Integrable (fun X : Sample n => (entry p k X).price) (iid n) := by
  have hm : Measurable fun X : Sample n => (entry p k X).price := by
    simp_rw [entry_price]
    exact (measurable_of_countable p).comp (meas_count p k)
  apply (integrable_const (|p 1| + |p (k+1)|)).mono' hm.aestronglyMeasurable
  filter_upwards with X
  rw [Real.norm_eq_abs]
  unfold entry
  split <;> simp

theorem meas_score (p : ℕ → ℝ) (k : ℕ) : Measurable (score (entry (n:=n) p k)) := by
  have h : Measurable (fun z : Sample n × ℝ =>
      pilotRatio (slope (sampleMean z.1)) z.2) := by
    unfold pilotRatio density slope sampleMean
    fun_prop
  have hm := (h.mul (meas_log p k)).stronglyMeasurable.integral_prod_right'
    (ν := linearLaw)
  have hq : Measurable fun X : Sample n => (entry p k X).price := by
    simp_rw [entry_price]
    exact (measurable_of_countable p).comp (meas_count p k)
  exact hm.measurable.neg.add hq

def index (p : ℕ → ℝ) (n : ℕ) [NeZero n] : Sample n → Fin n :=
  (finite_min (fun X (i : Fin n) => score (entry p i.val) X)
    (fun i => meas_score p i.val)).choose

theorem meas_index (p : ℕ → ℝ) : Measurable (index p n) :=
  (finite_min (fun X (i : Fin n) => score (entry p i.val) X)
    (fun i => meas_score p i.val)).choose_spec.1

def selected (p : ℕ → ℝ) : Rule n := fun X => entry p (index p n X).val X

theorem wins (p : ℕ → ℝ) (X : Sample n) (i : Fin n) :
    score (selected p) X ≤ score (entry p i.val) X :=
  (finite_min (fun X (i : Fin n) => score (entry p i.val) X)
    (fun i => meas_score p i.val)).choose_spec.2 X i

theorem selected_int (p : ℕ → ℝ) : Integrable (loss (selected p)) (iid n) := by
  apply loss_int
  exact pick (a := fun z : Sample n × ℝ => index p n z.1)
    (f := fun z i => logRatio (entry p i.val) z)
    ((meas_index p).comp measurable_fst) (fun i => meas_log p i.val)

/-- The actual number of bins can differ from the search index plus one
when that index is unavailable. -/
theorem meas_selected_count (p : ℕ → ℝ) :
    Measurable fun X : Sample n => (selected p X).k :=
  pick (f := fun X (i : Fin n) => (entry p i.val X).k)
    (meas_index p) (fun i => meas_count p i.val)

theorem meas_selected_hist (p : ℕ → ℝ) :
    Measurable fun z : Sample n × ℝ => (selected p z.1).bins.hist z.2 :=
  pick (a := fun z : Sample n × ℝ => index p n z.1)
    (f := fun z i => (entry p i.val z.1).bins.hist z.2)
    ((meas_index p).comp measurable_fst) (fun i => meas_entry p i.val)

/-- Any measurable index into the same fitted list, possibly using truth. -/
def atIndex (p : ℕ → ℝ) (b : Sample n → Fin n) : Rule n :=
  fun X => entry p (b X).val X

theorem indexed_price_int (p : ℕ → ℝ) {b : Sample n → Fin n} (hb : Measurable b) :
    Integrable (fun X => (atIndex p b X).price) (iid n) := by
  have hm : Measurable fun X => (atIndex p b X).price := by
    unfold atIndex
    simp_rw [entry_price]
    exact (measurable_of_countable p).comp
      (pick (f := fun X (i : Fin n) => (entry p i.val X).k) hb (fun i => meas_count p i.val))
  let v := fun i : Fin n => |p (i.val+1)|
  apply (integrable_const (|p 1| + ∑ i, v i)).mono' hm.aestronglyMeasurable
  filter_upwards with X
  have hl := Finset.single_le_sum (f := v) (fun i _ => abs_nonneg _) (Finset.mem_univ (b X))
  have hv : 0 ≤ ∑ i, v i := (abs_nonneg _).trans hl
  rw [Real.norm_eq_abs]
  unfold atIndex entry
  split
  · exact hl.trans (le_add_of_nonneg_left (abs_nonneg _))
  · exact le_add_of_nonneg_right hv

theorem search_oracle (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) {b : Sample n → Fin n}
    (hb : Measurable b) {ε : ℝ} (he : 0 < ε) :
    (1-ε)*(∫ X, loss (selected p) X ∂iid n) ≤
      (1+ε)*(∫ X, loss (atIndex p b) X ∂iid n) +
      (∫ X, (atIndex p b X).price ∂iid n) + 44*(2+Real.log n)/(ε*n) := by
  apply iid_oracle (NeZero.pos n) _ _ he (selected_int p) _ (indexed_price_int p hb)
  · filter_upwards with X
    unfold selected
    rw [entry_price]
    exact hp _
  · exact ae_of_all _ fun X => wins p X (b X)
  · exact loss_int _ (pick (a := fun z : Sample n × ℝ => b z.1)
      (f := fun z i => logRatio (entry p i.val) z)
      (hb.comp measurable_fst) (fun i => meas_log p i.val))

theorem meas_loss (p : ℕ → ℝ) (i : Fin n) :
    Measurable (loss (entry (n:=n) p i.val)) :=
  (meas_log p i.val).stronglyMeasurable.integral_prod_right'.measurable.neg

/-- Hindsight selects among the very same tie-broken fits. -/
def best (p : ℕ → ℝ) (n : ℕ) [NeZero n] : Sample n → Fin n :=
  (finite_min (fun X (i : Fin n) => loss (entry p i.val) X) (meas_loss p)).choose

theorem meas_best (p : ℕ → ℝ) : Measurable (best p n) :=
  (finite_min (fun X (i : Fin n) => loss (entry p i.val) X) (meas_loss p)).choose_spec.1

theorem best_le (p : ℕ → ℝ) (X : Sample n) (i : Fin n) :
    loss (atIndex p (best p n)) X ≤ loss (entry p i.val) X :=
  (finite_min (fun X (i : Fin n) => loss (entry p i.val) X) (meas_loss p)).choose_spec.2 X i

/-- Modified RMG price per observation, counting bins from one. -/
def reduced (n k : ℕ) : ℝ :=
  (Real.log ((n-1).choose (k-1)) + ((k-1 : ℕ) : ℝ) +
    Real.log k ^ (5/2 : ℝ)) / (n * Real.log n)

theorem reduced_nonneg (n k : ℕ) : 0 ≤ reduced n k := by
  unfold reduced
  positivity

theorem reduced_oracle (n : ℕ) [NeZero n] {ε : ℝ} (he : 0 < ε) :
    let p := reduced n
    let j := atIndex p (best p n)
    (1-ε)*(∫ X, loss (selected p) X ∂iid n) ≤
      (1+ε)*(∫ X, loss j X ∂iid n) +
      (∫ X, (j X).price ∂iid n) + 44*(2+Real.log n)/(ε*n) :=
  search_oracle _ (reduced_nonneg n) (meas_best _) he

/-- Without the optional price, the only remainder is the pilot error. -/
theorem unpriced_oracle (n : ℕ) [NeZero n] {ε : ℝ} (he : 0 < ε) :
    (1-ε)*(∫ X, loss (selected (fun _ => 0)) X ∂iid n) ≤
      (1+ε)*(∫ X, loss (atIndex (fun _ => 0) (best (fun _ => 0) n)) X ∂iid n)
        + 44*(2+Real.log n)/(ε*n) := by
  have h := search_oracle (fun _ => 0) (fun _ => le_rfl) (meas_best (n:=n) (fun _ => 0)) he
  simpa only [atIndex, entry_price, integral_zero, add_zero] using h

theorem valid_one {X : Sample n} (hx : ∀ t, X t ∈ Ioc (0:ℝ) 1) (c : Cuts n 0) :
    Valid c X := by
  refine ⟨hx, ?_, ?_⟩
  · intro i
    have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
    have hr : right c X i = 1 := by
      rw [show i = Fin.last 0 by ext; simp]
      simp only [right, Fin.lastCases_last]
    rw [hr, show i = 0 by ext; simp]
    simpa [left] using div_le_one_of_le₀ hn (by positivity)
  · intro i
    have hr : right c X i = 1 := by
      rw [show i = Fin.last 0 by ext; simp]
      simp only [right, Fin.lastCases_last]
    rw [hr, show i = 0 by ext; simp]
    exact ⟨0, by simpa [left] using hx 0⟩

theorem fallback (p : ℕ → ℝ) {X : Sample n} (h : ¬ ∃ c : Cuts n k, Valid c X) :
    entry p k X = ⟨1, oneBin n, p 1⟩ := by
  unfold entry
  exact dite_eq_right fun hv => h ⟨_, hv⟩

def risk (p : ℕ → ℝ) (n : ℕ) [NeZero n] :=
  ∫ X, loss (selected p) X ∂iid n

def hindsight (p : ℕ → ℝ) (n : ℕ) [NeZero n] :=
  ∫ X, loss (atIndex p (best p n)) X ∂iid n

theorem hindsight_le (p : ℕ → ℝ) (n : ℕ) [NeZero n] : hindsight p n ≤ risk p n := by
  have hm : Measurable (logRatio (atIndex p (best p n))) :=
    pick (a := fun z : Sample n × ℝ => best p n z.1)
      (f := fun z i => logRatio (entry p i.val) z)
      ((meas_best p).comp measurable_fst) (fun i => meas_log p i.val)
  exact integral_mono (loss_int _ hm) (selected_int p) (fun X => best_le p X (index p n X))

open Filter
open scoped Topology

/-- The unpriced pilot only needs a lower rate for the count oracle.
Use n+1 observations so all terms have positive sample size. -/
theorem unpriced_attainment
    (ho : ∀ᶠ n : ℕ in atTop, 0 < hindsight (fun _ => 0) (n+1))
    (hr : Tendsto (fun n : ℕ => (2 + Real.log (n+1 : ℕ)) /
      (n+1 : ℕ) / hindsight (fun _ => 0) (n+1)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => risk (fun _ => 0) (n+1) /
      hindsight (fun _ => 0) (n+1)) atTop (𝓝 1) := by
  let H := fun n : ℕ => hindsight (fun _ => 0) (n+1)
  let A := fun n : ℕ => (2 + Real.log (n+1 : ℕ)) / (n+1 : ℕ) / H n
  let e := fun n => Real.sqrt (A n)
  have hs : Tendsto e atTop (𝓝 0) := by simpa [e, A, H] using hr.sqrt
  refine attainment (trial := H) (remainder := fun n => 44 * e n * H n)
    ho (Eventually.of_forall fun n => hindsight_le _ _) ?_ hs ?_ ?_
  · filter_upwards [ho] with n hn
    change 0 < H n at hn
    have hA : 0 < A n := by
      have := Real.log_natCast_nonneg (n+1)
      unfold A
      positivity
    have he : 0 < e n := Real.sqrt_pos.mpr hA
    have eq : 44*(2+Real.log (n+1 : ℕ))/(e n * (n+1 : ℕ)) = 44 * e n * H n := by
      have hsq : e n ^ 2 = (2 + Real.log (n+1 : ℕ)) / (n+1 : ℕ) / H n :=
        Real.sq_sqrt hA.le
      field_simp at hsq ⊢
      linarith
    rw [← eq]
    exact unpriced_oracle (n+1) he
  · apply tendsto_const_nhds.congr'
    filter_upwards [ho] with n hn
    exact (div_self hn.ne').symm
  · have h : Tendsto (fun n => 44 * e n) atTop (𝓝 0) := by
      simpa using hs.const_mul 44
    apply h.congr'
    filter_upwards [ho] with n hn
    exact (mul_div_cancel_right₀ _ hn.ne').symm

end OracleCount.HistogramAIC.LikelihoodPilot.Search
