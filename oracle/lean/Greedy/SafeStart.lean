import Greedy.StuckSample
import ClassRule.Basic
import FrequencyRule.Compare

/-! # A safe start

Section 1 of oracle/entries/greedy.md. A rule starts from k equal bins and adds a cut only when
the true loss falls. It may choose the bins and the cuts in any way, and an observation at a cut may
go to either side. So full greedy splitting is one example. Its loss is never larger than that of
the k equal bins, on any sample. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace GreedySafe
open GreedyStuck
open OracleCount OracleCount.GeneralPilot OracleCount.FrequencyRule

section run
variable {X : List ℝ} {f : ℝ → ℝ} {l r : Cut X}

/-- Q is P with one more cut, and the loss has fallen. -/
def Split (f : ℝ → ℝ) (l r : Cut X) (P Q : List (Cut X)) : Prop :=
  (∃ as c bs, P = as ++ bs ∧ Q = as ++ c :: bs) ∧ Cuts l Q r ∧ loss f l Q r < loss f l P r

/-- P 0, P 1, … are the cuts after 0, 1, … steps of a rule that starts from the cuts S. It adds
one cut at a time, only when the loss falls, and it may stop. -/
structure Splitting (f : ℝ → ℝ) (l r : Cut X) (S : List (Cut X)) (P : ℕ → List (Cut X)) : Prop where
  start : P 0 = S
  step : ∀ m, P (m+1) = P m ∨ Split f l r (P m) (P (m+1))

/-- The loss in the end: the limit of the losses, see `Splitting.tendsto`. -/
def finalLoss (f : ℝ → ℝ) (l r : Cut X) (P : ℕ → List (Cut X)) : ℝ := ⨅ m, loss f l (P m) r

theorem loss_nonneg (h : l.x < r.x) (P : List (Cut X)) : 0 ≤ loss f l P r :=
  intervalIntegral.integral_nonneg_of_forall h.le fun _ => sq_nonneg _

variable {S : List (Cut X)} {P : ℕ → List (Cut X)}

theorem Splitting.antitone (h : Splitting f l r S P) : Antitone fun m => loss f l (P m) r :=
  antitone_nat_of_succ_le fun m => (h.step m).elim (fun e => by rw [e]) fun e => e.2.2.le

theorem Splitting.cuts (h : Splitting f l r S P) (hS : Cuts l S r) (m : ℕ) : Cuts l (P m) r := by
  induction m with
  | zero => rwa [h.start]
  | succ m ih => exact (h.step m).elim (fun e => by rwa [e]) fun e => e.2.1

theorem Splitting.tendsto (h : Splitting f l r S P) (hlr : l.x < r.x) :
    Tendsto (fun m => loss f l (P m) r) atTop (𝓝 (finalLoss f l r P)) :=
  tendsto_atTop_ciInf h.antitone ⟨0, forall_mem_range.mpr fun _ => loss_nonneg hlr _⟩

/-- **A safe start.** On every sample the final loss is at most the loss at the start. -/
theorem Splitting.safe (h : Splitting f l r S P) (hlr : l.x < r.x) :
    finalLoss f l r P ≤ loss f l S r := by
  rw [← h.start]
  exact ciInf_le ⟨0, forall_mem_range.mpr fun _ => loss_nonneg hlr _⟩ 0

end run

/-! ### Cuts with every observation at the cut on the right -/

variable {n : ℕ} {f : ℝ → ℝ}

/-- The cut at x with observations at x sent to the right, as for bins [a,b). -/
def cutAt (X : Fin n → ℝ) (x : ℝ) : Cut (List.ofFn X) :=
  ⟨x, (List.ofFn X).countP (fun y => y < x), le_rfl,
    List.countP_mono_left fun y _ hy => by simp only [decide_eq_true_eq] at hy ⊢; exact hy.le⟩

theorem countP_ofFn (X : Fin n → ℝ) (p : ℝ → Prop) [DecidablePred p] :
    (((List.ofFn X).countP (fun y => p y) : ℕ) : ℝ) = ∑ i, if p (X i) then (1:ℝ) else 0 := by
  rw [Finset.sum_boole, List.countP_ofFn]
  simp

theorem height_cutAt (X : Fin n → ℝ) {a b : ℝ} (hab : a ≤ b) :
    height (cutAt X a) (cutAt X b) = sampleHeight X a b := by
  have h : (∑ i, if X i < b then (1:ℝ) else 0) - (∑ i, if X i < a then (1:ℝ) else 0) =
      ∑ i, if a ≤ X i ∧ X i < b then (1:ℝ) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_or_ge (X i) a with h1 | h1
    · simp [h1, h1.trans_le hab, h1.not_ge]
    · simp [h1, h1.not_gt]
  simp only [height, cutAt, sampleHeight, sampleMass, List.length_ofFn, countP_ofFn, h]

/-- The bins of a chain of cuts. -/
def chainBins : ℝ → List ℝ → ℝ → Bins
  | a, [], r => {(a, r)}
  | a, c :: cs, r => insert (a, c) (chainBins c cs r)

theorem chain_mem {cs : List ℝ} : ∀ {a r : ℝ}, Increasing id a cs r → ∀ e ∈ chainBins a cs r,
    a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ r := by
  induction cs with
  | nil => intro a r h e he; simp only [chainBins, Finset.mem_singleton] at he; subst he
           exact ⟨le_rfl, increasing_nil.mp h, le_rfl⟩
  | cons c cs ih =>
    intro a r h e he
    obtain ⟨h1, h2⟩ := increasing_cons.mp h
    simp only [id] at h1
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨le_rfl, h1, h2.lt.le⟩
    · obtain ⟨h3, h4, h5⟩ := ih h2 e he
      exact ⟨h1.le.trans h3, h4, h5⟩

theorem chain_sum {cs : List ℝ} {a c r : ℝ} (h : Increasing id a (c :: cs) r) (φ : ℝ × ℝ → ℝ) :
    ∑ e ∈ chainBins a (c :: cs) r, φ e = φ (a, c) + ∑ e ∈ chainBins c cs r, φ e :=
  Finset.sum_insert fun he => ((increasing_cons.mp h).1).not_ge
    (chain_mem (increasing_cons.mp h).2 _ he).1

theorem chain_free {cs : List ℝ} (h : Increasing id 0 cs 1) : FreePartition (chainBins 0 cs 1) := by
  refine ⟨fun e he => chain_mem h e he, fun _ _ => ⟨trivial, trivial⟩, ?_, ?_⟩
  · suffices H : ∀ cs : List ℝ, ∀ a r : ℝ, Increasing id a cs r → ∀ e ∈ chainBins a cs r,
        ∀ d ∈ chainBins a cs r, e = d ∨ e.2 ≤ d.1 ∨ d.2 ≤ e.1 from H _ _ _ h
    intro cs
    induction cs with
    | nil => intro a r _ e he d hd
             simp only [chainBins, Finset.mem_singleton] at he hd; exact .inl (he.trans hd.symm)
    | cons c cs ih =>
      intro a r h e he d hd
      have h2 := (increasing_cons.mp h).2
      rcases Finset.mem_insert.mp he with rfl | he <;> rcases Finset.mem_insert.mp hd with rfl | hd
      · exact .inl rfl
      · exact .inr (.inl (chain_mem h2 d hd).1)
      · exact .inr (.inr (chain_mem h2 e he).1)
      · exact ih c r h2 e he d hd
  · suffices H : ∀ cs : List ℝ, ∀ a r : ℝ, ∀ t ∈ Ico a r, ∃ e ∈ chainBins a cs r, t ∈ Ico e.1 e.2 from
      H _ _ _
    intro cs
    induction cs with
    | nil => exact fun a r t ht => ⟨_, Finset.mem_singleton_self _, ht⟩
    | cons c cs ih =>
      intro a r t ht
      rcases lt_or_ge t c with h1 | h1
      · exact ⟨_, Finset.mem_insert_self _ _, ht.1, h1⟩
      · obtain ⟨e, he, h2⟩ := ih c r t ⟨h1, ht.2⟩
        exact ⟨e, Finset.mem_insert_of_mem he, h2⟩

/-- `ClassRule.histLoss_free`, repeated to keep the imports small. -/
private theorem histLoss_sum (h : H1Density f) (X : Fin n → ℝ) {B : Bins}
    (hB : FreePartition B) : histLoss f X B = lossOf f X B := by
  rw [← histLoss_ext, PartitionOn.histLoss_cont hB X h.dens.cont]
  refine Finset.sum_congr rfl fun e he => intervalIntegral.integral_congr fun x hx => ?_
  obtain ⟨hl, hw, hr⟩ := hB.proper _ he
  rw [uIcc_of_le hw.le] at hx
  rw [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1, hx.2.trans hr⟩)]

theorem cuts_cutAt (X : Fin n → ℝ) {cs : List ℝ} : ∀ {a r : ℝ}, Increasing id a cs r →
    Cuts (cutAt X a) (cs.map (cutAt X)) (cutAt X r) := by
  induction cs with
  | nil => exact fun h => increasing_nil.mpr ((increasing_nil (t := id)).mp h)
  | cons c cs ih =>
    exact fun h => increasing_cons.mpr ⟨(increasing_cons (t := id)).mp h |>.1,
      ih ((increasing_cons (t := id)).mp h).2⟩

/-- With this convention the loss is that of the histogram on the bins [a,b) of the chain. -/
theorem loss_cutAt (h : H1Density f) (X : Fin n → ℝ) {cs : List ℝ} (hcs : Increasing id 0 cs 1) :
    loss f (cutAt X 0) (cs.map (cutAt X)) (cutAt X 1) = histLoss f X (chainBins 0 cs 1) := by
  rw [histLoss_sum h X (chain_free hcs), lossOf]
  suffices H : ∀ cs : List ℝ, ∀ a : ℝ, 0 ≤ a → Increasing id a cs 1 →
      loss f (cutAt X a) (cs.map (cutAt X)) (cutAt X 1) =
        ∑ e ∈ chainBins a cs 1, binLossOf f X e.1 e.2 from H cs 0 le_rfl hcs
  have one {a b : ℝ} (hab : a < b) : loss f (cutAt X a) [] (cutAt X b) = binLossOf f X a b := by
    simp only [loss, hist, binLossOf, height_cutAt X hab.le]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have i0 : IntervalIntegrable f volume 0 1 := (ClassRule.h1_cont h).intervalIntegrable_of_Icc zero_le_one
  have i1 : IntervalIntegrable (fun x => f x ^ 2) volume 0 1 :=
    ((ClassRule.h1_cont h).pow 2).intervalIntegrable_of_Icc zero_le_one
  intro cs
  induction cs with
  | nil =>
    intro a _ h1
    have h1 : a < 1 := (increasing_nil (t := id)).mp h1
    rw [List.map_nil, one h1]; simp [chainBins]
  | cons c cs ih =>
    intro a ha h1
    obtain ⟨h2, h3⟩ := increasing_cons.mp h1
    simp only [id] at h2
    have h7 : uIcc a 1 ⊆ uIcc 0 1 := by
      have : a ≤ 1 := h1.lt.le
      rw [uIcc_of_le this, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha le_rfl
    rw [(loss_cons (cuts_cutAt X h1) (i0.mono_set h7) (i1.mono_set h7)).2 _ _ rfl,
      ih c (ha.trans h2.le) h3, one h2,
      chain_sum h1 fun e => binLossOf f X e.1 e.2]

/-! ### Equal bins -/

/-- The inner cuts 1/k, …, (k-1)/k of k equal bins. -/
def evenCuts (k : ℕ) : List ℝ := (List.range' 1 (k-1)).map fun i : ℕ => (i:ℝ)/k

theorem even_chain {k : ℕ} (hk : 0 < k) : Increasing id 0 (evenCuts k) 1 ∧
    chainBins 0 (evenCuts k) 1 = evenBins k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  suffices H : ∀ m i : ℕ, Increasing id ((i:ℝ)/k) ((List.range' (i+1) m).map fun j : ℕ => (j:ℝ)/k)
      (((i+1+m : ℕ):ℝ)/k) ∧
      chainBins ((i:ℝ)/k) ((List.range' (i+1) m).map fun j : ℕ => (j:ℝ)/k) (((i+1+m : ℕ):ℝ)/k) =
        (Finset.Ico i (i+1+m)).image fun j : ℕ => ((j:ℝ)/k, ((j:ℝ)+1)/k) by
    have h1 := H (k-1) 0
    rw [show 0+1+(k-1) = k by omega, Nat.cast_zero, zero_div, div_self hk'.ne'] at h1
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [evenBins, Finset.range_eq_Ico]
  intro m
  induction m with
  | zero =>
    intro i
    refine ⟨increasing_nil.mpr ?_, ?_⟩
    · simp only [id]; gcongr; omega
    · simp [chainBins]
  | succ m ih =>
    intro i
    obtain ⟨h1, h2⟩ := ih (i+1)
    rw [show i+1+1+m = i+1+(m+1) by omega] at h1 h2
    rw [List.range'_succ, List.map_cons]
    refine ⟨increasing_cons.mpr ⟨?_, h1⟩, ?_⟩
    · simp only [id]; gcongr; omega
    · rw [chainBins, h2, ← Finset.insert_Ico_add_one_left_eq_Ico (show i < i+1+(m+1) by omega),
        Finset.image_insert]
      simp

/-- The start: k equal bins. -/
def evenStart (X : Fin n → ℝ) (k : ℕ) : List (Cut (List.ofFn X)) := (evenCuts k).map (cutAt X)

theorem even_loss (h : H1Density f) (X : Fin n → ℝ) {k : ℕ} (hk : 0 < k) :
    loss f (cutAt X 0) (evenStart X k) (cutAt X 1) = histLoss f X (evenBins k) := by
  rw [evenStart, loss_cutAt h X (even_chain hk).1, (even_chain hk).2]

/-- **Splitting from k equal bins is never worse than those k bins, on any sample.** -/
theorem safe_start (h : H1Density f) (X : Fin n → ℝ) {k : ℕ} (hk : 0 < k)
    {P : ℕ → List (Cut (List.ofFn X))}
    (hP : Splitting f (cutAt X 0) (cutAt X 1) (evenStart X k) P) :
    finalLoss f (cutAt X 0) (cutAt X 1) P ≤ histLoss f X (evenBins k) :=
  (hP.safe (show (0:ℝ) < 1 from one_pos)).trans_eq (even_loss h X hk)

end GreedySafe
