module

public import BorelCounts.Marked
import Mathlib.Tactic

/-! Ordered lists of knots. A partition is read off its knots in increasing order, and a
weakly increasing list of knots with consistent counts gives a marked partition. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount
variable {n N : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop} {f : ℝ → ℝ}
  {l x r : ℝ} {M : Type*} [AddCommMonoid M]

theorem PartitionOn.histLoss_eq_sum (h : PartitionOn allowed B) (hf : SquareInt f)
    (X : Fin n → ℝ) : histLoss f X B = lossOf f X B := by
  have hint (e : ℝ × ℝ) (he : e ∈ B) :
      IntegrableOn (fun z => (histogram X B z - f z) ^ 2) (Ico e.1 e.2) volume := by
    rw [integrableOn_congr_fun (g := fun z => (f z - sampleHeight X e.1 e.2) ^ 2)
      (fun z hz => by simp only [h.histogram_eq X he hz]; ring) measurableSet_Ico,
      integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    exact (hf.shift _ e.1 e.2).1
  unfold histLoss lossOf
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc, ← h.union_eq,
    integral_biUnion_finset B (fun _ _ => measurableSet_Ico) h.disjoint hint]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [binLossOf, intervalIntegral.integral_of_le (h.proper e he).2.1.le,
    ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun z hz => by
    simp only [h.histogram_eq X he hz]; ring

/-! Removing knots between empty bins. -/

theorem PartitionOn.merge_sum (h : PartitionOn allowed B) (he : (l, x) ∈ B) (hg : (x, r) ∈ B)
    (g : ℝ × ℝ → M) :
    ∑ e ∈ mergeBin B l x r, g e + (g (l, x) + g (x, r)) = ∑ e ∈ B, g e + g (l, r) := by
  have hlx : l < x := (h.proper _ he).2.1
  have hxr : x < r := (h.proper _ hg).2.1
  have hg' : (x, r) ∈ B.erase (l, x) := Finset.mem_erase.mpr ⟨by simp [hlx.ne'], hg⟩
  have hn : (l, r) ∉ (B.erase (l, x)).erase (x, r) := by
    intro hm
    have hb := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2
    rcases h.sep _ hb _ he with h' | h' | h'
    · simp only [Prod.mk.injEq, true_and] at h'; linarith
    · simp only at h'; linarith
    · simp only at h'; linarith
  unfold mergeBin
  rw [Finset.sum_insert hn, ← Finset.add_sum_erase B _ he, ← Finset.add_sum_erase _ _ hg']
  abel

/-- Number of bins with exactly `k` observations. -/
def sizeCount (X : Fin n → ℝ) (B : Bins) (k : ℕ) : ℕ :=
  (B.filter fun e => (n : ℝ) * sampleMass X e.1 e.2 = k).card

def markedSize (X : Fin n → ℝ) (σ : ℝ → Bool) (B : Bins) (k : ℕ) : ℕ :=
  (B.filter fun e => (n : ℝ) * markedMass X σ e = k).card

def markedOccupied (X : Fin n → ℝ) (σ : ℝ → Bool) (B : Bins) : ℕ :=
  (B.filter fun e => 0 < markedMass X σ e).card

theorem PartitionOn.adjacent_empty (h : PartitionOn allowed B) (X : Fin n → ℝ)
    (hc : 2 * n + 1 < B.card) :
    ∃ l x r, (l, x) ∈ B ∧ (x, r) ∈ B ∧ sampleMass X l x = 0 ∧ sampleMass X x r = 0 := by
  classical
  by_contra! hbad
  have hocc := h.occupied_le X
  let S := B.filter fun e => ¬ 0 < sampleMass X e.1 e.2
  have hS : B.card = occupied X B + S.card :=
    (Finset.card_filter_add_card_filter_not (s := B) fun e => 0 < sampleMass X e.1 e.2).symm
  have h1 : (S.filter fun e => ¬ e.2 < 1).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun e he g hg => ?_
    obtain ⟨he, he1⟩ := Finset.mem_filter.mp he
    obtain ⟨hg, hg1⟩ := Finset.mem_filter.mp hg
    have heB := (Finset.mem_filter.mp he).1
    have hgB := (Finset.mem_filter.mp hg).1
    have pe := h.proper e heB
    have pg := h.proper g hgB
    rcases h.sep e heB g hgB with h' | h' | h'
    · exact h'
    · linarith [not_lt.mp he1]
    · linarith [not_lt.mp hg1]
  have h2 : (S.filter fun e => e.2 < 1).card ≤ occupied X B := by
    have hnext : ∀ e ∈ S.filter fun e => e.2 < 1, ∃ s, (e.2, s) ∈ B := by
      intro e he
      obtain ⟨he, he1⟩ := Finset.mem_filter.mp he
      obtain ⟨g, hg, hge⟩ := h.next (Finset.mem_filter.mp he).1 he1
      exact ⟨g.2, by rw [← hge]; exact hg⟩
    choose! s hs using hnext
    refine Finset.card_le_card_of_injOn (fun e => (e.2, s e)) ?_ ?_
    · intro e he
      have hsB := hs e he
      obtain ⟨heS, he1⟩ := Finset.mem_filter.mp he
      obtain ⟨heB, hz⟩ := Finset.mem_filter.mp heS
      have hz' : sampleMass X e.1 e.2 = 0 := by
        refine le_antisymm (not_lt.mp hz) ?_
        rw [sampleMass_card]; positivity
      refine Finset.mem_filter.mpr ⟨hsB, lt_of_le_of_ne ?_ (hbad e.1 e.2 (s e) heB hsB hz').symm⟩
      rw [sampleMass_card]; positivity
    · intro e he g hg heq
      have heB := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
      have hgB := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1
      have h' := (Prod.mk.inj heq).1
      have pe := h.proper e heB
      have pg := h.proper g hgB
      rcases h.sep e heB g hgB with h'' | h'' | h''
      · exact h''
      · linarith
      · linarith
  have := Finset.card_filter_add_card_filter_not (s := S) (fun e => e.2 < 1)
  omega

theorem fitLoss_empty (hf : SquareInt f) (l x r : ℝ) :
    fitLoss f l x 0 + fitLoss f x r 0 = fitLoss f l r 0 := by
  simp only [fitLoss, zero_div, sub_zero]
  exact intervalIntegral.integral_add_adjacent_intervals (hf.two l x) (hf.two x r)

/-- Remove knots between empty bins. The loss and all positive bin sizes stay the same. -/
theorem PartitionOn.drop_empty (hf : SquareInt f) (X : Fin n → ℝ) (h : PartitionOn allowed B) :
    ∃ C, PartitionOn allowed C ∧ C.card ≤ 2 * n + 1 ∧ lossOf f X C = lossOf f X B ∧
      occupied X C = occupied X B ∧ ∀ k : ℕ, 1 ≤ k → sizeCount X C k = sizeCount X B k := by
  induction hN : B.card using Nat.strong_induction_on generalizing B with
  | _ N ih =>
    by_cases hc : B.card ≤ 2 * n + 1
    · exact ⟨B, h, hc, rfl, rfl, fun _ _ => rfl⟩
    obtain ⟨l, x, r, he, hg, h₁, h₂⟩ := h.adjacent_empty X (not_le.mp hc)
    have hlx := (h.proper _ he).2.1
    have hxr := (h.proper _ hg).2.1
    have h₃ : sampleMass X l r = 0 := by
      rw [← sampleMass_split X (x := x) hlx.le hxr.le, h₁, h₂, add_zero]
    have hk := h.merge_card he hg
    obtain ⟨C, hC, hcard, hl, ho, hs⟩ := ih _ (by omega) (h.merge he hg) rfl
    refine ⟨C, hC, hcard, hl.trans ?_, ho.trans ?_, fun k hk => (hs k hk).trans ?_⟩
    · have := h.merge_sum he hg fun e => binLossOf f X e.1 e.2
      simp only [binLossOf_eq_fit, h₁, h₂, h₃] at this
      rw [fitLoss_empty hf] at this
      exact add_right_cancel this
    · have := h.merge_sum he hg fun e => if 0 < sampleMass X e.1 e.2 then 1 else 0
      simpa only [occupied, Finset.card_filter, h₁, h₂, h₃, lt_irrefl, ite_false, add_zero]
        using this
    · have := h.merge_sum he hg fun e => if (n : ℝ) * sampleMass X e.1 e.2 = k then 1 else 0
      have hk' : (0 : ℝ) ≠ k := by
        have : (0 : ℝ) < k := by exact_mod_cast hk
        exact this.ne
      simpa only [sizeCount, Finset.card_filter, h₁, h₂, h₃, mul_zero, hk', ite_false, add_zero]
        using this

/-! Listing the knots. -/

theorem PartitionOn.knot_list (h : PartitionOn allowed B) :
    ∃ t : ℕ → ℝ, t 0 = 0 ∧
      ∀ i, (t i < 1 ∧ (t i, t (i + 1)) ∈ B) ∨ (t i = 1 ∧ t (i + 1) = 1) := by
  let K := {x : ℝ // x = 1 ∨ ∃ s, (x, s) ∈ B}
  have hnext : ∀ x : K, ∃ y : K, (x.1 < 1 ∧ (x.1, y.1) ∈ B) ∨ (x.1 = 1 ∧ y.1 = 1) := by
    rintro ⟨x, rfl | ⟨s, hs⟩⟩
    · exact ⟨⟨1, Or.inl rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
    · have hp := h.proper _ hs
      simp only at hp
      have hx : x < 1 := hp.2.1.trans_le hp.2.2
      rcases hp.2.2.eq_or_lt with h' | h'
      · exact ⟨⟨s, Or.inl h'⟩, Or.inl ⟨hx, hs⟩⟩
      · obtain ⟨g, hg, hge⟩ := h.next hs h'
        exact ⟨⟨s, Or.inr ⟨g.2, by rw [show s = g.1 from hge.symm]; exact hg⟩⟩, Or.inl ⟨hx, hs⟩⟩
  choose s hs using hnext
  obtain ⟨e, he, hm⟩ := h.covers 0 (by simp)
  have h0 : e.1 = 0 := le_antisymm hm.1 (h.proper e he).1
  refine ⟨fun i => (s^[i] ⟨0, Or.inr ⟨e.2, by rw [← h0]; exact he⟩⟩).1, rfl, fun i => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact hs _

/-- Bins of a weakly increasing list of knots, without the degenerate ones. -/
def seqBins (t : ℕ → ℝ) (N : ℕ) : Bins :=
  ((Finset.range N).filter fun i => t i < t (i + 1)).image fun i => (t i, t (i + 1))

theorem exists_step {t : ℕ → ℝ} (h0 : t 0 = 0) (h1 : t N = 1) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    ∃ i < N, t i ≤ y ∧ y < t (i + 1) := by
  classical
  have hex : ∃ j, y < t j := ⟨N, h1 ▸ hy.2⟩
  have hs := Nat.find_spec hex
  have hle : Nat.find hex ≤ N := Nat.find_min' hex (h1 ▸ hy.2)
  have hmin := fun j => Nat.find_min hex (m := j)
  generalize Nat.find hex = m at hs hle hmin
  cases m with
  | zero => rw [h0] at hs; exact (hs.not_ge hy.1).elim
  | succ m => exact ⟨m, by omega, not_lt.mp (hmin m (Nat.lt_succ_self m)), hs⟩

theorem seqBins_partition {t : ℕ → ℝ} (hm : Monotone t) (h0 : t 0 = 0) (h1 : t N = 1) :
    FreePartition (seqBins t N) := by
  constructor
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hi, hlt⟩ := Finset.mem_filter.mp hi
    exact ⟨h0 ▸ hm (Nat.zero_le i), hlt, h1 ▸ hm (Finset.mem_range.mp hi)⟩
  · exact fun _ _ => ⟨trivial, trivial⟩
  · intro e he g hg
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
    rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inr (Or.inl (hm h))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hm h))
  · intro y hy
    obtain ⟨i, hi, h₁, h₂⟩ := exists_step h0 h1 hy
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hi, h₁.trans_lt h₂⟩), h₁, h₂⟩

theorem seqBins_sum {t : ℕ → ℝ} (hm : Monotone t) (g : ℝ × ℝ → M) (hg : ∀ x, g (x, x) = 0) :
    ∑ e ∈ seqBins t N, g e = ∑ i ∈ Finset.range N, g (t i, t (i + 1)) := by
  unfold seqBins
  rw [Finset.sum_image, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · rw [le_antisymm (hm (Nat.le_succ i)) (not_lt.mp h), hg]
  · intro i hi j hj heq
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have h₁ := (Prod.mk.inj heq).1
    rcases lt_trichotomy i j with h | h | h
    · linarith [hm (show i + 1 ≤ j from h)]
    · exact h
    · linarith [hm (show j + 1 ≤ i from h)]

/-- Every partition is given by an increasing list of knots that reaches 1 after at most
`B.card` steps. -/
theorem PartitionOn.exists_seq (h : PartitionOn allowed B) (hN : B.card ≤ N) :
    ∃ t : ℕ → ℝ, Monotone t ∧ t 0 = 0 ∧ (∀ i, N ≤ i → t i = 1) ∧ B = seqBins t N := by
  obtain ⟨t, h0, ht⟩ := h.knot_list
  have hm : Monotone t := monotone_nat_of_le_succ fun i => by
    rcases ht i with h' | h'
    · exact (h.proper _ h'.2).2.1.le
    · rw [h'.1, h'.2]
  have hle (i : ℕ) : t i ≤ 1 := by
    rcases ht i with h' | h'
    · exact h'.1.le
    · exact h'.1.le
  have h1 : t N = 1 := by
    by_contra hne
    have hlt : t N < 1 := lt_of_le_of_ne (hle N) hne
    have hmem (i : ℕ) (hi : i ≤ N) : (t i, t (i + 1)) ∈ B :=
      ((ht i).resolve_right fun h' => ((hm hi).trans_lt hlt).ne h'.1).2
    have := Finset.card_le_card_of_injOn (s := Finset.range (N + 1)) (t := B)
      (fun i => (t i, t (i + 1))) (fun i hi => hmem i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (by
        intro i hi j hj heq
        have hi' := (h.proper _ (hmem i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))).2.1
        have hj' := (h.proper _ (hmem j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).2.1
        simp only at hi' hj'
        have h₁ := (Prod.mk.inj heq).1
        rcases lt_trichotomy i j with h | h | h
        · linarith [hm (show i + 1 ≤ j from h)]
        · exact h
        · linarith [hm (show j + 1 ≤ i from h)])
    rw [Finset.card_range] at this
    omega
  refine ⟨t, hm, h0, fun i hi => le_antisymm (hle i) (h1 ▸ hm hi), ?_⟩
  ext e
  constructor
  · intro he
    have hp := h.proper e he
    obtain ⟨i, hi, h₁, h₂⟩ := exists_step h0 h1 ⟨hp.1, hp.2.1.trans_le hp.2.2⟩
    have hB : (t i, t (i + 1)) ∈ B :=
      ((ht i).resolve_right fun h' => by linarith [h'.1, h'.2]).2
    have : e = (t i, t (i + 1)) := by
      rcases h.sep e he _ hB with h' | h' | h'
      · exact h'
      · simp only at h'; linarith
      · simp only at h'; linarith
    rw [this]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hi, h₁.trans_lt h₂⟩)
  · intro he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    have hlt := (Finset.mem_filter.mp hi).2
    exact ((ht i).resolve_right fun h' => by linarith [h'.1, h'.2]).2

/-- Counts attached to a list of knots define marks, provided repeated knots carry
the same count. -/
theorem exists_marks {t c : ℕ → ℝ} (hm : Monotone t)
    (hc : ∀ i, t i = t (i + 1) → c i = c (i + 1))
    (hcount : ∀ i, c i = leftCDF X (t i) ∨ c i = rightCDF X (t i))
    {a b : ℕ} (ha : c a = leftCDF X (t a)) (hb : c b = leftCDF X (t b)) :
    ∃ σ : ℝ → Bool, σ (t a) = false ∧ σ (t b) = false ∧ ∀ i, markedCDF X σ (t i) = c i := by
  classical
  have key (i j : ℕ) (hij : i ≤ j) (h : t i = t j) : c i = c j := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      have h₁ : t i ≤ t j := hm hij
      have h₂ : t j ≤ t (j + 1) := hm (Nat.le_succ j)
      have h₃ : t j = t (j + 1) := by linarith
      rw [ih (by linarith), hc j h₃]
  have key' (i j : ℕ) (h : t i = t j) : c i = c j :=
    (le_total i j).elim (fun hij => key i j hij h) fun hij => (key j i hij h.symm).symm
  let σ : ℝ → Bool := fun x => decide (∃ i, t i = x ∧ c i ≠ leftCDF X x)
  have hf (a : ℕ) (ha : c a = leftCDF X (t a)) : σ (t a) = false := by
    simp only [σ, decide_eq_false_iff_not]
    rintro ⟨i, hi, hne⟩
    exact hne ((key' i a hi).trans ha)
  refine ⟨σ, hf a ha, hf b hb, fun i => ?_⟩
  unfold markedCDF
  by_cases h : c i = leftCDF X (t i)
  · rw [hf i h, h]; rfl
  · have : σ (t i) = true := by simp only [σ, decide_eq_true_eq]; exact ⟨i, rfl, h⟩
    rw [this]
    exact ((hcount i).resolve_left h).symm

end OracleCount
