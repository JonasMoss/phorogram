module
public import H1Counts.Density
public import H1Counts.Local
public import Count.Replacement
import Mathlib.Tactic

/-! Replace the bins of a partition inside given windows. A bin that crosses the end of a window is
cut there. The loss outside the windows grows by at most the noise of the new pieces. -/
open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.ManyFits
variable {f : ℝ → ℝ} {n K : ℕ} {X : Fin n → ℝ} {B P : Bins} {allowed : ℝ → Prop} {a b x l r z : ℝ}

/-- The noise part of the loss of a bin. -/
def nz (f : ℝ → ℝ) (X : Fin n → ℝ) (l r : ℝ) : ℝ := massErr f X l r^2/(r-l)

theorem nz_nonneg (h : l ≤ r) : 0 ≤ nz f X l r := div_nonneg (sq_nonneg _) (sub_nonneg.mpr h)

/-- Cut the bin that contains x in its interior. -/
def cutAt (B : Bins) (x : ℝ) : Bins :=
  if h : ∃ e ∈ B, e.1 < x ∧ x < e.2 then splitBin B h.choose.1 x h.choose.2 else B

/-- The bound z covers the noise of all admissible bins that begin or end at x. -/
def EndNoise (f : ℝ → ℝ) (X : Fin n → ℝ) (allowed : ℝ → Prop) (x z : ℝ) : Prop :=
  0 ≤ z ∧ (∀ l, allowed l → 0 ≤ l → l < x → nz f X l x ≤ z) ∧
    ∀ r, allowed r → x < r → r ≤ 1 → nz f X x r ≤ z

theorem bin_cut (hf : Continuous f) (h1 : l < x) (h2 : x < r) :
    binLossOf f X l x+binLossOf f X x r ≤ binLossOf f X l r+nz f X l x+nz f X x r := by
  have e1 := loss_centered (X := X) hf h1 (sampleHeight X l r)
  have e2 := loss_centered (X := X) hf h2 (sampleHeight X l r)
  have hc : Continuous fun t => (f t-sampleHeight X l r)^2 := by fun_prop
  have e3 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable l x (μ := volume)) (hc.intervalIntegrable x r)
  have p1 : 0 ≤ (prim f x-prim f l-sampleHeight X l r*(x-l))^2/(x-l) :=
    div_nonneg (sq_nonneg _) (by linarith)
  have p2 : 0 ≤ (prim f r-prim f x-sampleHeight X l r*(r-x))^2/(r-x) :=
    div_nonneg (sq_nonneg _) (by linarith)
  unfold nz
  unfold binLossOf at e1 e2 ⊢
  linarith

theorem loss_union (hB : ∀ e ∈ B, e.1 ≤ e.2) (_hP : ∀ e ∈ P, e.1 ≤ e.2) :
    lossOf f X (B ∪ P) ≤ lossOf f X B+lossOf f X P := by
  unfold lossOf
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun e he =>
    binLossOf_nonneg (hB e (Finset.mem_inter.mp he).1))

theorem cut_spec (hf : Continuous f) (h : PartitionOn allowed B) (hx : allowed x)
    (hz : EndNoise f X allowed x z) :
    PartitionOn allowed (cutAt B x) ∧ IsKnot (cutAt B x) x ∧
      (∀ y, IsKnot B y → IsKnot (cutAt B x) y) ∧
      lossOf f X (cutAt B x) ≤ lossOf f X B+2*z ∧
      ∀ e ∈ B, ¬(e.1 < x ∧ x < e.2) → e ∈ cutAt B x := by
  unfold cutAt
  split
  · next hc =>
    obtain ⟨he,h1,h2⟩ := hc.choose_spec
    generalize hc.choose = e at he h1 h2 ⊢
    obtain ⟨l,r⟩ := e
    simp only at h1 h2 ⊢
    have hp := h.split he h1 h2 hx
    obtain ⟨g0,-,g1⟩ := h.proper _ he
    refine ⟨hp,?_,?_,?_,?_⟩
    · intro e' he' hlt
      by_contra! hgt
      rcases hp.sep (l,x) (by simp [splitBin]) e' he' with g|g|g
      · rw [← g] at hgt; exact lt_irrefl _ hgt
      · exact absurd (g.trans_lt hlt) (lt_irrefl _)
      · simp only at g; linarith
    · intro y hy e' he' hlt
      simp only [splitBin,Finset.mem_insert,Finset.mem_erase] at he'
      rcases he' with g|g|g
      · rw [g] at hlt ⊢; have := hy _ he hlt; simp only at this ⊢; linarith
      · rw [g] at hlt ⊢; exact (hy (l,r) he (h1.trans hlt) : r ≤ y)
      · exact hy _ g.2 hlt
    · have b1 := bin_cut (X := X) hf h1 h2
      have b2 := hz.2.1 l (h.knots _ he).1 g0 h1
      have b3 := hz.2.2 r (h.knots _ he).2 h2 g1
      have e1 : lossOf f X (B.erase (l,r))+binLossOf f X l r = lossOf f X B :=
        Finset.sum_erase_add _ _ he
      have e2 : splitBin B l x r = ({(l,x)} ∪ {(x,r)}) ∪ B.erase (l,r) := by
        ext; simp [splitBin]
      have g2 : ∀ e ∈ ({(l,x)} ∪ {(x,r)} : Bins), e.1 ≤ e.2 := by
        intro e he
        simp only [Finset.mem_union,Finset.mem_singleton] at he
        rcases he with g|g <;> rw [g]
        exacts [h1.le,h2.le]
      have g3 : ∀ e ∈ B.erase (l,r), e.1 ≤ e.2 := fun e he =>
        (h.proper e (Finset.mem_of_mem_erase he)).2.1.le
      rw [e2]
      refine (loss_union g2 g3).trans ?_
      have := loss_union (f := f) (X := X) (B := {(l,x)}) (P := {(x,r)}) (by simpa using h1.le)
        (by simpa using h2.le)
      simp only [lossOf,Finset.sum_singleton] at this b1 e1 ⊢
      linarith
    · intro e' he' hn
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_,he'⟩))
      rintro rfl
      exact hn ⟨h1,h2⟩
  · next hc =>
    push Not at hc
    exact ⟨h,fun e he hlt => hc e he hlt,fun _ h => h,by linarith [hz.1],fun _ h _ => h⟩

/-- New bins P on [a,b], old bins outside. -/
def blendOne (B : Bins) (a b : ℝ) (P : Bins) : Bins :=
  insideBins (cutAt (cutAt B a) b) 0 a ∪ P ∪ insideBins (cutAt (cutAt B a) b) b 1

theorem blend_spec (hf : Continuous f) (h : PartitionOn allowed B) (ha : allowed a)
    (hb : allowed b) (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1) (hP : Patch allowed a b P)
    (hza : EndNoise f X allowed a z) (hzb : EndNoise f X allowed b z) :
    PartitionOn allowed (blendOne B a b P) ∧ P ⊆ blendOne B a b P ∧
      lossOf f X (blendOne B a b P) ≤ lossOf f X B+4*z+lossOf f X P ∧
      ∀ e ∈ B, e.2 ≤ a → e ∈ blendOne B a b P := by
  obtain ⟨p1,k1,-,l1,s1⟩ := cut_spec hf h ha hza
  obtain ⟨p2,k2,kk,l2,s2⟩ := cut_spec hf p1 hb hzb
  have k3 := kk a k1
  set C := cutAt (cutAt B a) b with hC
  have i0 : IsKnot C 0 := fun e he ht => (ht.not_ge (p2.proper _ he).1).elim
  have i1 : IsKnot C 1 := fun e he _ => (p2.proper _ he).2.2
  have hL := p2.inside_patch le_rfl (hab.le.trans h1) i0 k3
  have hR := p2.inside_patch (h0.trans hab.le) le_rfl k2 i1
  have hN := (hL.append hP h0 hab.le).append hR (h0.trans hab.le) h1
  refine ⟨⟨hN.proper,hN.knots,hN.sep,hN.covers⟩,?_,?_,?_⟩
  · exact fun e he => Finset.mem_union_left _ (Finset.mem_union_right _ he)
  · have q1 : ∀ e ∈ insideBins C 0 a, e.1 ≤ e.2 := fun e he => (hL.proper e he).2.1.le
    have q2 : ∀ e ∈ P, e.1 ≤ e.2 := fun e he => (hP.proper e he).2.1.le
    have q3 : ∀ e ∈ insideBins C b 1, e.1 ≤ e.2 := fun e he => (hR.proper e he).2.1.le
    have q4 : ∀ e ∈ insideBins C 0 a ∪ P, e.1 ≤ e.2 := fun e he =>
      (Finset.mem_union.mp he).elim (q1 e) (q2 e)
    have t1 := loss_union (f := f) (X := X) q4 q3
    have t2 := loss_union (f := f) (X := X) q1 q2
    have t3 : lossOf f X (insideBins C 0 a)+lossOf f X (insideBins C b 1) ≤ lossOf f X C := by
      unfold lossOf
      rw [← Finset.sum_union]
      · refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          fun e he _ => binLossOf_nonneg (p2.proper e he).2.1.le
      · refine Finset.disjoint_left.mpr fun e he he' => ?_
        have := hL.proper e he
        have := hR.proper e he'
        linarith
    change lossOf f X (insideBins C 0 a ∪ P ∪ insideBins C b 1) ≤ _
    linarith
  · intro e he hle
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨s2 e (s1 e he fun g => ?_) fun g => ?_,(h.proper e he).1,hle⟩))
    · linarith [g.2]
    · linarith [g.2]

/-- The windows one after another. -/
def blend (B : Bins) (a b : ℕ → ℝ) (P : ℕ → Bins) : ℕ → Bins
  | 0 => B
  | k+1 => blendOne (blend B a b P k) (a k) (b k) (P k)

theorem blend_all {a b : ℕ → ℝ} {P : ℕ → Bins} (hf : Continuous f) (h : PartitionOn allowed B)
    (hw : ∀ i < K, allowed (a i) ∧ allowed (b i) ∧ 0 ≤ a i ∧ a i < b i ∧ b i ≤ 1)
    (hs : ∀ i j, i < j → j < K → b i ≤ a j) (hP : ∀ i < K, Patch allowed (a i) (b i) (P i))
    {z : ℕ → ℝ} (hz : ∀ i < K, EndNoise f X allowed (a i) (z i) ∧ EndNoise f X allowed (b i) (z i)) :
    PartitionOn allowed (blend B a b P K) ∧ (∀ i < K, P i ⊆ blend B a b P K) ∧
      lossOf f X (blend B a b P K) ≤
        lossOf f X B+∑ i ∈ Finset.range K, (4*z i+lossOf f X (P i)) := by
  induction K with
  | zero => exact ⟨h,fun i hi => absurd hi (Nat.not_lt_zero i),by simp [blend]⟩
  | succ K ih =>
    obtain ⟨h1,h2,h3⟩ := ih (fun i hi => hw i (by omega)) (fun i j hij hj => hs i j hij (by omega))
      (fun i hi => hP i (by omega)) (fun i hi => hz i (by omega))
    obtain ⟨w1,w2,w3,w4,w5⟩ := hw K (by omega)
    obtain ⟨g1,g2,g3,g4⟩ := blend_spec (X := X) hf h1 w1 w2 w3 w4 w5 (hP K (by omega))
      (hz K (by omega)).1 (hz K (by omega)).2
    refine ⟨g1,fun i hi e he => ?_,?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · exact g4 e (h2 i hi he) (((hP i (by omega)).proper e he).2.2.trans (hs i K hi (by omega)))
      · exact g2 he
    · rw [Finset.sum_range_succ]
      change lossOf f X (blendOne (blend B a b P K) (a K) (b K) (P K)) ≤ _
      linarith

end OracleCount.ManyFits
