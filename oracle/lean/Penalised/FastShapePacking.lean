module
public import Penalised.FastShapePairRate
public import Penalised.FastShapeReplace
import Mathlib.Tactic

/-! Group the bins wholly inside each selected tile into consecutive
pairs with at most one unmatched bin. All tiles share a single bound
on the excess. The tile selection is arbitrary and may use the sample. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapePacking
open MeasureTheory Set ShapePairRate ShapeReplace

variable {Q : Measure ℝ} {n : ℕ} {X : Fin n → ℝ} {D E : Bins}
  {w u T R a b x y : ℝ}

/-- Even if the tile endpoints are not knots, its complete bins form
one patch, which can be merged to a single admissible bin. -/
theorem patch (hd : Valid w D) (hne : (insideBins D a b).Nonempty) :
    ∃ l r, a ≤ l ∧ r ≤ b ∧ l < r ∧ w ≤ r-l ∧ Piece l r (insideBins D a b) := by
  obtain ⟨e,he,hmin⟩ := Finset.exists_min_image (insideBins D a b) Prod.fst hne
  obtain ⟨f,hf,hmax⟩ := Finset.exists_max_image (insideBins D a b) Prod.snd hne
  obtain ⟨he',ha,_⟩ := Finset.mem_filter.mp he
  obtain ⟨hf',_,hb⟩ := Finset.mem_filter.mp hf
  have h₁ := hd.1.proper _ he'
  have h₂ := hd.1.proper _ hf'
  have hl : IsKnot D e.1 := by
    intro z hz hlt
    rcases hd.1.sep z hz e he' with rfl|h|h
    · exact hlt.false.elim
    · exact h
    · linarith
  have hr : IsKnot D f.2 := by
    intro z hz hlt
    rcases hd.1.sep z hz f hf' with rfl|h|h
    · exact le_rfl
    · exact h.trans h₂.2.1.le
    · exact (hlt.not_ge h).elim
  have eq : insideBins D a b = insideBins D e.1 f.2 := by
    ext z
    constructor
    · intro hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,hmin z hz,hmax z hz⟩
    · intro hz
      obtain ⟨hd',hl',hr'⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hd',ha.trans hl',hr'.trans hb⟩
  refine ⟨e.1,f.2,ha,hb,h₁.2.1.trans_le (hmax e he),
    (hd.2 _ he').trans (sub_le_sub (hmax e he) le_rfl),?_⟩
  rw [eq]
  exact hd.1.inside_patch h₁.1 h₂.2.2 hl hr

private theorem peel (h : Piece a b E) (hne : E.Nonempty) :
    ∃ t, (a,t) ∈ E ∧ a < t ∧ Piece t b (E.erase (a,t)) := by
  obtain ⟨e,he⟩ := hne
  obtain ⟨ha,hlt,hb⟩ := h.proper _ he
  obtain ⟨⟨v,t⟩,ht,hv⟩ := h.covers a ⟨le_rfl,ha.trans_lt (hlt.trans_le hb)⟩
  have heq : v = a := le_antisymm hv.1 (h.proper _ ht).1
  subst v
  have hat : a < t := hv.2
  refine ⟨t,ht,hat,?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩
  · intro f hf
    obtain ⟨hne',hf'⟩ := Finset.mem_erase.mp hf
    obtain ⟨hf₁,hf₂,hf₃⟩ := h.proper f hf'
    refine ⟨?_,hf₂,hf₃⟩
    exact ((h.sep f hf' _ ht).resolve_left hne').resolve_left
      (hf₁.trans_lt hf₂).not_ge
  · exact fun e he f hf => h.sep _ (Finset.mem_of_mem_erase he) _ (Finset.mem_of_mem_erase hf)
  intro v hv
  obtain ⟨f,hf,hv'⟩ := h.covers v ⟨hat.le.trans hv.1,hv.2⟩
  refine ⟨f,Finset.mem_erase.mpr ⟨?_,hf⟩,hv'⟩
  rintro rfl
  exact hv'.2.not_ge hv.1

def square (Q : Measure ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) :=
  score Q (Ico e.1 e.2) X ^ 2

private def debit (Q : Measure ℝ) (X : Fin n → ℝ) (T : ℝ) (e : ℝ × ℝ) :=
  square Q X e - T/2 - max (square Q X e - T) 0

private theorem group (hd : Valid w D) (ht : 0 ≤ T) (h : Piece a b E)
    (hsub : E ⊆ D) (hw : b-a ≤ u) (Q : Measure ℝ) (X : Fin n → ℝ) :
    ∃ S : Finset Cuts, separated S ∧
      (∀ e ∈ S, short w u e ∧ a ≤ e.1 ∧ e.1 < e.2.2 ∧ e.2.2 ≤ b) ∧
      (∑ e ∈ E, debit Q X T e) ≤ T/2 + ∑ e ∈ S, pairExcess Q T e X := by
  induction E using Finset.strongInductionOn generalizing a with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl|hne
    · exact ⟨∅,by simp [separated],by simp,by simp; positivity⟩
    obtain ⟨t,hl,hlt,h₁⟩ := peel h hne
    rw [← Finset.add_sum_erase _ _ hl]
    rcases (E.erase (a,t)).eq_empty_or_nonempty with hnil|hne'
    · refine ⟨∅,by simp [separated],by simp,?_⟩
      rw [hnil,Finset.sum_empty,Finset.sum_empty]
      unfold debit
      linarith only [le_max_left (square Q X (a,t)-T) 0]
    obtain ⟨r,hr,htr,h₂⟩ := peel h₁ hne'
    have hlt' := hlt.trans htr
    have hrb : r ≤ b := (h₁.proper _ hr).2.2
    have hss := (Finset.erase_ssubset hr).trans (Finset.erase_ssubset hl)
    obtain ⟨S,hsep,hmem,hs⟩ := ih _ hss h₂ (hss.subset.trans hsub) (by linarith)
    have hnew : (a,t,r) ∉ S := fun he => hlt'.not_ge (hmem _ he).2.1
    have hdis (e) (he : e ∈ S) : Disjoint (Ico a r) (Ico e.1 e.2.2) :=
      Set.disjoint_left.mpr fun _ hx hy => hx.2.not_ge ((hmem _ he).2.1.trans hy.1)
    refine ⟨insert (a,t,r) S,?_,?_,?_⟩
    · intro e he f hf hne''
      simp only [Finset.mem_coe,Finset.mem_insert] at he hf
      rcases he with rfl|he <;> rcases hf with rfl|hf
      · exact (hne'' rfl).elim
      · exact hdis _ hf
      · exact (hdis _ he).symm
      · exact hsep he hf hne''
    · intro e he
      rcases Finset.mem_insert.mp he with rfl|he
      · have hleft := hsub hl
        have hright := hsub (Finset.mem_of_mem_erase hr)
        exact ⟨⟨(hd.1.proper _ hleft).1,(hd.1.proper _ hright).2.2,
          hd.2 _ hleft,show t-a ≤ u by linarith,hd.2 _ hright,show r-t ≤ u by linarith⟩,
          le_rfl,hlt',hrb⟩
      exact ⟨(hmem _ he).1,hlt'.le.trans (hmem _ he).2.1,(hmem _ he).2.2⟩
    rw [← Finset.add_sum_erase _ _ hr,Finset.sum_insert hnew]
    have hp : square Q X (a,t) + square Q X (t,r) - T ≤ pairExcess Q T (a,t,r) X :=
      le_max_left _ _
    unfold debit at *
    linarith only [hs,hp,le_max_right (square Q X (a,t)-T) 0,
      le_max_right (square Q X (t,r)-T) 0]


private theorem one_tile (hd : Valid w D) (ht : 0 ≤ T) (hw : b-a ≤ u)
    (Q : Measure ℝ) (X : Fin n → ℝ) :
    ∃ S : Finset Cuts, separated S ∧
      (∀ e ∈ S, short w u e ∧ a ≤ e.1 ∧ e.1 < e.2.2 ∧ e.2.2 ≤ b) ∧
      (∑ e ∈ insideBins D a b, debit Q X T e) ≤ T/2 + ∑ e ∈ S, pairExcess Q T e X := by
  rcases (insideBins D a b).eq_empty_or_nonempty with he|hne
  · exact ⟨∅,by simp [separated],by simp,by rw [he]; simp; positivity⟩
  obtain ⟨l,r,hl,hr,_,_,hp⟩ := patch hd hne
  obtain ⟨S,hs,hm,he⟩ := group hd ht hp (Finset.filter_subset _ _) (by linarith : r-l ≤ u) Q X
  exact ⟨S,hs,fun e h => ⟨(hm e h).1,hl.trans (hm e h).2.1,(hm e h).2.2.1,
    (hm e h).2.2.2.trans hr⟩,he⟩

variable {ι : Type*} {s : Finset ι} {p q : ι → ℝ}

def complete (D : Bins) (s : Finset ι) (p q : ι → ℝ) : Bins :=
  s.biUnion fun i => insideBins D (p i) (q i)

theorem inside_disjoint (hd : Valid w D)
    (hs : (s : Set ι).PairwiseDisjoint (fun i => Ico (p i) (q i))) :
    (s : Set ι).PairwiseDisjoint (fun i => insideBins D (p i) (q i)) := by
  intro i hi j hj hij
  refine Finset.disjoint_left.mpr fun e he hf => ?_
  obtain ⟨he',ha,hb⟩ := Finset.mem_filter.mp he
  obtain ⟨_,hc,hf'⟩ := Finset.mem_filter.mp hf
  have hlt := (hd.1.proper _ he').2.1
  exact Set.disjoint_left.mp (hs hi hj hij) ⟨ha,hlt.trans_le hb⟩ ⟨hc,hlt.trans_le hf'⟩

theorem sum_complete (hd : Valid w D)
    (hs : (s : Set ι).PairwiseDisjoint (fun i => Ico (p i) (q i))) (F : ℝ × ℝ → ℝ) :
    (∑ e ∈ complete D s p q, F e) = ∑ i ∈ s, ∑ e ∈ insideBins D (p i) (q i), F e :=
  Finset.sum_biUnion (inside_disjoint hd hs)

theorem card_complete (hd : Valid w D)
    (hs : (s : Set ι).PairwiseDisjoint (fun i => Ico (p i) (q i))) :
    (complete D s p q).card = ∑ i ∈ s, (insideBins D (p i) (q i)).card :=
  Finset.card_biUnion (inside_disjoint hd hs)

theorem complete_sub (D : Bins) (s : Finset ι) (p q : ι → ℝ) : complete D s p q ⊆ D := by
  intro e he
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
  exact (Finset.mem_filter.mp hi).1

theorem complete_width (hu : ∀ i ∈ s, q i - p i ≤ u) {e : ℝ × ℝ}
    (he : e ∈ complete D s p q) : e.2-e.1 ≤ u := by
  obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp he
  exact (sub_le_sub hr hl).trans (hu i hi)

private theorem groups (hd : Valid w D) (ht : 0 ≤ T)
    (hs : (s : Set ι).PairwiseDisjoint (fun i => Ico (p i) (q i)))
    (hu : ∀ i ∈ s, q i - p i ≤ u) (Q : Measure ℝ) (X : Fin n → ℝ) :
    ∃ S : Finset Cuts, separated S ∧ (∀ e ∈ S, short w u e) ∧
      (∑ e ∈ complete D s p q, debit Q X T e) ≤
        s.card * (T/2) + ∑ e ∈ S, pairExcess Q T e X := by
  classical
  choose! P hP hmem hsum using fun i hi => one_tile hd ht (hu i hi) Q X
  have hsub (i) (hi : i ∈ s) (e) (he : e ∈ P i) :
      Ico e.1 e.2.2 ⊆ Ico (p i) (q i) :=
    Ico_subset_Ico (hmem i hi e he).2.1 (hmem i hi e he).2.2.2
  have hdis : (s : Set ι).PairwiseDisjoint P := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun e he hf => ?_
    have hh : e.1 ∈ Ico e.1 e.2.2 := ⟨le_rfl,(hmem i hi e he).2.2.1⟩
    exact Set.disjoint_left.mp (hs hi hj hij) (hsub i hi e he hh) (hsub j hj e hf hh)
  refine ⟨s.biUnion P,?_,?_,?_⟩
  · intro e he f hf hne
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨j,hj,hf⟩ := Finset.mem_biUnion.mp hf
    by_cases h : i = j
    · subst j
      exact hP i hi he hf hne
    exact (hs hi hj h).mono (hsub i hi e he) (hsub j hj f hf)
  · intro e he
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
    exact (hmem i hi e he).1
  rw [sum_complete hd hs, Finset.sum_biUnion hdis]
  simpa only [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hsum

/-- The threshold pays for one pair per two bins plus at most half
a threshold per tile. The entire collection pays the excess only once. -/
theorem complete_noise (hd : Valid w D) (ht : 0 ≤ T) (hp : Packing Q w u T X R)
    (hs : (s : Set ι).PairwiseDisjoint (fun i => Ico (p i) (q i)))
    (hu : ∀ i ∈ s, q i - p i ≤ u) :
    (∑ e ∈ complete D s p q, square Q X e) ≤
      ((complete D s p q).card + (s.card : ℝ))*T/2 + R := by
  obtain ⟨S,hsep,hshort,hg⟩ := groups hd ht hs hu Q X
  have hsub := complete_sub D s p q
  have he := hp S (complete D s p q) hshort hsep (fun e h =>
    ⟨(hd.1.proper _ (hsub h)).1,(hd.1.proper _ (hsub h)).2.2,hd.2 _ (hsub h),complete_width hu h⟩)
    (fun _ he _ hf hne => hd.1.disjoint (hsub he) (hsub hf) hne)
  simp only [debit,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hg
  unfold square at *
  linarith only [hg,he]

theorem tile_noise (hd : Valid w D) (ht : 0 ≤ T) (hp : Packing Q w u T X R)
    (hs : (s : Set ι).PairwiseDisjoint (fun i => Ico (p i) (q i)))
    (hu : ∀ i ∈ s, q i - p i ≤ u) :
    (∑ i ∈ s, ∑ e ∈ insideBins D (p i) (q i), score Q (Ico e.1 e.2) X ^ 2) ≤
      ((∑ i ∈ s, ((insideBins D (p i) (q i)).card : ℝ)) + s.card)*T/2 + R := by
  have h := complete_noise hd ht hp hs hu
  rw [sum_complete hd hs,card_complete hd hs,Nat.cast_sum] at h
  exact h


/-- Closed intersection, including bins that merely touch an endpoint.
A bin meeting several tiles is counted only once. -/
def meeting (D : Bins) (s : Finset ι) (p q : ι → ℝ) : Bins :=
  D.filter (fun e => ∃ i ∈ s, e.1 ≤ q i ∧ p i ≤ e.2)

def edges (D : Bins) (s : Finset ι) (p q : ι → ℝ) : Bins :=
  meeting D s p q \ complete D s p q

private def crossing (D : Bins) (a b : ℝ) :=
  D.filter (fun e => e.1 < a ∧ a ≤ e.2) ∪ D.filter (fun e => e.1 ≤ b ∧ b < e.2)

private theorem crossing_card (hd : Valid w D) (a b : ℝ) : (crossing D a b).card ≤ 2 := by
  unfold crossing
  refine (Finset.card_union_le ..).trans
    (Nat.add_le_add (show _ ≤ 1 from ?_) (show _ ≤ 1 from ?_))
  · refine Finset.card_le_one.mpr fun e he f hf => ?_
    obtain ⟨he',he₁,he₂⟩ := Finset.mem_filter.mp he
    obtain ⟨hf',hf₁,hf₂⟩ := Finset.mem_filter.mp hf
    exact (hd.1.sep e he' f hf').resolve_right (by rintro (h|h) <;> linarith)
  · refine Finset.card_le_one.mpr fun e he f hf => ?_
    obtain ⟨he',he₁,he₂⟩ := Finset.mem_filter.mp he
    obtain ⟨hf',hf₁,hf₂⟩ := Finset.mem_filter.mp hf
    exact (hd.1.sep e he' f hf').resolve_right (by rintro (h|h) <;> linarith)

theorem edges_card (hd : Valid w D) (s : Finset ι) (p q : ι → ℝ) :
    (edges D s p q).card ≤ 2*s.card := by
  have he : edges D s p q ⊆ s.biUnion (fun i => crossing D (p i) (q i)) := by
    intro e he
    obtain ⟨hm,hc⟩ := Finset.mem_sdiff.mp he
    obtain ⟨he',i,hi,hq,hp⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_biUnion.mpr ⟨i,hi,?_⟩
    rcases lt_or_ge e.1 (p i) with hl|hl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he',hl,hp⟩)
    have hr : q i < e.2 := lt_of_not_ge fun h => hc (Finset.mem_biUnion.mpr
      ⟨i,hi,Finset.mem_filter.mpr ⟨he',hl,h⟩⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he',hq,hr⟩)
  rw [Nat.mul_comm]
  exact (Finset.card_le_card he).trans
    (Finset.card_biUnion_le_card_mul _ _ 2 fun i _ => crossing_card hd _ _)

theorem meeting_card (hd : Valid w D) (s : Finset ι) (p q : ι → ℝ) :
    (meeting D s p q).card ≤ (complete D s p q).card + 2*s.card := by
  have he : meeting D s p q ⊆ complete D s p q ∪ edges D s p q := by
    intro e he
    by_cases hc : e ∈ complete D s p q
    · exact Finset.mem_union_left _ hc
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he,hc⟩)
  exact (Finset.card_le_card he).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left (edges_card hd s p q) _))

variable {v : ℝ}

/-- Each additional edge short can be charged as a single, using the
same excess bound as all complete bins. -/
theorem extra_noise (hd : Valid w D) (ht : 0 ≤ T) (hp : Packing Q w u T X R)
    (hs : (s : Set ι).PairwiseDisjoint (fun i => Ico (p i) (q i)))
    (hu : ∀ i ∈ s, q i - p i ≤ u)
    (hE : E ⊆ D) (hdis : Disjoint (complete D s p q) E) (hw : ∀ e ∈ E, e.2-e.1 ≤ u) :
    (∑ e ∈ complete D s p q ∪ E, square Q X e) ≤
      ((complete D s p q).card + (s.card : ℝ))*T/2 + E.card*T + R := by
  obtain ⟨S,hsep,hshort,hg⟩ := groups hd ht hs hu Q X
  let I := complete D s p q ∪ E
  have hsub : I ⊆ D := Finset.union_subset (complete_sub ..) hE
  have hw' (e) (he : e ∈ I) : e.2-e.1 ≤ u :=
    (Finset.mem_union.mp he).elim (fun h => complete_width hu h) (hw e)
  have he := hp S I hshort hsep (fun e h =>
    ⟨(hd.1.proper _ (hsub h)).1,(hd.1.proper _ (hsub h)).2.2,hd.2 _ (hsub h),hw' e h⟩)
    (fun _ he _ hf hne => hd.1.disjoint (hsub he) (hsub hf) hne)
  have he' := Finset.sum_le_sum (s := E)
    (fun e _ => le_max_left (square Q X e - T) 0)
  simp only [debit,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hg he'
  rw [Finset.sum_union hdis]
  unfold I at he
  rw [Finset.sum_union hdis] at he
  unfold square at *
  linarith only [hg,he,he']

theorem edges_noise (hd : Valid w D) (ht : 0 ≤ T) (hp : Packing Q w u T X R)
    (hv : v ≤ u) (s : Finset ι) (p q : ι → ℝ) :
    (∑ e ∈ shorts (edges D s p q) v, square Q X e) ≤ 2*s.card*T + R := by
  let I := shorts (edges D s p q) v
  have hsub : I ⊆ D := by
    intro e he
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).1
  have he := hp ∅ I (by simp) (by simp [separated]) (fun e h =>
    ⟨(hd.1.proper _ (hsub h)).1,(hd.1.proper _ (hsub h)).2.2,hd.2 _ (hsub h),
      (Finset.mem_filter.mp h).2.trans hv⟩)
    (fun _ he _ hf hne => hd.1.disjoint (hsub he) (hsub hf) hne)
  have he' := Finset.sum_le_sum (s := I) (fun e _ => le_max_left (square Q X e - T) 0)
  have hc : (I.card:ℝ) ≤ 2 * (s.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card (show I ⊆ edges D s p q from Finset.filter_subset _ _)).trans
      (edges_card hd s p q)
  rw [Finset.sum_empty,zero_add] at he
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at he'
  change (∑ e ∈ I, square Q X e) ≤ _
  unfold square at *
  linarith only [he,he',mul_le_mul_of_nonneg_right hc ht]

theorem shorts_noise (hd : Valid w D) (ht : 0 ≤ T) (hp : Packing Q w u T X R)
    (hs : (s : Set ι).PairwiseDisjoint (fun i => Ico (p i) (q i)))
    (hu : ∀ i ∈ s, q i - p i ≤ u) (hv : v ≤ u) :
    (∑ e ∈ shorts (meeting D s p q) v, square Q X e) ≤
      ((complete D s p q).card + (s.card : ℝ))*T/2 + 2*s.card*T + R := by
  let E := shorts (edges D s p q) v
  have he : E ⊆ edges D s p q := Finset.filter_subset _ _
  have hsub : E ⊆ D := fun _ h => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (he h)).1).1
  have hdis : Disjoint (complete D s p q) E :=
    Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp (he h')).2 h
  have hs' : shorts (meeting D s p q) v ⊆ complete D s p q ∪ E := by
    intro e hh
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hh
    by_cases hc : e ∈ complete D s p q
    · exact Finset.mem_union_left _ hc
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h₁,hc⟩,h₂⟩)
  have hc : (E.card:ℝ) ≤ 2 * (s.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card he).trans (edges_card hd s p q)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs' (fun e _ _ => sq_nonneg _)).trans ?_
  refine (extra_noise hd ht hp hs hu hsub hdis
    (fun _ h => (Finset.mem_filter.mp h).2.trans hv)).trans ?_
  gcongr

end OracleCount.Penalised.Extreme.Fast.ShapePacking
