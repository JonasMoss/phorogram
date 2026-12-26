module

public import GridMiddle.Interior

/-! A simultaneous bound for short runs and for single bins of arbitrary
length. The latter can be charged once to the block of their left knot. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

variable {n G Q D k p : ℕ} {X : Fin n → ℝ} {B : Bins} {L R A H C tol : ℝ}

def runBudget (C : ℝ) (n G Q D k p : ℕ) (H : ℝ) :=
  2*(p*hitBudget C n G (min G D) (4*H)) + (k+1)*(2*Q)

/-- The two end intervals use affine occupation, the interior uses swings. -/
theorem run_visits (fit : GridMinimizer X G B) (hn : 0 < n) (hg : 0 < G)
    (hx : ∀ t, X t ∈ Ioo (0:ℝ) 1) (hh : 1 ≤ H) (force : ForcesSwing X G Q k H)
    (lines : LinesBounded X G p (4*H) C)
    (hl : 0 ≤ L) (hr : R ≤ 1) (kl : IsKnot B L) (kr : IsKnot B R) (gr : OnGrid G R)
    (ha : 0 < A) (hmesh : 2*((n:ℝ)/G) ≤ A^2/(16*n)) (hd : A^2/(16*n) ≤ H)
    (hD : 2*A*G/n ≤ D)
    (height : ∀ z ∈ Ico L R, histogram X B z ∈ Icc (0:ℝ) 2)
    {width v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ A/n/128)
    (variation : ∀ x ∈ Ico L R, ∀ y ∈ Ico L R, |histogram X B x - histogram X B y| ≤ v)
    (cost : n*(v+tol+width)*(Q/(G:ℝ)) ≤ H) (flat : n*v*width ≤ H)
    (S : Finset ℕ) (span : ∀ i ∈ S, ∀ j ∈ S, (j:ℝ)/G-(i:ℝ)/G ≤ width)
    (sites : ∀ i ∈ S, (i:ℝ)/G ∈ Ico L R ∧ |drift X B ((i:ℝ)/G)| ≤ H ∧
      |histogram X B ((i:ℝ)/G) - density ((i:ℝ)/G)| ≤ tol) :
    S.card ≤ runBudget C n G Q D k p H := by
  let U := S.filter fun i : ℕ => (i:ℝ)/G-L < A/n
  let V := S.filter fun i : ℕ => R-(i:ℝ)/G < A/n
  let W := S.filter fun i : ℕ => L ≤ (i:ℝ)/G-A/n ∧ (i:ℝ)/G+A/n ≤ R
  have osc := fun x hx y hy => (variation x hx y hy).trans hv'
  have hsub : S ⊆ U ∪ V ∪ W := by
    intro i hi
    by_cases h : (i:ℝ)/G-L < A/n
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩))
    by_cases h' : R-(i:ℝ)/G < A/n
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h'⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,by linarith,by linarith⟩)
  have subsite (s : Finset ℕ) (hs : s ⊆ S) (i) (hi : i ∈ s) :=
    And.intro (sites i (hs hi)).1 (sites i (hs hi)).2.1
  have ha' : 0 < A/n := by positivity
  unfold runBudget
  rw [two_mul]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      (run_occupation fit hn hg hh lines hr ha hd osc height U (subsite U (Finset.filter_subset _ _)) ?_ hD)
      (run_occupation fit hn hg hh lines hr ha hd osc height V (subsite V (Finset.filter_subset _ _)) ?_ hD)))
    (interior_visits fit hn hg hx hh force hl hr kl kr gr ha hmesh hd osc height hv variation
      cost flat W ?_ ?_)))
  · intro i hi j hj
    rw [mul_div_assoc]
    linarith [(sites i (Finset.mem_filter.mp hi).1).1.1,(Finset.mem_filter.mp hj).2]
  · intro i hi j hj
    rw [mul_div_assoc]
    linarith [(sites j (Finset.mem_filter.mp hj).1).1.2,(Finset.mem_filter.mp hi).2]
  · exact fun i hi j hj => span i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
  · intro i hi
    obtain ⟨hi,h1,h2⟩ := Finset.mem_filter.mp hi
    exact ⟨h1,h2,(sites i hi).2⟩

/-- The width of a bin need not be controlled. Its selected sites have
diameter at most twice the height tolerance, by linearity of the target. -/
theorem bin_visits (fit : GridMinimizer X G B) (hn : 0 < n) (hg : 0 < G)
    (hx : ∀ t, X t ∈ Ioo (0:ℝ) 1) (hh : 1 ≤ H) (force : ForcesSwing X G Q k H)
    (lines : LinesBounded X G p (4*H) C) (he : (L,R) ∈ B)
    (ha : 0 < A) (hmesh : 2*((n:ℝ)/G) ≤ A^2/(16*n)) (hd : A^2/(16*n) ≤ H)
    (hD : 2*A*G/n ≤ D) (ht : tol ≤ 1/2) (cost : n*(3*tol)*(Q/(G:ℝ)) ≤ H)
    (S : Finset ℕ) (sites : ∀ i ∈ S, (i:ℝ)/G ∈ Ico L R ∧ |drift X B ((i:ℝ)/G)| ≤ H ∧
      |histogram X B ((i:ℝ)/G) - density ((i:ℝ)/G)| ≤ tol) :
    S.card ≤ runBudget C n G Q D k p H := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨t,hts⟩ := hne
  obtain ⟨hl,hlr,hr⟩ := fit.valid.proper _ he
  change L < R at hlr
  have const (x) (h : x ∈ Ico L R) : histogram X B x = sampleHeight X L R :=
    fit.valid.histogram_eq X he h
  have cut (i) (hi : i ∈ S) : |sampleHeight X L R - (1/2+(i:ℝ)/G)| ≤ tol := by
    rw [← const _ (sites i hi).1]
    exact (sites i hi).2.2
  refine run_visits (width := 2*tol) (v := 0) fit hn hg hx hh force lines hl hr ?_ ?_
    (fit.valid.knots _ he).2 ha hmesh hd hD ?_ le_rfl (by positivity) ?_ ?_
    (by simpa using (show 0 ≤ H by linarith)) S ?_ sites
  · intro e hm hx
    have hs := fit.valid.sep _ hm _ he
    simp only at hs
    rcases hs with rfl|hs|hs
    · exact (lt_irrefl _ hx).elim
    · exact hs
    · linarith
  · intro e hm hx
    have hs := fit.valid.sep _ hm _ he
    simp only at hs
    rcases hs with rfl|hs|hs
    · exact le_rfl
    · exact hs.trans hlr.le
    · linarith
  · intro z hz
    rw [const z hz]
    have h0 := (sites t hts).1
    change 0 ≤ L at hl
    change R ≤ 1 at hr
    constructor <;> linarith [(abs_le.mp (cut t hts)).1,(abs_le.mp (cut t hts)).2,h0.1,h0.2]
  · intro x h1 y h2
    simp [const x h1,const y h2]
  · rwa [show 0+tol+2*tol = 3*tol by ring]
  · intro i hi j hj
    linarith [(abs_le.mp (cut i hi)).2,(abs_le.mp (cut j hj)).1]

end OracleCount.GridMiddle
