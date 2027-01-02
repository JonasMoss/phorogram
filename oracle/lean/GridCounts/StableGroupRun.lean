module
public import GridCounts.StableGroup
public import GridCounts.StableGroupInitial
public import GridCounts.StableSlidePairRoom
public import GridCounts.StableSlideEnds
import Mathlib.Tactic

/-! # A nearby optimal knot at a group of rival knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Two time spans matter. The span up to the long bin controls the width
rise across tiny bins. The span between returns controls the optimal
bins that bracket them. A failure of either bound marks the start itself.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def groupControl (W : ℝ → ℝ) (D F b B ρ H s : ℝ) (P M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) : Prop :=
  ∃ k : ℕ, i+1 ≤ k ∧ k < i+1+P ∧ D < y (k+1)-y k ∧
    ∃ a c : ℕ, i ≤ a ∧ a < c ∧ c ≤ k ∧
      b ≤ y (a+1)-y a ∧ y c-y (a+1) ≤ B ∧ F ≤ y (c+1)-y c ∧
      y (a+1)-y a + 3*F/4 ≤ y (c+1)-y c ∧
      ∀ u v e f, returnPair W H s x j y m u v e f → e ≤ a → c+1 ≤ f → f-e ≤ M →
        ∃ n ≤ j, x n ∈ Set.Ioo (y (a+1)-b) (y (a+1)+ρ)

def groupFailures (W : ℝ → ℝ) (D F b B ρ H s : ℝ) (P M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i => i+1+P ≤ m ∧ ¬groupControl W D F b B ρ H s P M x j y m i

variable {S : Set ℝ} {r D F b B ρ H s Z C : ℝ} {W : ℝ → ℝ}
  {x y : ℕ → ℝ} {j m P M Q i : ℕ}

/-- Either the full span fits, or only one intervening tiny bin is possible. -/
def groupFits (Q : ℕ) (b B : ℝ) (y : ℕ → ℝ) (m : ℕ) : Prop :=
  Q*b ≤ B ∨ (b ≤ B ∧ ∀ i, i+2 ≤ m → b ≤ y (i+1)-y i ∨ b ≤ y (i+2)-y (i+1))

theorem Route.rise_fits (hy : Route S 0 r y m) (hD : 0 < D) (hF : 0 < F)
    (hb : 0 < b) (hB : groupFits Q b B y m) (hZ : 4*F*Z ≤ D^2)
    {k : ℕ} (hik : i < k) (hk : k < m)
    (hi : b ≤ y (i+1)-y i) (hsmall : y (i+1)-y i ≤ D/2) (hw : D < y (k+1)-y k)
    (hcount : k-i ≤ Q) (hspan : y (k+1)-y i ≤ Z) :
    ∃ a c : ℕ, i ≤ a ∧ a < c ∧ c ≤ k ∧ b ≤ y (a+1)-y a ∧ y c-y (a+1) ≤ B ∧
      F ≤ y (c+1)-y c ∧ y (a+1)-y a + 3*F/4 ≤ y (c+1)-y c := by
  rcases hB with h|⟨h,hgap⟩
  · have he := hy.pair_rise (L:=4*B) hD hF hb (by linarith only [h]) hZ hik hk hi hsmall hw
      hcount hspan
    rwa [show 4*B/4 = B by ring] at he
  obtain ⟨a,c,ha,hac,hc,ha',ht,hf,hg⟩ :=
    hy.width_rise_over_tiny hD hF hb hik hk hi hsmall hw
      ((mul_le_mul_of_nonneg_left hspan (by positivity)).trans hZ)
  refine ⟨a,c,ha,hac,hc,ha',?_,hf,hg⟩
  by_cases hl : a+2 < c
  · exact ((hgap (a+1) (by omega)).elim
      (ht (a+1) (by omega) (by omega)).not_ge (ht (a+2) (by omega) hl).not_ge).elim
  rcases (show c = a+1 ∨ c = a+2 by omega) with rfl|rfl
  · simpa using hb.le.trans h
  exact (ht (a+1) (by omega) (by omega)).le.trans h

private theorem groupControl_of_good (hx : Route S 0 r x j) (hb : BestPath S (fee W id 0) x j)
    (hy : Route S 0 r y m) (hs : 0 < s) (hD : 0 < D) (hF : 0 < F)
    (hb' : 0 < b) (hP : 0 < P) (hQ : P+1 ≤ Q) (hM : M ≤ Q)
    (hB : groupFits Q b B y m) (hZ : 4*F*Z ≤ D^2) (hC : Z+4*H/s ≤ C*F)
    (hi : i+1+P ≤ m) (hi' : i ∉ initialBad b D y m) (ht : i ∉ shortRuns D P y m)
    (hw : i ∉ wideStarts Z Q y m)
    (hg : ∀ a : ℕ, i ≤ a → a ≤ i+P → a ∉ groupAlt W F b B ρ C H s M x j y m) :
    groupControl W D F b B ρ H s P M x j y m i := by
  have h₀ : b ≤ y (i+1)-y i ∧ y (i+1)-y i ≤ D/2 := by
    by_contra h
    exact hi' (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,h⟩)
  have hex : ∃ k : ℕ, i+1 ≤ k ∧ k < i+1+P ∧ D < y (k+1)-y k := by
    by_contra! h
    exact ht (mem_filter.mpr ⟨mem_range.mpr (by omega),hi,h⟩)
  obtain ⟨k,hik,hk,hlong⟩ := hex
  have hz : y (k+1)-y i ≤ Z := by
    by_contra! h
    exact hw (mem_filter.mpr ⟨mem_range.mpr (by omega),i,k+1,by omega,by omega,
      by omega,by omega,by omega,h⟩)
  obtain ⟨a,c,ha,hac,hc,hwidth,hspan,hout,hgap⟩ :=
    hy.rise_fits hD hF hb' hB hZ hik (by omega) h₀.1 h₀.2 hlong (by omega) hz
  refine ⟨k,hik,hk,hlong,a,c,ha,hac,hc,hwidth,hspan,hout,hgap,?_⟩
  intro u v e f hp he hf hm
  by_contra! hclear
  have htime : y f-y e ≤ Z := by
    by_contra! h
    exact hw (mem_filter.mpr ⟨mem_range.mpr (by omega),e,f,hp.2.2.1,by omega,
      by omega,hp.2.2.2.1,hm.trans hM,h⟩)
  have hends := (hp.width_le hs hx hb hy).trans ((add_le_add_left htime _).trans hC)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
  exact hg a ha (by omega) (mem_filter.mpr ⟨mem_range.mpr (by omega),l,by omega,by omega,
    hwidth,hspan,hgap,hout,hclear,u,v,e,f,hp,he,hf,hm,hends⟩)

theorem groupFailures_count (hx : Route S 0 r x j) (hb : BestPath S (fee W id 0) x j)
    (hy : Route S 0 r y m) (hs : 0 < s) (hD : 0 < D) (hF : 0 < F)
    (hb' : 0 < b) (hP : 0 < P) (hQ : P+1 ≤ Q) (hM : M ≤ Q)
    (hB : groupFits Q b B y m) (hZ : 4*F*Z ≤ D^2) (hC : Z+4*H/s ≤ C*F) :
    (groupFailures W D F b B ρ H s P M x j y m).card ≤
      (initialBad b D y m).card + (shortRuns D P y m).card + (wideStarts Z Q y m).card +
        (P+1)*(groupAlt W F b B ρ C H s M x j y m).card := by
  let V := groupAlt W F b B ρ C H s M x j y m
  let A (l : ℕ) := V.image fun a => a-l
  have h : groupFailures W D F b B ρ H s P M x j y m ⊆
      initialBad b D y m ∪ shortRuns D P y m ∪ wideStarts Z Q y m ∪ (range (P+1)).biUnion A := by
    intro i hi
    obtain ⟨_,hi,hn⟩ := mem_filter.mp hi
    by_contra hc
    simp only [mem_union,not_or] at hc
    apply hn
    refine groupControl_of_good hx hb hy hs hD hF hb' hP hQ hM hB hZ hC hi
      hc.1.1.1 hc.1.1.2 hc.1.2 ?_
    intro a ha ha' h
    exact hc.2 (mem_biUnion.mpr ⟨a-i,mem_range.mpr (by omega),mem_image.mpr ⟨a,h,by omega⟩⟩)
  refine (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  · exact card_biUnion_le.trans ((sum_le_sum (fun l (_ : l ∈ range (P+1)) =>
      show (A l).card ≤ V.card from card_image_le)).trans (by simp [V]))

end OracleCount.GridCone
