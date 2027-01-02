module
public import GridCounts.StableRampRise
public import GridCounts.StableSparseSelect
import Mathlib.Tactic

/-! # A shared knot at a rise near a long optimal bin

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
An omitted knot within the returns is close to the chord of a selected
edge. The pool excludes the first edge. In that case the long rival bin
starts near one of its endpoints, at most once per endpoint.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def sparseRise (W : ℝ → ℝ) (D F b A s U Y z : ℝ) (P M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) : Prop :=
  ∃ k : ℕ, i+1 ≤ k ∧ k < i+1+P ∧ D < y (k+1)-y k ∧
    ∃ a c : ℕ, i ≤ a ∧ a < c ∧ c ≤ k ∧
      b ≤ y (a+1)-y a ∧ y c-y (a+1) ≤ b ∧ F ≤ y (c+1)-y c ∧
      y (a+1)-y a + 3*F/4 ≤ y (c+1)-y c ∧
      ∀ l r e f, returnPair W A s x j y m l r e f → e ≤ i → c+1 ≤ f → f-e ≤ M →
        UsesSite x j (y (a+1)) ∧ rampFit W U Y z x j y m e f ∧
        ∃ v < j, |x v-y c| ≤ z ∧ |x (v+1)-y (c+1)| ≤ z ∧
          |edgeSlope W (x v) (x (v+1)) - edgeSlope W (y c) (y (c+1))| ≤ z/2

def sparseRiseBad (W : ℝ → ℝ) (D F b A s U Y z : ℝ) (P M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i => i+1+P ≤ m ∧ ¬sparseRise W D F b A s U Y z P M x j y m i

variable {u r D F b ρ H A s U Y z V T l : ℝ} {W : ℝ → ℝ}
  {x y : ℕ → ℝ} {j m : ℕ}

private def sparseFirst (y : ℕ → ℝ) (m : ℕ) (F ρ p : ℝ) :=
  (range m).filter fun c => F ≤ y (c+1)-y c ∧ |y c-p| ≤ 2*ρ

private theorem sparseFirst_card (hy : Route (latticeSites 0 u) 0 r y m)
    (hsep : 4*ρ < F) (p : ℝ) : (sparseFirst y m F ρ p).card ≤ 1 := by
  have h {a c : ℕ} (ha : a ∈ sparseFirst y m F ρ p) (hc : c ∈ sparseFirst y m F ρ p) :
      ¬ a < c := by
    intro hac
    obtain ⟨_,hwa,ha⟩ := mem_filter.mp ha
    obtain ⟨hc,_,hp⟩ := mem_filter.mp hc
    have hcm := (mem_range.mp hc).le
    have hle := hy.mono.monotoneOn (hac.trans_le hcm) hcm hac
    linarith only [hle,hwa,hsep,(abs_le.mp ha).1,(abs_le.mp hp).2]
  exact card_le_one.mpr fun _ ha _ hc => le_antisymm (not_lt.mp (h hc ha)) (not_lt.mp (h ha hc))

private theorem sparse_contact (hx : Route (latticeSites 0 u) 0 r x j)
    (hy : Route (latticeSites 0 u) 0 r y m) (hu : 0 < u) (hb : 0 < b) (hbρ : b ≤ ρ)
    (hF : V + 2*z < F) (hl : ρ+b+z ≤ l/2) (hU : U ≤ T) {a c v e f : ℕ}
    (ha : e ≤ a+1) (hac : a < c) (hc : c < f) (hf : f ≤ m)
    (ht : y c-y (a+1) ≤ b) (hw : F ≤ y (c+1)-y c)
    (hm : highMatch W b ρ H x j (y (a+1))) (hg : rampFit W U Y z x j y m e f)
    (hv : v < j) (h₁ : |x v-y c| ≤ z) (h₂ : |x (v+1)-y (c+1)| ≤ z)
    (hn : ¬UsesSite x j (y (a+1))) :
    y (a+1) ∈ rimPool hu ρ T W (sparseSel V l (routeEdges x j)) ∨
      c ∈ sparseFirst y m F ρ (x 0) ∪ sparseFirst y m F ρ (x 1) := by
  obtain ⟨n,hj,hp,hq,hnear,_⟩ := hm.resolve_left hn
  have hcm := hc.trans_le hf
  have ham : a+1 ≤ m := hac.trans_le hcm.le
  have hap := hy.mono.monotoneOn ham hcm.le hac
  have hnear' : y (a+1)-x n ≤ ρ ∨ x (n+1)-y (a+1) ≤ ρ :=
    hnear.imp (fun h => h.le.trans hbρ) (fun h => h.le)
  by_cases hzero : x n = 0
  · have he : n = 0 := hx.mono.injOn hj.le (Nat.zero_le _) (hzero.trans hx.left.symm)
    subst n
    right
    rcases hnear' with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hcm,hw,abs_le.mpr (by
        constructor <;> linarith only [hp,hap,h,ht,hb,hbρ])⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hcm,hw,abs_le.mpr (by
        constructor <;> linarith only [hq,hap,h,ht,hb,hbρ])⟩)
  left
  have hsel : (x n,x (n+1)) ∈ sparseSel V l (routeEdges x j) := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨n,mem_Ico.mpr ⟨Nat.zero_le _,hj⟩,rfl⟩,
      (x v,x (v+1)),mem_image.mpr ⟨v,mem_Ico.mpr ⟨Nat.zero_le _,hv⟩,rfl⟩,?_,?_⟩
    · change V < x (v+1)-x v
      linarith only [hF,hw,(abs_le.mp h₁).2,(abs_le.mp h₂).1]
    change |x n-x v| ≤ l/2 ∨ |x (n+1)-x v| ≤ l/2
    rcases hnear' with h|h
    · left
      rw [abs_le]
      constructor <;> linarith only [hp,hap,h,ht,hb,hbρ,hl,(abs_le.mp h₁).1,(abs_le.mp h₁).2]
    · right
      rw [abs_le]
      constructor <;> linarith only [hq,hap,h,ht,hb,hbρ,hl,(abs_le.mp h₁).1,(abs_le.mp h₁).2]
  have hleft := lattice_sep 0 hu _ (hx.mem n hj.le) _ (hy.mem _ ham) hp
  have hright := lattice_sep 0 hu _ (hy.mem _ ham) _ (hx.mem _ hj) hq
  have hheight := hg.1 (y (a+1)) ⟨hy.mono.monotoneOn (ha.trans ham) ham ha,
    hy.mono.monotoneOn ham hf (by omega)⟩
  rw [hx.rampHeight_chord W hj hp.le hq.le,hy.rampHeight_knot W ham,abs_sub_comm] at hheight
  exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hsel,hzero⟩,mem_filter.mpr ⟨mem_filter.mpr
    ⟨(sampleSites_finite _ _ _ hu).mem_toFinset.mpr
      ⟨hy.mem _ ham,by linarith only [hleft],by linarith only [hright]⟩,hnear'⟩,
    hheight.trans hU⟩⟩

theorem sparseRiseBad_le (hx : Route (latticeSites 0 u) 0 r x j)
    (hy : Route (latticeSites 0 u) 0 r y m) (hu : 0 < u) (hb : 0 < b) (hbρ : b ≤ ρ)
    (hF : V + 2*z < F) (hsep : 4*ρ < F) (hl : ρ+b+z ≤ l/2) (hU : U ≤ T) (P M : ℕ) :
    (sparseRiseBad W D F b A s U Y z P M x j y m).card ≤
      (rampRiseBad W D F b ρ H A s U Y z P M x j y m).card +
        (P+1)*((rimPool hu ρ T W (sparseSel V l (routeEdges x j))).card + 2) := by
  let B := rimPool hu ρ T W (sparseSel V l (routeEdges x j))
  let I := (range m).filter fun n => y (n+1) ∈ B
  let J := I ∪ (sparseFirst y m F ρ (x 0) ∪ sparseFirst y m F ρ (x 1))
  have hi : I.card ≤ B.card := by
    refine card_le_card_of_injOn (fun n => y (n+1)) (fun n hn => (mem_filter.mp hn).2) ?_
    intro a ha c hc he
    have h := hy.mono.injOn (mem_range.mp (mem_filter.mp ha).1)
      (mem_range.mp (mem_filter.mp hc).1) he
    exact Nat.succ.inj h
  have hj : J.card ≤ B.card + 2 :=
    (card_union_le _ _).trans (Nat.add_le_add hi ((card_union_le _ _).trans
      (Nat.add_le_add (sparseFirst_card hy hsep _) (sparseFirst_card hy hsep _))))
  let L := fun g : ℕ => J.image fun n => n-g
  refine le_trans (card_le_card (show sparseRiseBad W D F b A s U Y z P M x j y m ⊆
    rampRiseBad W D F b ρ H A s U Y z P M x j y m ∪ (range (P+1)).biUnion L from ?_))
    ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  · intro i hi'
    obtain ⟨hi',hfull,hn⟩ := mem_filter.mp hi'
    by_contra h
    rw [mem_union,not_or] at h
    have hg : rampRise W D F b ρ H A s U Y z P M x j y m i := by
      by_contra h'
      exact h.1 (mem_filter.mpr ⟨hi',hfull,h'⟩)
    obtain ⟨k,hik,hk,hw,a,c,ha,hac,hc,hv,ht,hF',hgap,hm⟩ := hg
    apply hn
    refine ⟨k,hik,hk,hw,a,c,ha,hac,hc,hv,ht,hF',hgap,?_⟩
    intro p q e f hp he hf hM
    obtain ⟨hh,hr,v,hv',h₁,h₂,hs⟩ := hm p q e f hp he hf hM
    refine ⟨?_,hr,v,hv',h₁,h₂,hs⟩
    by_contra hmiss
    apply h.2
    rcases sparse_contact hx hy hu hb hbρ hF hl hU (by omega : e ≤ a+1) hac hf
      hp.2.2.2.1 ht hF' hh hr hv' h₁ h₂ hmiss with h|h
    · have ha' : a ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
      exact mem_biUnion.mpr ⟨a-i,mem_range.mpr (by omega),
        mem_image.mpr ⟨a,mem_union_left _ ha',by omega⟩⟩
    exact mem_biUnion.mpr ⟨c-i,mem_range.mpr (by omega),
      mem_image.mpr ⟨c,mem_union_right _ h,by omega⟩⟩
  · exact card_biUnion_le.trans ((sum_le_sum (fun g (_ : g ∈ range (P+1)) =>
      show (L g).card ≤ B.card + 2 from card_image_le.trans hj)).trans (by simp [B]))

end OracleCount.GridCone
