module

public import PseudoRegular.MergeSlope
import Mathlib.Tactic

/-! # Stabilizing a bin-priced competitor by adjacent merges -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open AlmostSure

variable {B : Bins} {s L : ℝ} {e f : ℝ × ℝ} {W : ℝ → ℝ}

def mergePairBins (B : Bins) (e f : ℝ × ℝ) : Bins :=
  insert (e.1,f.2) ((B.erase e).erase f)

private theorem mergePair_sep (hb : PartOn 0 L B) (he : e ∈ B) (hf : f ∈ B)
    (hef : e.2 = f.1) {g : ℝ × ℝ} (hg : g ∈ (B.erase e).erase f) :
    g.2 ≤ e.1 ∨ f.2 ≤ g.1 := by
  simp only [Finset.mem_erase] at hg
  obtain ⟨hgf,hge,hg⟩ := hg
  rcases (hb.sep g hg e he).resolve_left hge with h|h
  · exact Or.inl h
  rcases (hb.sep g hg f hf).resolve_left hgf with h'|h'
  · exact ((hb.proper _ hg).2.1.not_ge (h'.trans (hef ▸ h))).elim
  exact Or.inr h'

theorem mergePairBins_part (hb : PartOn 0 L B) (he : e ∈ B) (hf : f ∈ B)
    (hef : e.2 = f.1) : PartOn 0 L (mergePairBins B e f) := by
  have h1 := hb.proper _ he
  have h2 := hb.proper _ hf
  have old {g} (hg : g ∈ (B.erase e).erase f) : g ∈ B :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg)
  constructor
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact ⟨h1.1,by simp only; linarith,h2.2.2⟩
    exact hb.proper _ (old hg)
  · intro g hg k hk
    rcases Finset.mem_insert.mp hg with rfl|hg <;> rcases Finset.mem_insert.mp hk with rfl|hk
    · exact Or.inl rfl
    · exact Or.inr (mergePair_sep hb he hf hef hk).symm
    · exact Or.inr (mergePair_sep hb he hf hef hg)
    exact hb.sep _ (old hg) _ (old hk)
  intro t ht
  obtain ⟨g,hg,hl,hr⟩ := hb.covers t ht
  by_cases h : g = e
  · subst g
    exact ⟨_,Finset.mem_insert_self _ _,hl,hr.trans (hef.trans_lt h2.2.1)⟩
  by_cases h' : g = f
  · subst g
    exact ⟨_,Finset.mem_insert_self _ _,h1.2.1.le.trans (hef.le.trans hl),hr⟩
  exact ⟨g,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h',Finset.mem_erase.mpr ⟨h,hg⟩⟩),hl,hr⟩

/-- The finite-horizon Brownian objective, for bin or run pricing. -/
def pathPay (r : Bool) (s : ℝ) (W : ℝ → ℝ) (B : Bins) :=
  (∑ e ∈ B, pathCost 1 1 1 W e) + s * thinCount r B

def pathBest (r : Bool) (s : ℝ) (W : ℝ → ℝ) (L : ℝ) :=
  ⨅ B : {B // PartOn 0 L B}, pathPay r s W B

def pathNoise (W : ℝ → ℝ) (B : Bins) :=
  ∑ e ∈ B, (W e.2-W e.1)^2/(e.2-e.1)

theorem pathPay_eq (r : Bool) (s : ℝ) (W : ℝ → ℝ) (B : Bins) :
    pathPay r s W B = pathNoise W B + thinCubes B + s * thinCount r B := by
  simp only [pathPay,pathCost,one_pow,one_mul,mul_one,Finset.sum_add_distrib,pathNoise,thinCubes]
  ring

theorem pathPay_zero (r : Bool) (W : ℝ → ℝ) (B : Bins) :
    pathPay r 0 W B = pathNoise W B + thinCubes B := by
  simp [pathPay_eq]

theorem pathPay_nonneg (r : Bool) (hs : 0 ≤ s) (W : ℝ → ℝ) (hb : PartOn 0 L B) :
    0 ≤ pathPay r s W B := by
  refine add_nonneg (Finset.sum_nonneg fun e he => ?_) (by positivity)
  have hp := sub_pos.mpr (hb.proper e he).2.1
  unfold pathCost
  positivity

theorem pathBest_le (r : Bool) (hs : 0 ≤ s) (W : ℝ → ℝ) (hb : PartOn 0 L B) :
    pathBest r s W L ≤ pathPay r s W B :=
  ciInf_le (f := fun b : {B // PartOn 0 L B} => pathPay r s W b)
    ⟨0,by rintro _ ⟨b,rfl⟩; exact pathPay_nonneg r hs W b.2⟩ ⟨B,hb⟩

theorem pathPart_nonempty (hL : 0 ≤ L) : Nonempty {B // PartOn 0 L B} := by
  rcases hL.eq_or_lt with rfl|hl
  · exact ⟨_,PartOn.empty _⟩
  exact ⟨_,PartOn.single hl⟩

theorem pathBest_approx (r : Bool) (s : ℝ) (W : ℝ → ℝ) (hL : 0 ≤ L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B, PartOn 0 L B ∧ pathPay r s W B < pathBest r s W L + ε := by
  have := pathPart_nonempty hL
  obtain ⟨B,hB⟩ := exists_lt_of_ciInf_lt (show pathBest r s W L < pathBest r s W L + ε from
    lt_add_of_pos_right _ hε)
  exact ⟨_,B.2,hB⟩

private theorem mergePair_pay (hb : PartOn 0 L B) (he : e ∈ B) (hf : f ∈ B)
    (hef : e.2 = f.1)
    (h : pathCost 1 1 1 W (e.1,f.2) < pathCost 1 1 1 W e + pathCost 1 1 1 W f + s) :
    (mergePairBins B e f).card < B.card ∧
      pathPay false s W (mergePairBins B e f) < pathPay false s W B := by
  have hne : f ≠ e := by
    rintro rfl
    exact (hb.proper _ hf).2.1.ne hef.symm
  have hf' : f ∈ B.erase e := Finset.mem_erase.mpr ⟨hne,hf⟩
  have hm : (e.1,f.2) ∉ (B.erase e).erase f := by
    intro h'
    have h1 : e.1 < f.2 := (hb.proper _ he).2.1.trans (hef.trans_lt (hb.proper _ hf).2.1)
    exact (mergePair_sep hb he hf hef h').elim h1.not_ge h1.not_ge
  have h1 := Finset.card_erase_add_one he
  have h2 := Finset.card_erase_add_one hf'
  have h3 : (mergePairBins B e f).card + 1 = B.card := by
    rw [mergePairBins,Finset.card_insert_of_notMem hm]
    omega
  refine ⟨by omega,?_⟩
  simp only [pathPay,thinCount,Bool.false_eq_true,ite_false]
  rw [← h3,Nat.cast_add,Nat.cast_one,mergePairBins,Finset.sum_insert hm]
  linarith [Finset.add_sum_erase B (pathCost 1 1 1 W) he,
    Finset.add_sum_erase (B.erase e) (pathCost 1 1 1 W) hf']

/-- A stabilizing sequence of adjacent merges terminates because each
strict improvement removes a bin. -/
theorem mergeStable_exists (s : ℝ) (W : ℝ → ℝ) (hb : PartOn 0 L B) :
    ∃ D, PartOn 0 L D ∧ MergeStable s W D ∧ pathPay false s W D ≤ pathPay false s W B := by
  induction hn : B.card using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    by_cases hm : MergeStable s W B
    · exact ⟨B,hb,hm,le_rfl⟩
    unfold MergeStable at hm
    push Not at hm
    obtain ⟨e,he,f,hf,hef,hpay⟩ := hm
    obtain ⟨hl,hh⟩ := mergePair_pay hb he hf hef hpay
    obtain ⟨D,hd,hs,hD⟩ := ih _ (hl.trans_eq hn) (mergePairBins_part hb he hf hef) rfl
    exact ⟨D,hd,hs,hD.trans hh.le⟩

theorem mergeStable_approx (s : ℝ) (W : ℝ → ℝ) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, PartOn 0 L B ∧ MergeStable s W B ∧ pathPay false s W B < pathBest false s W L + ε := by
  obtain ⟨B,hb,hpay⟩ := pathBest_approx false s W hL hε
  obtain ⟨D,hd,hm,hD⟩ := mergeStable_exists s W hb
  exact ⟨D,hd,hm,hD.trans_lt hpay⟩

end OracleCount.PseudoRegular
