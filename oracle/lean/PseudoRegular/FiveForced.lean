module

public import PseudoRegular.FiveVisit
import Mathlib.Tactic

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Z : Set ℝ} {B : Bins} {a : ℝ} {S : Finset ℕ}

private theorem five_forbidden (h : FivePattern false a Z) {x : ℝ} (hx : x ∈ Z)
    (hf : x ∈ Icc (a+1) (a+3) ∨ x ∈ Icc (a+19) (a+21)) : False := by
  have ht : x ∈ Icc a (a+28) := by
    rcases hf with ⟨hl,hr⟩|⟨hl,hr⟩ <;> constructor <;> linarith
  obtain ⟨i,hi⟩ := h.2 x hx ht
  have he : fiveCenter false i ≤ 18 ∨ fiveCenter false i = 24 := by
    fin_cases i <;> norm_num [fiveCenter]
  obtain ⟨h1,h2⟩ := abs_le.mp hi
  rcases hf with ⟨hl,hr⟩|⟨hl,hr⟩
  · linarith [(fiveCenter_mem false i).1]
  · rcases he with he|he <;> linarith

/-- Extending the long crossing by its own width in either direction
lands in a forbidden gap. Thus it is a singleton run. -/
theorem FivePattern.singleton (h : FivePattern false a Z) (hb : ThinNear true Z B) :
    ∃ e ∈ singleBins B, a+7 ≤ e.1 ∧ e.1 ≤ a+9 := by
  obtain ⟨⟨x,y⟩,he,hx,hy⟩ := h.cross hb 1 2 (by norm_num [fiveCenter]) (by norm_num [fiveCenter])
  change |x - (a+8)| ≤ 0.001 at hx
  change |y - (a+14)| ≤ 0.001 at hy
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  obtain ⟨h3,h4⟩ := abs_le.mp hy
  refine ⟨(x,y),mem_singleBins.mpr ⟨he,fun hp => ?_,fun hn => ?_⟩,
    by dsimp; linarith,by dsimp; linarith⟩
  · apply five_forbidden h (hb.knots _ hp).2.1
    left
    simp only [prev,mem_Icc]
    constructor <;> linarith
  · apply five_forbidden h (hb.knots _ hn).2.2
    right
    simp only [mem_Icc]
    constructor <;> linarith

theorem five_block_inj {i j : ℕ} {t : ℝ}
    (hi : t ∈ Ioo ((28:ℝ)*i) (28*i+28)) (hj : t ∈ Ioo ((28:ℝ)*j) (28*j+28)) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [hi.2,hj.1]
  · exact h
  · have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [hj.2,hi.1]

theorem five_singletons (h : ∀ i ∈ S, FivePattern false (28*i) Z)
    (hb : ThinNear true Z B) : S.card ≤ (singleBins B).card := by
  choose! e he hl hr using fun i hi => (h i hi).singleton hb
  have hm (i) (hi : i ∈ S) : (e i).1 ∈ Ioo ((28:ℝ)*i) (28*i+28) :=
    ⟨by linarith [hl i hi],by linarith [hr i hi]⟩
  apply Finset.card_le_card_of_injOn e he
  intro i hi j hj heq
  apply five_block_inj (hm i hi)
  rw [heq]
  exact hm j hj

/-- Each forced singleton contributes half a charge above the half-price
bound, even if the infimum over run partitions is unattained. -/
theorem five_forced_cost (hc : IsCompact Z) (hz : NoFour Z)
    (h : ∀ i ∈ S, FivePattern false (28*i) Z) :
    thinCost false 1 Z / 2 + S.card / 2 ≤ thinCost true 1 Z := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨B,hb,hε'⟩ := thinNear_exists hc true hε
  have hcount : (B.card : ℝ) + S.card ≤ 2 * runs B := by
    exact_mod_cast (Nat.add_le_add_left (five_singletons h hb) B.card).trans_eq
      (hz.runs_eq hb.knots).symm
  have h1 := thinRaw_le (r := false) (s := 1) zero_le_one hb.toThinCover
  have h0 := thinRaw_le (r := false) (s := 0) le_rfl hb.toThinCover
  simp only [thinCount, Bool.false_eq_true,ite_false,ite_true,one_mul,zero_mul,add_zero]
    at hε' h1 h0
  unfold thinCost
  linarith

end OracleCount.PseudoRegular
