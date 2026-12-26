module

public import PseudoRegular.RareCharge
public import PseudoRegular.RareRound
public import PseudoRegular.RareSize
public import PseudoRegular.RareBox
import Mathlib.Tactic

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

/-- Charge each occupied box at the point just after its start window. -/
theorem charge_scale : ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) (m : ℕ), 0 < δ → 1 ≤ m*δ →
    ∀ x : ℝ, 0 < x → x ≤ 1 →
    ∃ F : Charge m (C*(m*δ)*x), ∀ g i w d, 0 < w → 0 < d → i+6*d*w ≤ m →
      RareGroup g δ i w d → x^10 ≤ (↑(d*w):ℝ)*δ → (↑(d*w):ℝ)*δ ≤ 1024*x^10 →
      F.val g i + 1 ≤ F.val g (i+6*d*w) := by
  obtain ⟨C,hC,hbox⟩ := box_cover
  refine ⟨2050*C,by positivity,fun δ m hd hm x hx hx1 => ?_⟩
  let L := ⌈x^42/δ⌉₊
  have hl : 0 < L := Nat.ceil_pos.mpr (by positivity)
  let A := m/L+1
  let B := ⌊1024*x^10/(L*δ)⌋₊ + 1
  let S := Finset.range A ×ˢ Finset.range B
  obtain ⟨hs,hb⟩ := rare_size hd hm hx hx1 (show L = ⌈x^42/δ⌉₊ from rfl)
  have aux (p : ℕ × ℕ) : ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧ gaussLaw.real E ≤ C*x^75 ∧
      ∀ g i w d, 0 < w → 0 < d → RareGroup g δ i w d →
        x^10 ≤ (↑(d*w):ℝ)*δ → (↑(d*w):ℝ)*δ ≤ 1024*x^10 →
        p = (i/L,d*w/L) → g ∈ E := by
    by_cases ok : 0 < p.2*L ∧ (↑(L-1):ℝ) ≤ 2*↑(p.2*L)*x^32
    · obtain ⟨E,he,hp,hg⟩ := hbox x hx hx1 (p.1*L) (p.2*L) (L-1) ok.1 ok.2
      refine ⟨E,he,hp,fun g i w d hw hd' hr hlo hhi h => ?_⟩
      subst p
      exact hg g i (d*w) (Nat.div_mul_le_self _ _)
        (by dsimp; have := Nat.lt_div_mul_add (a := i) hl; omega)
        (Nat.div_mul_le_self _ _) (by dsimp; have := Nat.lt_div_mul_add (a := d*w) hl; omega)
        (rare_round hd hx hx1 hw hd' hr hlo hhi L rfl).2.2
    · refine ⟨∅,MeasurableSet.empty,by rw [measureReal_empty]; positivity,?_⟩
      intro g i w d hw hd' hr hlo hhi h
      subst p
      obtain ⟨h1,h2,_⟩ := rare_round hd hx hx1 hw hd' hr hlo hhi L rfl
      exact (ok ⟨h1,h2⟩).elim
  choose E he hp hg using aux
  let F (p : ℕ × ℕ) : Charge m (C*x^75) :=
    Charge.atPoint m (p.1*L+L) (E p) (he p) (hp p)
  have hcost : (∑ _p ∈ S, C*x^75) ≤ 2050*C*(m*δ)*x := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_product,Finset.card_range,Finset.card_range]
    push_cast
    change (A:ℝ)*B*(C*x^75) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hs hC]
  refine ⟨(Charge.sum m S (f := fun _ => C*x^75) F).weaken hcost,?_⟩
  intro g i w d hw hd' hj hr hlo hhi
  have hmem : (i/L,d*w/L) ∈ S := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),
      Finset.mem_range.mpr (hb _ hhi)⟩
  refine Charge.step (f := fun _ => C*x^75) F hmem (Nat.le_add_right _ _) ?_
  have hg' := hg (i/L,d*w/L) g i w d hw hd' hr hlo hhi rfl
  have h1 := Nat.lt_div_mul_add (a := i) hl
  have h2 : L ≤ d*w := by
    have hh := (rare_round hd hx hx1 hw hd' hr hlo hhi L rfl).1
    exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right hh)).trans (Nat.div_mul_le_self _ _)
  have h3 : i/L*L+L ≤ i+6*d*w := by
    rw [mul_assoc]
    have := Nat.div_mul_le_self i L
    omega
  simp [F,Charge.atPoint,not_le.mpr h1,h3,indicator_of_mem hg']

end OracleCount.PseudoRegular
