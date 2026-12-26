module
public import RegularSecond.Parity.Diagonal

/-! # The full window contains both parities outside the exceptional set -/

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Parity
open LineSpline

variable {Ω : Set ℝ} {f v : ℝ → ℝ} {n : ℕ}

def inside (v : ℝ → ℝ) (n m : ℕ) : Prop :=
  |(m:ℝ)-lineCount v n| ≤ lineCount v n ^ (3/4 + 1/100 : ℝ)

private theorem find_pair {M R : ℝ} (S : Finset ℕ) (hm : 0 < M)
    (hr : 2 * (S.card:ℝ) + 4 ≤ R) :
    ∃ e o : ℕ, |(e:ℝ)-M| ≤ R ∧ |(o:ℝ)-M| ≤ R ∧ e ∉ S ∧ o ∉ S ∧ Even e ∧ Odd o := by
  let a (j : ℕ) := 2*(⌈M/2⌉₊ + j)
  have hp : ∃ i ∈ Finset.range (S.card+1), a i ∉ S ∧ a i+1 ∉ S := by
    by_contra! h
    let g (i : ℕ) := if a i ∈ S then a i else a i + 1
    have inj : Function.Injective g := by
      intro i j he
      unfold g a at he
      split_ifs at he <;> omega
    have sub : (Finset.range (S.card+1)).image g ⊆ S := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      unfold g
      split
      · assumption
      · exact h i hi (by assumption)
    have := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj,Finset.card_range] at this
    omega
  obtain ⟨i,hi,h₁,h₂⟩ := hp
  have hi' : (i:ℝ) ≤ S.card := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have ha : (a i:ℝ) = 2*((⌈M/2⌉₊:ℝ) + i) := by simp [a]
  have hlow := Nat.le_ceil (M/2)
  have hhigh := Nat.ceil_lt_add_one (show 0 ≤ M/2 by positivity)
  refine ⟨a i,a i+1,?_,?_,h₁,h₂,even_two_mul _,⟨_,rfl⟩⟩
  · rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
  · push_cast
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]

theorem window (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) :
    ∀ᶠ n : ℕ in atTop, (∀ m, inside v n m → near v n m) ∧
    ∀ S : Finset ℕ, (S.card:ℝ) ≤ lineCount v n ^ (51/100:ℝ) →
    ∃ e o : ℕ, inside v n e ∧ inside v n o ∧ e ∉ S ∧ o ∉ S ∧ Even e ∧ Odd o := by
  have ht := hf.count_tendsto hΩ
  filter_upwards [ht.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (show (0:ℝ) < 1 - (3/4 + 1/100) by norm_num)).comp ht).eventually_ge_atTop 100,
    ((tendsto_rpow_atTop (show (0:ℝ) < (3/4 + 1/100) - 51/100 by norm_num)).comp ht).eventually_ge_atTop 6]
    with n hm ha hb
  have hm0 := lt_of_lt_of_le zero_lt_one hm
  simp only [Function.comp,rpow_sub hm0,rpow_one] at ha hb
  rw [le_div_iff₀ (by positivity)] at ha hb
  refine ⟨fun m h => le_trans h (by linarith),fun S hs => find_pair S hm0 ?_⟩
  linarith [one_le_rpow hm (by norm_num : (0:ℝ) ≤ 51/100)]

end OracleCount.RegularSecond.Parity
