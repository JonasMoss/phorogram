import Mathlib.Tactic

/-! The half-amplitude switch on equal-width grids. Input x is the finest
density vector (population or empirical), h its bin averages. Multiplying
all sums by the common width gives integrated loss. -/
namespace LinearStudy.Half
noncomputable section
open Finset

variable {ι : Type*} [DecidableEq ι]

def energy (s : Finset ι) (h : ι → ℝ) := ∑ i ∈ s, (h i - 1)^2

def loss (s : Finset ι) (t : ℝ) (x h : ι → ℝ) :=
  ∑ i ∈ s, (h i - (1 + t * (x i - 1)))^2

/-- Any grouping into disjoint bins, with constant heights preserving mass. -/
def Grouped (s : Finset ι) (x h : ι → ℝ) : Prop :=
  ∃ bins : Finset (Finset ι), bins.biUnion id = s ∧
    (↑bins : Set (Finset ι)).PairwiseDisjoint id ∧
    ∀ b ∈ bins, ∃ c : ℝ, (∀ i ∈ b, h i = c) ∧ (∑ i ∈ b, x i) = b.card * c

variable {s : Finset ι} {x h : ι → ℝ}

theorem identity (hg : Grouped s x h) (t : ℝ) :
    loss s t x h = t^2 * energy s x + (1-2*t) * energy s h := by
  obtain ⟨bins,rfl,hd,hb⟩ := hg
  unfold loss energy
  rw [sum_biUnion hd, sum_biUnion hd, sum_biUnion hd, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b hbin => ?_
  obtain ⟨c,hc,hm⟩ := hb b hbin
  have hz : (∑ i ∈ b, (x i-c)) = 0 := by
    rw [sum_sub_distrib,hm,sum_const,nsmul_eq_mul,sub_self]
  dsimp only [id]
  conv_rhs => rw [← add_zero (_ + _), ← mul_zero (2*t*(1-c)), ← hz]
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [hc i hi]
  ring

theorem threshold (hg : Grouped s x h) (t : ℝ) :
    (loss s t x h - loss s t x (fun _ => 1) = (1-2*t) * energy s h) ∧
    (loss s t x h - loss s t x x = (2*t-1) * loss s 1 x h) := by
  have flat : loss s t x (fun _ => 1) = t^2 * energy s x := by
    unfold loss energy
    rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  have fine : loss s t x x = (1-t)^2 * energy s x := by
    unfold loss energy
    rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  rw [identity hg,flat,fine,identity hg 1]
  constructor <;> ring

/-- Comparisons with the one-bin and finest-grid fits. The one-bin height
is 1 for normalized data. At exactly half amplitude every grouping ties. -/
theorem switch (hg : Grouped s x h) (t : ℝ) :
    (t ≤ 1/2 → loss s t x (fun _ => 1) ≤ loss s t x h) ∧
    (1/2 ≤ t → loss s t x x ≤ loss s t x h) ∧
    loss s (1/2) x h = loss s (1/2) x x := by
  refine ⟨fun ht => sub_nonneg.mp ?_, fun ht => sub_nonneg.mp ?_, sub_eq_zero.mp ?_⟩
  · rw [(threshold hg t).1]
    exact mul_nonneg (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
  · rw [(threshold hg t).2]
    exact mul_nonneg (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
  · rw [(threshold hg (1/2)).2]
    ring

end
end LinearStudy.Half

#print axioms LinearStudy.Half.identity
#print axioms LinearStudy.Half.threshold
#print axioms LinearStudy.Half.switch
