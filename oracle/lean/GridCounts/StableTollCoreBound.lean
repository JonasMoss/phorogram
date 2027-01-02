module
public import GridCounts.StableTollCore
import Mathlib.Tactic

/-! # The total boundary error over all lengths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The two endpoint caps each contribute at most the local savings on one
end interval. This avoids summing separate lengthwise error estimates.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {r v P d e D M B : ℝ} {W : ℝ → ℝ}
    {x : ℕ → ℝ} {j m a b i k K N : ℕ} {I J : Finset ℕ}
variable {F : ℕ → ℕ → ℝ} {U : ℕ → ℝ} {L n : ℕ}
variable {R u t h ε q ρ η μ c L : ℝ}
variable {f : ℕ → ℕ} {s : ℕ}

def tollCoreBand (j : ℕ) (F : ℕ → ℕ → ℝ) (K N : ℕ) :=
  ∑ i ∈ Finset.Ico K N, 2*tollCore j F (i+1)/((i:ℝ)*(i+1)*(i+2))

theorem tollCoreBand.compare (hf : ∀ a i b, a ≤ i → i ≤ b → b ≤ j → 0 ≤ tollPart F a i b) :
    let L := tollCapped F (fun a => min a N)
    let R := tollCapped F (fun a => max a (j-N))
    tollCoreBand j F K N ≤ tollBand j N F K N ∧
      tollBand j N F K N ≤ tollCoreBand j F K N + tollBand j N L K N + tollBand j N R K N := by
  intro L R
  constructor
  · refine sum_le_sum fun i hi => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ zero_le_two) (by positivity)
    exact (tollCore.compare hf (mem_Ico.mp hi).2).1
  unfold tollCoreBand tollBand
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← add_div,← add_div,← mul_add,← mul_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (tollCore.compare hf (mem_Ico.mp hi).2).2 zero_le_two) (by positivity)

theorem tollCoreBand.mono (hf : ∀ a i b, a ≤ i → i ≤ b → b ≤ j → 0 ≤ tollPart F a i b)
    (hk : k ≤ K) (hn : N ≤ n) : tollCoreBand j F K N ≤ tollCoreBand j F k n := by
  refine sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hk hn) ?_
  intro i _ _
  refine div_nonneg (mul_nonneg zero_le_two ?_) (by positivity)
  refine sum_nonneg fun a ha => sum_nonneg fun d hd => ?_
  exact hf _ _ _ (Nat.le_add_right ..) (Nat.add_le_add_left (mem_range.mp hd).le _)
    (mem_filter.mp ha).2

/-- Restrict both ends of every interval by any nondecreasing map into
the route. The resulting weighted sum fits inside its full local gain. -/
theorem Route.toll_capped (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (W : ℝ → ℝ) (v : ℝ) (hK : 0 < K) (hn : K ≤ N)
    (hm : Monotone f) (hf : ∀ i ≤ j, f i ≤ j) :
    tollBand j N (tollCapped (tollData S W x v) f) K N ≤
      tollData S W x v (f 0) (f j) := by
  let D := tollData S W x v
  let U (i : ℕ) := D (f 0) (f i)
  have h₀ : U 0 = 0 := hx.toll_diag W v _ (hf _ (Nat.zero_le _))
  have hd (i : ℕ) (hi : i ≤ j) : tollCapped D f i i = 0 := hx.toll_diag W v _ (hf _ hi)
  rw [tollBand.eq hd hK hn le_rfl]
  have hl : 0 ≤ tollAverage j N (tollCapped D f) K := by
    refine div_nonneg (mul_nonneg zero_le_two (sum_nonneg fun i _ =>
      sum_nonneg fun a _ => ?_)) (by positivity)
    exact hx.toll_data_nonneg hs (hm (tollPad.mono j N (Nat.le_add_right a i)))
      (hf _ (min_le_right ..)) _ _
  refine (sub_le_self _ hl).trans ?_
  change tollAverage j N (tollCapped D f) N ≤ U j
  have he := tollAverage.linear U (j:=j) (hK.trans_le hn) le_rfl
  rw [h₀,sub_zero] at he
  refine le_trans ?_ he.le
  unfold tollAverage
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => sum_le_sum fun a _ => ?_) zero_le_two) (by positivity)
  exact sub_nonneg.mp (hx.toll_data_split hs (hm (Nat.zero_le _))
    (hm (tollPad.mono j N (Nat.le_add_right a i))) (hf _ (min_le_right ..)) W v)

theorem Route.toll_core_loss (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (W : ℝ → ℝ) (v : ℝ) (hK : 0 < K) (hn : K ≤ N) :
    let F := tollData S W x v
    tollBand j N F K N ≤ tollCoreBand j F K N + F 0 (min j N) + F (j-N) j := by
  intro F
  have hm (a i b) (ha : a ≤ i) (hi : i ≤ b) (hb : b ≤ j) :
      0 ≤ tollPart F a i b := hx.toll_data_split hs ha hi hb W v
  refine (tollCoreBand.compare hm).2.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · simpa using hx.toll_capped hs W v hK hn
      (f:=fun a => min a N) (fun _ _ h => min_le_min h le_rfl)
      (fun i hi => (min_le_left ..).trans hi)
  simpa [max_eq_left (Nat.sub_le j N)] using hx.toll_capped hs W v hK hn
    (f:=fun a => max a (j-N)) (fun _ _ h => max_le_max h le_rfl)
    (fun i hi => max_le hi (Nat.sub_le ..))

end OracleCount.GridCone
