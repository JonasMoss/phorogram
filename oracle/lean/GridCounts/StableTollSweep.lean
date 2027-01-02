module
public import GridCounts.StableTollLocalBend
public import GridCounts.StableTollArea
import Mathlib.Tactic

/-! # Summing signed savings over sliding windows

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The multiplicity is at most the common upper bound on window length.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}
variable {H : ℝ} {K i : ℕ}

/-- Every window starts at a different knot. Endpoints may depend on
the sample and price provided no window uses more than K edges. -/
theorem Route.toll_sweep (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (W : ℝ → ℝ) (v : ℝ) {f : ℕ → ℕ} (hf : ∀ i < j, i ≤ f i ∧ f i ≤ min (i+K) j) :
    ∑ i ∈ range j, tollLocal S W x i (f i) v ≤
      (K:ℝ)*tollGain S 0 x (fee W id v) j := by
  let G i := tollGain S 0 x (fee W id v) (min i j)
  have hg : (∑ i ∈ range j, (G (i+K) - G i)) ≤ (K:ℝ)*tollGain S 0 x (fee W id v) j := by
    have he := sum_range_add G K j
    rw [Nat.add_comm K j,sum_range_add G j K] at he
    have hz : 0 ≤ ∑ i ∈ range K, G i :=
      sum_nonneg fun _ _ => hx.toll_gain_nonneg hs (min_le_right ..) _
    have ht : (∑ i ∈ range K, G (j+i)) = (K:ℝ)*tollGain S 0 x (fee W id v) j := by
      simp [G]
    rw [sum_sub_distrib]
    have hs' : (∑ i ∈ range j, G (i+K)) = ∑ i ∈ range j, G (K+i) :=
      sum_congr rfl fun i _ => by rw [Nat.add_comm]
    linarith only [he,hz,ht,hs']
  refine le_trans (sum_le_sum fun i hi => ?_) hg
  obtain ⟨h₁,h₂⟩ := hf i (mem_range.mp hi)
  unfold G
  rw [min_eq_left (mem_range.mp hi).le]
  exact (hx.toll_local_le hs h₁ (h₂.trans (min_le_right ..)) W v).trans
    (sub_le_sub (hx.toll_gain_mono hs h₂ (min_le_right ..) _) le_rfl)

def tollSweep (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K : ℕ) (v : ℝ) :=
  ∑ i ∈ range j, tollLocal S W x i (min (i+K) j) v

def tollSweepBend (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K : ℕ) (v : ℝ) :=
  ∑ i ∈ range j, tollLocalBend S W x i (min (i+K) j) v

theorem tollSweepBend.eq :
    tollSweepBend S W x j K v =
      tollSweep S W x j K (2*v) - 2*tollSweep S W x j K v := by
  simp only [tollSweepBend,tollLocalBend,tollSweep,sum_sub_distrib,mul_sum]

theorem Route.toll_sweep_nonneg (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (K : ℕ) (W : ℝ → ℝ) (v : ℝ) : 0 ≤ tollSweep S W x j K v := by
  refine sum_nonneg fun i hi => sub_nonneg.mpr ?_
  exact hx.slide_segment_part hs (le_min (Nat.le_add_right ..) (mem_range.mp hi).le)
    (min_le_right ..) (fun n _ hn => hx.mem _ (hn.trans (min_le_right ..))) _

theorem Route.toll_sweep_bend (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (ox : BestPath S (fee W id 0) x j) (hK : 0 < K) (v : ℝ) :
    0 ≤ tollSweepBend S W x j K v :=
  sum_nonneg fun _ hi => hx.toll_local_bend_nonneg hs ox
    (lt_min (Nat.lt_add_of_pos_right hK) (mem_range.mp hi)) (min_le_right ..) v

end OracleCount.GridCone
