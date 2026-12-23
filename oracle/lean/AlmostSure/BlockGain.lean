module

public import AlmostSure.Compare
public import AlmostSure.FewBins
public import AlmostSure.FewMoving
public import AlmostSure.OracleLoss
import Mathlib.Tactic

/-! # The gain from a small price (Lemma 11)

If a count has a bound for all full partitions of small excess, then a small price for the count
changes the sum of the block values by little more than the price of this bound. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {w : Batch} {f g : ℝ → ℝ} {n K : ℕ} {z : ℕ → ℝ} {v t : ℝ}

/-! ### One sample -/

/-- States that are optimal up to a total error of one. -/
theorem near_states (hz : IsBlocks K z v) (hv : 0 < v) (f : ℝ → ℝ) (n : ℕ) (t : ℝ)
    (A : ℕ → Batch → Bins → ℝ) (w : Batch) : ∃ s, States w K z s ∧
    ∑ J ∈ Finset.range K, stateVal f n t (A J) w (z J) (z (J+1)) (s J) ≤
      ∑ J ∈ Finset.range K, val f n t A K z J w + 1 := by
  have hK : (0:ℝ) < K := by exact_mod_cast hz.pos
  have hs (J : ℕ) : ∃ s, J < K → IsState w (z J) (z (J+1)) (J ≠ 0) (J+1 ≠ K) s ∧
      stateVal f n t (A J) w (z J) (z (J+1)) s ≤ val f n t A K z J w + 1/K := by
    by_cases hJ : J < K
    · have : Nonempty {s // IsState w (z J) (z (J+1)) (J ≠ 0) (J+1 ≠ K) s} :=
        let ⟨s, hs⟩ := exists_state w (hz.lt hv hJ) _ _; ⟨⟨s, hs⟩⟩
      obtain ⟨s, h1⟩ := exists_lt_of_ciInf_lt (f := fun s : {s // IsState w (z J) (z (J+1))
        (J ≠ 0) (J+1 ≠ K) s} => stateVal f n t (A J) w (z J) (z (J+1)) s.1)
        (lt_add_of_pos_right _ (one_div_pos.mpr hK))
      exact ⟨s.1, fun _ => ⟨s.2, h1.le⟩⟩
    · exact ⟨⟨0, 0, ∅⟩, fun h' => (hJ h').elim⟩
  choose s hs using hs
  refine ⟨s, fun J hJ => (hs J hJ).1, ?_⟩
  refine (Finset.sum_le_sum fun J hJ => (hs J (Finset.mem_range.mp hJ)).2).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one_div_cancel hK.ne']

theorem sum_stateVal (f : ℝ → ℝ) (n : ℕ) (t : ℝ) (A : ℕ → Batch → Bins → ℝ) (w : Batch)
    (s : ℕ → Cells) : ∑ J ∈ Finset.range K, stateVal f n t (A J) w (z J) (z (J+1)) (s J) =
      ∑ J ∈ Finset.range K, stateCost f n w (z J) (z (J+1)) (s J) -
        t * ∑ J ∈ Finset.range K, A J w (occ w (s J).bins) := by
  simp only [stateVal]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

theorem abs_sum_count {A : ℕ → Batch → Bins → ℝ} (hA : ∀ J < K, IsCount (z J) (z (J+1)) (A J))
    {s : ℕ → Cells} (hs : States w K z s) :
    |∑ J ∈ Finset.range K, A J w (occ w (s J).bins)| ≤
      ((∑ J ∈ Finset.range K, (occ w (s J).bins).card : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J hJ =>
    (hA J (Finset.mem_range.mp hJ)).le_card (hs J (Finset.mem_range.mp hJ)).good)

/-- The arithmetic of step 1. The states with the price have the cost c, the count a and at most m
bins, the states without a price have c₀, a₀ and m₀. -/
theorem price_cost {T M η ρ c c₀ L m m₀ a a₀ : ℝ} (hT : 1 ≤ T) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hη1 : η ≤ 1/48) (hρ1 : ρ ≤ 1) (hc : 0 ≤ c)
    (hL : L ≤ M*T) (f1 : c₀ ≤ L + 1) (f2 : c - η/T*a ≤ c₀ - η/T*a₀ + 1) (f3 : |a| ≤ m)
    (f4 : |a₀| ≤ m₀) (f5 : m ≤ 2*M*T^2 + 24*T*(c+c₀+2*(ρ*T)))
    (f6 : m₀ ≤ 2*M*T^2 + 24*T*(c₀+c₀+2*(ρ*T))) :
    c ≤ 2*(M + 2 + (4*M + 72*(M+1) + 96))*T ∧
      c ≤ L + 2 + η*(4*M + 72*(M+1) + 96 + 48*(M + 2 + (4*M + 72*(M+1) + 96)))*T := by
  have hT0 : 0 < T := by linarith
  set N := 4*M + 72*(M+1) + 96 with hN
  have hN0 : 0 ≤ N := by positivity
  have h1 : c₀ ≤ (M+1)*T := by linarith
  have h2 : a - a₀ ≤ T*(4*M*T + 24*(c + 3*c₀ + 4*(ρ*T))) := by
    have := (le_abs_self a).trans (f3.trans f5)
    have := (neg_abs_le a₀)
    linarith
  have h3 : ρ*T ≤ T := by nlinarith
  have h4 : a - a₀ ≤ T*(N*T + 24*c) := h2.trans (mul_le_mul_of_nonneg_left (by linarith) hT0.le)
  have h5 : η/T*(a-a₀) ≤ η*(N*T + 24*c) := by
    calc _ ≤ η/T*(T*(N*T + 24*c)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by field_simp
  have h6 : c ≤ c₀ + 1 + η*(N*T + 24*c) := by linarith
  have h7 : η*(N*T) ≤ N*T := by nlinarith [mul_nonneg hN0 hT0.le]
  have h8 : η*(24*c) ≤ c/2 := by nlinarith
  have h9 : c ≤ 2*(M+2+N)*T := by nlinarith
  refine ⟨h9, ?_⟩
  have h10 : η*(24*c) ≤ η*(48*(M+2+N)*T) := mul_le_mul_of_nonneg_left (by linarith) hη
  linarith

/-! ### The error of pasting -/

/-- The cost of pasting in units of n^{1/3}. -/
def pasteErr (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  3 * ((blockNum n : ℝ) * (n:ℝ)^(1/75 - 1/3:ℝ)) +
    16 * ∫ x in Ioc 0 1 ∩ edges (blockNum n) (ends n) (2 * (n:ℝ)^(-(1/3):ℝ)), g x ^ 2

theorem pasteErr_tendsto (h : Dens f g) : Tendsto (pasteErr g) atTop (𝓝 0) := by
  have := ((blockNum_mul_tendsto (a := 1/75-1/3) (by norm_num)).const_mul 3).add
    ((edges_tendsto h).const_mul 16)
  rw [mul_zero, mul_zero, add_zero] at this
  exact this

theorem pasteErr_eq (g : ℝ → ℝ) (hn : 0 < n) :
    3 * blockNum n * (n:ℝ)^(1/75:ℝ) + 16 * n * ((n:ℝ)^(-(1/3):ℝ))^2 *
      ∫ x in Ioc 0 1 ∩ edges (blockNum n) (ends n) (2 * (n:ℝ)^(-(1/3):ℝ)), g x ^ 2 =
      pasteErr g n * (n:ℝ)^(1/3:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e2 : (n:ℝ)^(1/75-1/3:ℝ) * (n:ℝ)^(1/3:ℝ) = (n:ℝ)^(1/75:ℝ) := by
    rw [← Real.rpow_add hn']; norm_num
  rw [mul_assoc 16, mul_sq_third hn, pasteErr]
  linear_combination -3 * (blockNum n : ℝ) * e2

/-- The intervals around the inner block ends. -/
def edgeSet (n : ℕ) : Finset (ℝ × ℝ) := (Finset.Ico 1 (blockNum n)).image fun J =>
  (ends n J - 2 * (n:ℝ)^(-(1/3):ℝ), ends n J + 2 * (n:ℝ)^(-(1/3):ℝ))

theorem cover_edgeSet (n : ℕ) :
    cover (edgeSet n) = edges (blockNum n) (ends n) (2 * (n:ℝ)^(-(1/3):ℝ)) := by
  simp [cover, edgeSet, edges]

theorem edgeSet_card (n : ℕ) : (edgeSet n).card ≤ blockNum n :=
  Finset.card_image_le.trans (by simp)

/-- There are few up-crossings near the block ends. -/
theorem few_edges (h : H1Density f) {Λ ε : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 < ε) :
    WHP f fun n X => ∀ B, FreePartition B → n*histLoss f X B ≤ Λ*(n:ℝ)^(1/3:ℝ) →
      (ups X B (edges (blockNum n) (ends n) (2 * (n:ℝ)^(-(1/3):ℝ))) : ℝ) ≤
        ε*(n:ℝ)^(2/3:ℝ) := by
  have h1 := blockNum_mul_tendsto (a := -(1/3)) (by norm_num)
  have h2 := few_moving_seq (Z := edgeSet) h hΛ hε ?_ ?_
  · simpa only [cover_edgeSet] using h2
  · refine squeeze_zero (fun n => by positivity) (fun n => ?_) h1
    rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    gcongr
    exact edgeSet_card n
  · have h3 := h1.const_mul 4
    rw [mul_zero] at h3
    refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) h3
    have h4 : volume (cover (edgeSet n)) ≤
        ENNReal.ofReal (4 * ((blockNum n : ℝ) * (n:ℝ)^(-(1/3):ℝ))) := by
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _
        (ENNReal.ofReal (4 * (n:ℝ)^(-(1/3):ℝ))) fun p hp => ?_).trans ?_)
      · obtain ⟨J, -, rfl⟩ := Finset.mem_image.mp hp
        rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
      · rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : ((edgeSet n).card : ℝ) ≤ blockNum n := by exact_mod_cast edgeSet_card n
        calc _ ≤ (blockNum n : ℝ) * (4 * (n:ℝ)^(-(1/3):ℝ)) := by gcongr
          _ = _ := by ring
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono inter_subset_left).trans h4)

end OracleCount.AlmostSure
