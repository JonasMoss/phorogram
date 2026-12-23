module

public import Tolerance.Tube
public import Tolerance.Local
import Mathlib.Tactic

/-! # Many observations near the gap zero, and no two of them in one fine cell

`near_many` adds the bounds of `tube_small` over the integer levels of the gap up to s.
`spread_event` says that for each n a small enough mesh separates all observations. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
open GeneralPilot SharpRisk SharpCount Threshold

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins}

theorem near_many {S : Set ℝ} {s N₀ R b₁ T : ℝ} (hs : 2 ≤ s) (hT : 0 < T) (hsb : s ≤ b₁*T)
    (hR : 0 ≤ N₀ - R) (h : ∀ b, |b| ≤ b₁ → N₀ ≤
      (Set.ncard {i | X i ∈ S ∧ gap X B (X i) ∈ Ioc (b*T-1) (b*T)} : ℝ) + R) :
    s*(N₀-R) ≤ Set.ncard {i | X i ∈ S ∧ |gap X B (X i)| ≤ s} := by
  classical
  let m : ℕ := ⌊s⌋₊
  have hm1 : (m:ℝ) ≤ s := Nat.floor_le (by linarith)
  have hm2 : s < m + 1 := Nat.lt_floor_add_one s
  let F (k : ℤ) : Finset (Fin n) :=
    Finset.univ.filter fun i => X i ∈ S ∧ gap X B (X i) ∈ Ioc ((k:ℝ)-1) k
  let K : Finset ℤ := Finset.Ioc (-(m:ℤ)) m
  have hK (k : ℤ) (hk : k ∈ K) : -(m:ℝ)+1 ≤ k ∧ (k:ℝ) ≤ m := by
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hk
    exact ⟨by exact_mod_cast (by omega : -(m:ℤ)+1 ≤ k), by exact_mod_cast h2⟩
  have hF (k : ℤ) (hk : k ∈ K) : N₀ - R ≤ (F k).card := by
    obtain ⟨h1, h2⟩ := hK k hk
    have h3 := h (k/T) (by
      rw [abs_div, abs_of_pos hT, div_le_iff₀ hT, abs_le]
      constructor <;> linarith)
    rw [div_mul_cancel₀ _ hT.ne'] at h3
    have h4 : Set.ncard {i | X i ∈ S ∧ gap X B (X i) ∈ Ioc ((k:ℝ)-1) k} = (F k).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [F]
    rw [h4] at h3; linarith
  have hdis : (K : Set ℤ).PairwiseDisjoint F := fun k _ k' _ hkk => by
    refine Finset.disjoint_left.mpr fun i hi hi' => hkk ?_
    have h1 := (Finset.mem_filter.mp hi).2.2
    have h2 := (Finset.mem_filter.mp hi').2.2
    have h3 : (k:ℝ) < k'+1 := by linarith [h1.1, h2.2]
    have h4 : (k':ℝ) < k+1 := by linarith [h1.2, h2.1]
    have h5 : k < k'+1 := by exact_mod_cast h3
    have h6 : k' < k+1 := by exact_mod_cast h4
    omega
  have hsub : ((K.biUnion F : Finset (Fin n)) : Set (Fin n)) ⊆
      {i | X i ∈ S ∧ |gap X B (X i)| ≤ s} := by
    intro i hi
    obtain ⟨k, hk, hi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hi)
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hi
    obtain ⟨h3, h4⟩ := hK k hk
    exact ⟨h1, abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, Finset.card_biUnion hdis] at h1
  have h2 := Finset.card_nsmul_le_sum K (fun k => ((F k).card:ℝ)) _ hF
  have h3 : K.card = 2*m := by simp only [K, Int.card_Ioc]; omega
  rw [h3, nsmul_eq_mul] at h2
  have h4 : ((∑ k ∈ K, (F k).card : ℕ):ℝ) ≤
      Set.ncard {i | X i ∈ S ∧ |gap X B (X i)| ≤ s} := by exact_mod_cast h1
  push_cast at h2 h4
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith : s ≤ 2*(m:ℝ)) hR) (h2.trans h4)

/-- For fixed n a fine mesh separates the observations. -/
theorem spread_event (hD : Dens f g) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ η₀ : ℝ, 0 < η₀ ∧
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (iidLaw (densLaw f) n).real Eᶜ ≤ δ ∧
      ∀ X ∈ E, ∀ η ≤ η₀, Spread f X η := by
  have := hD.prob
  let P := iidLaw (densLaw f) n
  let A (k : ℕ) : Set (Fin n → ℝ) := {X | Spread f X (1/((k:ℝ)+1))}
  have hA (k : ℕ) : MeasurableSet (A k) := by
    have h1 : A k = ⋂ i, ⋂ j, {X | i ≠ j → 1/((k:ℝ)+1) ≤ |prim f (X i) - prim f (X j)|} := by
      ext X; simp [A, Spread]
    rw [h1]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [ne_eq, hij, not_false_eq_true, forall_const]
      have hm := (prim_cont hD.cont).measurable
      have h2 (i : Fin n) : Measurable fun X : Fin n → ℝ => prim f (X i) :=
        hm.comp (measurable_pi_apply i)
      exact measurableSet_le measurable_const (continuous_abs.measurable.comp ((h2 i).sub (h2 j)))
  have hanti : Antitone fun k => (A k)ᶜ := fun k k' hk => compl_subset_compl.mpr
    fun X hX i j hij => le_trans (by gcongr) (hX i j hij)
  have hlim := tendsto_measure_iInter_atTop (μ := P)
    (fun k => (hA k).compl.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hzero : P (⋂ k, (A k)ᶜ) = 0 := by
    refine measure_mono_null (fun X hX => ?_) (ae_iff.mp (hD.reg n))
    intro hr
    have hX := mem_iInter.mp hX
    -- a positive least distance
    let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
    obtain ⟨m, m0, -, hm⟩ := exists_common S (fun p => |prim f (X p.1) - prim f (X p.2)|)
      fun p hp => abs_pos.mpr (sub_ne_zero.mpr fun h => (Finset.mem_filter.mp hp).2 (hr.inj h))
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt m0
    exact hX k fun i j hij => hk.le.trans
      (hm (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))
  rw [hzero] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually_le_const (ENNReal.ofReal_pos.mpr hδ)).exists
  exact ⟨1/((k:ℝ)+1), by positivity, A k, hA k, ENNReal.toReal_le_of_le_ofReal hδ.le hk,
    fun X hX η hη i j hij => hη.trans (hX i j hij)⟩

end OracleCount.Tolerance
