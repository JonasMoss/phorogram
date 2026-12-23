module

public import PhiFinite.ClusterCell
public import PhiFinite.Increase
import Mathlib.Tactic

/-! # Cells between opposite sides are rare

(7.7) of `oracle/notes/phi-law-finite.md`, for the coarse walk. In `Cell` with opposite signs s, t
the coarse walk stays below its value at k on the left and above it on the right, or the other way
round. If the oscillation at the cell is less than a, then k is a (2a+1)-point of increase of the
walk or of its negative (`Cell_inc`). `opp_rare` bounds the probability that such a cell exists
among N cells: `cell_big` for the cells with a large oscillation, and `increase_rare` on blocks of
J/4 cells for the others. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh hiding psum

/-- The event of `increase_rare`. -/
def IncBlock (μ a : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {g | ∃ k, n ≤ k ∧ 4 * (k - n) < n ∧ IncAt μ a n g k}

theorem IncBlock_meas (μ a : ℝ) (n : ℕ) : MeasurableSet (IncBlock μ a n) := by
  have e : IncBlock μ a n = ⋃ k, ⋃ _ : n ≤ k ∧ 4 * (k - n) < n, ⋂ i ∈ Finset.Icc 1 n,
      ({g | drift μ g (k-i) ≤ drift μ g k + a} ∩ {g | drift μ g k - a ≤ drift μ g (k+i)}) := by
    ext g
    simp only [IncBlock, IncAt, mem_ofPred_eq, mem_iUnion, mem_iInter, mem_inter_iff, exists_prop,
      and_assoc]
  rw [e]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    Finset.measurableSet_biInter _ fun i _ => MeasurableSet.inter ?_ ?_
  · exact measurableSet_le (drift_meas μ _) ((drift_meas μ k).add_const a)
  · exact measurableSet_le ((drift_meas μ k).sub_const a) (drift_meas μ _)

/-- The coarse walk from the cell c on, with a sign. -/
theorem drift_from (m c : ℕ) (μ t : ℝ) (g : ℕ → ℝ) (j : ℕ) :
    drift μ (side m t (fun l => m*c+l) g) j =
      μ*j + t * ((psum g (m*(c+j)) - psum g (m*c)) / √m) := by
  have h := drift_add 0 g (m*c) (m*j)
  simp only [drift, zero_mul, zero_add] at h
  rw [drift_side, mul_add, h, add_sub_cancel_left]

/-- A cell between opposite sides, with a small oscillation, is a point of increase. -/
theorem Cell_inc {m J c k : ℕ} {μ a t : ℝ} (hm : 0 < m) (hμ : 0 ≤ μ) (ht : t = 1 ∨ t = -1)
    (hk : J ≤ k) {g : ℕ → ℝ} (hg : g ∈ Cell m (m*(c+k)) J μ (-t) t)
    (ho : cellOsc m (m*(c+k)) g < a) :
    IncAt μ (2*a+1) J (side m t (fun l => m*c+l) g) k := by
  have hr : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  set o := cellOsc m (m*(c+k)) g
  have ho0 : 0 ≤ o := cellOsc_nonneg _ _ _
  -- inside the cell
  have hin (i : ℕ) (hi : i ≤ 4) :
      -o ≤ t * ((psum g (m*(c+(k+i))) - psum g (m*(c+k))) / √m) := by
    have h1 : m*(c+(k+i)) = m*(c+k)+m*i := by ring
    have h2 : m*i ≤ 4*m := by nlinarith
    have h3 := cellOsc_le (g := g) (l := m*(c+(k+i))) (l' := m*(c+k)) (u := m*(c+k)) (m := m)
      (by omega) (by omega) le_rfl (by omega) hm
    have h4 : |(psum g (m*(c+(k+i))) - psum g (m*(c+k))) / √m| ≤ o := by
      rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; exact h3
    have h5 := abs_le.mp h4
    rcases ht with rfl | rfl <;> linarith
  intro i hi
  have hi' := Finset.mem_Icc.mp hi
  simp only [drift_from]
  constructor
  · have h1 := (hg i hi).1
    rw [leftW, ← Nat.mul_sub, Nat.add_sub_assoc (hi'.2.trans hk)] at h1
    rw [Nat.cast_sub (hi'.2.trans hk)]
    have e : t * ((psum g (m*(c+(k-i))) - psum g (m*c)) / √m) =
        t * ((psum g (m*(c+k)) - psum g (m*c)) / √m) +
          t * ((psum g (m*(c+(k-i))) - psum g (m*(c+k))) / √m) := by ring
    rw [e]; linarith
  · have e (x : ℕ) : t * ((psum g (m*(c+x)) - psum g (m*c)) / √m) =
        t * ((psum g (m*(c+k)) - psum g (m*c)) / √m) +
          t * ((psum g (m*(c+x)) - psum g (m*(c+k))) / √m) := by ring
    rw [e (k+i)]
    push_cast
    rcases le_or_gt i 4 with h4 | h4
    · have h1 := hin i h4
      have : 0 ≤ μ*i := by positivity
      linarith
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h4
      have h1 := (hg (j+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2
      rw [rightW, show m*(c+k)+4*m+m*(j+1) = m*(c+(k+(4+j+1))) by ring,
        show m*(c+k)+4*m = m*(c+(k+4)) by ring] at h1
      have h2 := hin 4 le_rfl
      have e1 : t * ((psum g (m*(c+(k+(4+j+1)))) - psum g (m*(c+k))) / √m) =
          t * ((psum g (m*(c+(k+(4+j+1)))) - psum g (m*(c+(k+4)))) / √m) +
            t * ((psum g (m*(c+(k+4))) - psum g (m*(c+k))) / √m) := by ring
      rw [e1]
      push_cast at h1 ⊢
      linarith

/-- **(7.7) for the coarse walk.** -/
theorem opp_rare : ∃ K : ℝ, 0 < K ∧ ∀ (m J k₀ N : ℕ) (μ a s t : ℝ), 0 < m → 2 ≤ J → J ≤ k₀ →
    0 ≤ μ → μ * √(2*J) ≤ 1 → 0 ≤ a → (s = -1 ∧ t = 1 ∨ s = 1 ∧ t = -1) →
    gaussLaw.real {g | ∃ k, k₀ ≤ k ∧ k < k₀ + N ∧ g ∈ Cell m (m*k) J μ s t} ≤
      K * (N / J / (1+a) + (N/J + 1) * (1+a)^3 / Real.log J) := by
  obtain ⟨K₁, hK₁, hbig⟩ := cell_big
  obtain ⟨K₂, hK₂, hinc⟩ := increase_rare
  refine ⟨K₁ + 32*K₂, by positivity, fun m J k₀ N μ a s t hm hJ hk₀ hμ0 hμ ha hst => ?_⟩
  have hJ' : (0:ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hlog : 0 < Real.log J := Real.log_pos (by exact_mod_cast hJ)
  obtain ⟨hs, ht, hs'⟩ : (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ s = -t := by
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hμJ : μ * √J ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hμ0).trans hμ
  let w := (J+3)/4
  have hw : 0 < w := by omega
  let c (b : ℕ) : ℕ := k₀ + w*b - J
  let U (d : ℕ) : Set (ℕ → ℝ) := Cell m (m*(k₀+d)) J μ s t ∩ {g | a ≤ cellOsc m (m*(k₀+d)) g}
  let V (b : ℕ) : Set (ℕ → ℝ) := {g | side m t (fun l => m*c b+l) g ∈ IncBlock μ (2*a+1) J}
  have hsub : {g | ∃ k, k₀ ≤ k ∧ k < k₀ + N ∧ g ∈ Cell m (m*k) J μ s t} ⊆
      (⋃ d ∈ Finset.range N, U d) ∪ ⋃ b ∈ Finset.range (N/w+1), V b := by
    rintro g ⟨k, h1, h2, h3⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    rcases le_or_gt a (cellOsc m (m*(k₀+d)) g) with h4 | h4
    · exact .inl (mem_iUnion₂.mpr ⟨d, Finset.mem_range.mpr (by omega), h3, h4⟩)
    · refine .inr (mem_iUnion₂.mpr ⟨d/w, Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))), J+d%w, by omega, ?_, ?_⟩)
      · have := Nat.mod_lt d hw
        omega
      · have h5 := Nat.div_add_mod d w
        have h6 : c (d/w) + (J+d%w) = k₀+d := by simp only [c]; omega
        rw [← h6, hs'] at h3
        rw [← h6] at h4
        exact Cell_inc hm hμ0 ht (by omega) h3 h4
  have hU (d : ℕ) : gaussLaw.real (U d) ≤ K₁/(J*(1+a)) :=
    hbig m (m*(k₀+d)) J μ s t a hm (by omega) (Nat.mul_le_mul_left m (by omega)) hμ0 hμJ hs ht ha
  have hV (b : ℕ) : gaussLaw.real (V b) ≤ 8*K₂*(1+a)^3/Real.log J := by
    have h1 : Function.Injective fun l => m*c b+l := add_right_injective (m*c b)
    rw [side_prob hm ht h1 (IncBlock_meas μ _ J)]
    refine (hinc J μ (2*a+1) hJ (by rwa [abs_of_nonneg hμ0]) (by linarith)).trans_eq ?_
    ring
  have hN : ((N/w+1 : ℕ):ℝ) ≤ 4*(N/J+1) := by
    have h1 : ((N/w : ℕ):ℝ) ≤ N/w := Nat.cast_div_le
    have h2 : (J:ℝ)/4 ≤ w := by
      rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : J ≤ w*4)
    have h3 : (N:ℝ)/w ≤ N/(J/4) := by gcongr
    have h4 : (N:ℝ)/(J/4) = 4*(N/J) := by field_simp
    push_cast; linarith
  have hUs : gaussLaw.real (⋃ d ∈ Finset.range N, U d) ≤ N*(K₁/(J*(1+a))) := by
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun d _ => hU d).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hVs : gaussLaw.real (⋃ b ∈ Finset.range (N/w+1), V b) ≤
      4*(N/J+1)*(8*K₂*(1+a)^3/Real.log J) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun b _ => hV b).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    gcongr
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  have h1 : 0 ≤ (N:ℝ)/J/(1+a) := by positivity
  have h2 : 0 ≤ ((N:ℝ)/J+1)*(1+a)^3/Real.log J := by positivity
  calc _ ≤ N*(K₁/(J*(1+a))) + 4*(N/J+1)*(8*K₂*(1+a)^3/Real.log J) := add_le_add hUs hVs
    _ = K₁*(N/J/(1+a)) + 32*K₂*((N/J+1)*(1+a)^3/Real.log J) := by
        rw [div_div]; ring
    _ ≤ (K₁+32*K₂)*(N/J/(1+a)) + (K₁+32*K₂)*((N/J+1)*(1+a)^3/Real.log J) := by
        gcongr <;> linarith
    _ = _ := by ring

end OracleCount.PhiFinite
