module

public import GridH1.Clock

public import GridFine.FineReward
public import GridH1.Charges

/-! Arithmetic split trials on a nonuniform clock. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

open GridFine

theorem clock_avoid_points (c₁ c₂ K : ℝ) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hK : 1 ≤ K) :
    ∃ p S₀ : ℝ, 0 < p ∧ p < 1 ∧ 1 ≤ S₀ ∧
    ∀ (τ : ℕ → ℝ) (n G Q : ℕ) (dir : Bool) (o y z : ℕ) (I : Finset ℕ) (t : ℕ → ℕ) (μ : ℝ),
      Clock τ n G c₁ c₂ →
      0 < Q → y+Q ≤ z → Inside G dir o z → I ⊆ Finset.Ioc (Q/2) Q → 1 ≤ μ →
      μ*(√((n:ℝ)/G)*√(Q:ℝ))/100 ≤ I.card →
      (∀ i ∈ I, ∑ j ∈ I.filter (fun j => i < j), min 1 (1/(√((n:ℝ)/G)*√((j:ℝ)-i))) ≤ 40*μ) →
      S₀ ≤ √((n:ℝ)/G)*√(Q:ℝ) →
      (∀ i ∈ I, |(t i:ℝ) - dirRate τ n dir o y (y+i)| ≤ K*(√((n:ℝ)/G)*√(Q:ℝ))) →
      (poissonSample uniformTime n).real
        {w | ∀ i ∈ I, countIn (dirCell τ dir o y (y+i)) w ≠ t i} ≤ 1-p := by
  obtain ⟨C₀, hC₀, hatom⟩ := dirCell_atom
  obtain ⟨c₀, hc₀, hlow⟩ := poisson_atom_lower (2*K/√(c₁/2)) (by positivity)
  have hc₂0 : 0 < c₂ := by linarith
  have hsc : 0 < √c₁ := by positivity
  let C := max 1 (C₀/√c₁)
  let c := c₀/√c₂
  have hC0 : 0 < C := by unfold C; positivity
  have hc : 0 < c := by unfold c; positivity
  have hC : 1 ≤ C := le_max_left _ _
  let p := min (1/2) (c/(200*(1+80*C)))
  refine ⟨p, 1+2*K/c₁, by unfold p; positivity, (min_le_left _ _).trans_lt (by norm_num),
    by have : 0 < 2*K/c₁ := by positivity
       linarith, ?_⟩
  intro τ n G Q dir o y z I t μ hτ hQ hyz hf hIQ hμ hcard hcrowd hbig ht
  have hn' : (0:ℝ) < n := by exact_mod_cast hτ.npos
  have hG' : (0:ℝ) < G := by exact_mod_cast hτ.gpos
  have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  set s := √((n:ℝ)/G) with hs
  have hs0 : 0 < s := by positivity
  have hss : s^2 = (n:ℝ)/G := sq_sqrt (by positivity)
  have hq0 : 0 < √(Q:ℝ) := by positivity
  have hqq : √(Q:ℝ)^2 = Q := sq_sqrt (by positivity)
  let P := poissonSample uniformTime n
  let N (i : ℕ) (w : Batch) : ℕ := countIn (dirCell τ dir o y (y+i)) w
  let A (i : ℕ) : Set Batch := {w | N i w = t i}
  have hNm (i) : Measurable (N i) := measurable_countIn (dirCell_meas _ _ _ _ _)
  have hAm (i) : MeasurableSet (A i) := hNm i (measurableSet_singleton (t i))
  have hI {i} (hi : i ∈ I) : Q/2 < i ∧ i ≤ Q := Finset.mem_Ioc.mp (hIQ hi)
  have hS1 : 1 ≤ s*√(Q:ℝ) := by
    have : 0 < 2*K/c₁ := by positivity
    linarith
  have hS2 : 2*K ≤ c₁*(s*√(Q:ℝ)) := by
    rw [← div_le_iff₀' hc₁]; linarith
  have hlower (i) (hi : i ∈ I) : c/(2*(s*√(Q:ℝ))) ≤ P.real (A i) := by
    obtain ⟨hi1, hi2⟩ := hI hi
    obtain ⟨r, hr, hlaw⟩ := dirCell_law hτ (show y ≤ y+i by omega) (show y+i ≤ z by omega) hf
    obtain ⟨hb1, hb2⟩ := dirRate_bounds hτ (show y ≤ y+i by omega) (show y+i ≤ z by omega) hf
    rw [← hr, ← hss] at hb1 hb2
    push_cast at hb1 hb2
    rw [show (y:ℝ)+i-y = i by ring] at hb1 hb2
    have hi3 : (Q:ℝ)/2 ≤ i := by
      have : Q ≤ 2*i := by omega
      have : (Q:ℝ) ≤ 2*i := by exact_mod_cast this
      linarith
    have hi4 : (i:ℝ) ≤ Q := by exact_mod_cast hi2
    set S := s*√(Q:ℝ)
    have hSS : S^2 = s^2*Q := by unfold S; rw [mul_pow, hqq]
    have hrlo : c₁/2*S^2 ≤ r := by
      refine le_trans ?_ hb1
      rw [hSS]
      calc c₁/2*(s^2*Q) = c₁*(s^2*(Q/2)) := by ring
        _ ≤ _ := by gcongr
    have hrhi : (r:ℝ) ≤ c₂*S^2 := by rw [hSS]; exact hb2.trans (by gcongr)
    have hKS : K*S ≤ c₁/2*S^2 := by nlinarith
    have hr1 : 1 ≤ (r:ℝ) := by nlinarith
    have hrsq : √(c₁/2)*S ≤ √(r:ℝ) := by
      apply le_sqrt_of_sq_le; rw [mul_pow, sq_sqrt (by positivity)]; exact hrlo
    have hrsq' : √(r:ℝ) ≤ √c₂*S := by
      rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt hc₂0.le]; exact hrhi
    have hti := ht i hi
    rw [← hr] at hti
    change _ ≤ P.real {w | countIn (dirCell τ dir o y (y+i)) w = t i}
    rw [hlaw (t i)]
    refine le_trans ?_ (hlow r hr1 (t i) (hti.trans ?_))
    · unfold c
      rw [div_div]
      exact div_le_div_of_nonneg_left hc₀.le (sqrt_pos.mpr (by linarith)) (by
        unfold S at hrsq'; linarith [show 0 < √c₂*(s*√(Q:ℝ)) by positivity])
    · have h5 : 0 < √(c₁/2) := by positivity
      calc K*S ≤ 2*K*S := by unfold S; nlinarith [show 0 < K*(s*√(Q:ℝ)) by positivity]
           _ = 2*K/√(c₁/2)*(√(c₁/2)*S) := by field_simp
           _ ≤ _ := by gcongr
  let ρ (i j : ℕ) : ℝ := C*min 1 (1/(s*√((j:ℝ)-i)))
  have hpair (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hij : i < j) :
      P.real (A i ∩ A j) ≤ P.real (A i)*ρ i j := by
    obtain ⟨hi1,hi2⟩ := hI hi
    obtain ⟨hj1,hj2⟩ := hI hj
    let M (w : Batch) : ℕ := countIn (dirCell τ dir o (y+i) (y+j)) w
    have hsplit (w) : N j w = N i w + M w := dirCell_split hτ.mono (by omega) (by omega) w
    let F : Set Batch := {w | M w = t j-t i}
    have hE : MeasurableSet[regionField (dirCell τ dir o y (y+i))] (A i) :=
      region_count (dirCell_meas _ _ _ _ _) (dirCell_meas _ _ _ _ _)
        Subset.rfl (measurableSet_singleton (t i))
    have hF : MeasurableSet[regionField (dirCell τ dir o (y+i) (y+j))] F :=
      region_count (dirCell_meas _ _ _ _ _) (dirCell_meas _ _ _ _ _)
        Subset.rfl (measurableSet_singleton (t j-t i))
    have hsub : A i ∩ A j ⊆ A i ∩ F := by
      rintro w ⟨h1,h2⟩
      have h1' : N i w = t i := h1
      have h2' : N j w = t j := h2
      have := hsplit w
      exact ⟨h1,show M w = t j-t i by omega⟩
    have hFp : P.real F ≤ ρ i j := by
      have h1 := hatom hτ dir o (y+i) (y+j) z (by omega) (by omega) hf (t j-t i)
      push_cast at h1
      rw [show (y:ℝ)+j-(y+i) = j-i by ring] at h1
      change _ ≤ C*min 1 _
      rw [mul_min_of_nonneg _ _ hC0.le,mul_one,mul_one_div]
      refine le_min (measureReal_le_one.trans hC) (h1.trans ?_)
      refine le_trans (b := C₀/√c₁/(s*√((j:ℝ)-i))) (by exact le_of_eq (by ring)) ?_
      exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    calc _ ≤ P.real (A i ∩ F) := measureReal_mono hsub (measure_ne_top _ _)
      _ = P.real (A i)*P.real F := region_pair n (dirCell_meas _ _ _ _ _)
          (dirCell_meas _ _ _ _ _) (dirCell_disjoint hτ.mono le_rfl) hE hF
      _ ≤ _ := mul_le_mul_of_nonneg_left hFp measureReal_nonneg
  have hρsum (i) (hi : i ∈ I) : ∑ j ∈ I.filter (fun j => i < j), ρ i j ≤ 40*C*μ := by
    unfold ρ
    rw [← Finset.mul_sum]
    calc _ ≤ C*(40*μ) := mul_le_mul_of_nonneg_left (hcrowd i hi) hC0.le
      _ = _ := by ring
  exact none_of_crowd hs0 hq0 hc hC0 hμ hcard hAm hlower hpair hρsum

end OracleCount.GridH1
