module
public import GridCounts.StableRegionalBusy
import Mathlib.Tactic

/-! # Uniformly light blocks after discarding exceptional endpoints

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The two half-windows account for every busy block. Once they
are removed, the remaining loads obey the prescribed ceiling.
-/

open MeasureTheory ProbabilityTheory Set Real Filter OracleCount.Dyadic
open scoped NNReal ENNReal Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset OracleCount.Penalised.Local

variable {x : ℕ → ℝ} {j h m N : ℕ} {L b ε T η : ℝ}

theorem regional_light (ht : 0 ≤ T) (hb : ∀ k < 2, regionalCost L b h k T x j ≤ η) :
    ∃ J : Finset ℕ, (J.card:ℝ) ≤ 2*η ∧ ∀ l < 2^(1+h),
      (((thickBins L b (1+h) l x j) \ J).card:ℝ) ≤ T := by
  let B k := (regionalBusy L b h k T x j).biUnion fun l => thickBins L b (1+h) l x j
  have hB (k) (hk : k < 2) : ((B k).card:ℝ) ≤ η := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr
      (show (B k).card ≤ ∑ l ∈ regionalBusy L b h k T x j, (thickBins L b (1+h) l x j).card from
        card_biUnion_le)
    rw [Nat.cast_sum] at h
    exact h.trans (hb k hk)
  refine ⟨B 0 ∪ B 1,?_,?_⟩
  · have hc := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le (B 0) (B 1))
    rw [Nat.cast_add] at hc
    linarith only [hB 0 (by decide),hB 1 (by decide),hc]
  intro l hl
  rcases le_or_gt ((thickBins L b (1+h) l x j).card:ℝ) T with hle|hlt
  · exact (Nat.cast_le.mpr (Finset.card_le_card sdiff_subset)).trans hle
  have hs : thickBins L b (1+h) l x j ⊆ B 0 ∪ B 1 := by
    have hk : l / 2^h < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa only [pow_add,pow_one] using hl
    have hsub : thickBins L b (1+h) l x j ⊆ B (l / 2^h) :=
      fun _ hi => mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_range.mpr hl,rfl,hlt⟩,hi⟩
    rcases (show l/2^h = 0 ∨ l/2^h = 1 by have := Nat.zero_le (l/2^h);omega) with he|he
    · rw [he] at hsub
      exact hsub.trans subset_union_left
    · rw [he] at hsub
      exact hsub.trans subset_union_right
  rw [sdiff_eq_empty_iff_subset.mpr hs,Finset.card_empty,Nat.cast_zero]
  exact ht

theorem regional_depth {a R ρ t : ℝ} (ha : 0 < a) (hR : 1 ≤ R)
    (ht : 0 < t) (hT : 0 < T) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hρT : ρ ≤ a^2/(32*T^2*R)) (hN : 0 < N) (hn : (N:ℝ) ≤ t)
    (hbig : a^2/t^2 ≤ ρ*(N:ℝ)^2/t^2) :
    ∃ h m : ℕ, ρ/2*(N:ℝ)^2/t^2 ≤ width (1+h) ∧
      width (1+h+m) ≤ a^2/t^2/R ∧ (2:ℝ)^h*2^m ≤ R/(a^2/t^2) ∧
      T*√((2:ℝ)^m) ≤ (N:ℝ)/4 := by
  have hR' := zero_lt_one.trans_le hR
  have h₁ : ρ*(N:ℝ)^2/t^2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) hρ').trans (pow_le_pow_left₀ (by positivity) hn _)
  obtain ⟨h,h₂,h₃⟩ := stable_width_depth (by positivity : 0 < ρ*(N:ℝ)^2/t^2) h₁
  rw [div_one] at h₂
  have h₄ : (2:ℝ)^h*(a^2/t^2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hbig (by positivity)).trans ((le_div_iff₀ (by positivity)).mp h₃)
  have ht' : √((2:ℝ)^h*a^2) ≤ t := by
    rw [← mul_div_assoc,div_le_one (by positivity)] at h₄
    exact sqrt_le_iff.mpr ⟨ht.le,h₄⟩
  obtain ⟨m,hm,hm'⟩ := thick_depth hR ha ht ht'
  rw [Nat.add_comm h 1] at hm
  refine ⟨h,m,?_,hm,hm',?_⟩
  · rw [width,one_div,inv_pow,← one_div,le_div_iff₀ (by positivity),pow_add,pow_one]
    exact le_trans (le_of_eq (by ring :
      ρ/2*(N:ℝ)^2/t^2*(2*2^h) = 2^h*(ρ*N^2/t^2))) ((le_div_iff₀ (by positivity)).mp h₃)
  · have hmul := (le_div_iff₀ (by positivity : 0 < a^2/t^2)).mp hm'
    have h₅ : (2:ℝ)^m*(a^2/t^2) ≤ 2*(ρ*N^2/t^2)*R := by
      rw [width,one_div,inv_pow,← one_div,pow_add,pow_one] at h₂
      calc
        _ ≤ 2*(1/(2*2^h))*R := by
          field_simp
          rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hmul
          linarith only [hmul]
        _ ≤ _ := by gcongr
    rw [← le_div_iff₀' hT,sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff_of_pos_right
      (by positivity)] at h₅
    have h₆ := (le_div_iff₀ (by positivity : 0 < 32*T^2*R)).mp hρT
    field_simp
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
    linarith only [mul_le_mul_of_nonneg_right h₅ (sq_nonneg T),
      mul_le_mul_of_nonneg_right h₆ (sq_nonneg (N:ℝ))]

theorem stable_regional_light {R q a : ℝ}
    (hR : 1 ≤ R) (ha : 0 < a) (hε : 0 < ε) (hq : 0 < q) :
    ∃ ρ > (0:ℝ), ∀ {u L t : ℝ} {N : ℕ}, 0 < u → 0 < L → L ≤ R → 0 < t →
      0 < N → (N:ℝ) ≤ t → a^2/t^2 ≤ 2*ρ*(N:ℝ)^2/t^2 →
      ∃ h : ℕ, ρ*(N:ℝ)^2/t^2 ≤ width (1+h) ∧
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        turnNear (latticeSites 0 u) 0 L (1/4) (linePath p) x j →
        ∃ J : Finset ℕ, (J.card:ℝ) ≤ ε*t ∧ ∀ l < 2^(1+h),
          (((thickBins L (a^2/t^2) (1+h) l x j) \ J).card:ℝ) ≤ (N:ℝ)/4 := by
  have hR' := zero_lt_one.trans_le hR
  let η := ε*a/(2*√R)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨T,hT,hc⟩ := stable_regional_cost hR' hη (half_pos hq)
  let ρ := min 1 (a^2/(32*T^2*R))
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ/2,by positivity,?_⟩
  intro u L t N hu hL hl ht hN hn hbig
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hbig
  obtain ⟨h,m,hh,hm,hm',hT'⟩ := regional_depth ha hR ht hT hρ
    (min_le_left _ _) (min_le_right _ _) hN hn hbig
  have hm'' := hm.trans (div_le_div_of_nonneg_left (by positivity) hL hl)
  obtain ⟨F,hF,hf⟩ := hc (k:=0) (by decide) hu hL hl hm''
  obtain ⟨G,hG,hg⟩ := hc (k:=1) (by decide) hu hL hl hm''
  refine ⟨h,hh,F ∪ G,(measureReal_union_le _ _).trans
    ((add_le_add hF hG).trans_eq (add_halves q)),?_⟩
  intro p hp x j hx
  have h₁ (k) (hk : k < 2) : regionalCost L (a^2/t^2) h k (T*√((2:ℝ)^m)) x j ≤
      η*√((2:ℝ)^h*2^m) := by
    interval_cases k
    · exact hf p (fun h => hp (Or.inl h)) hx
    · exact hg p (fun h => hp (Or.inr h)) hx
  obtain ⟨J,hJ,hj⟩ := regional_light (by positivity) h₁
  refine ⟨J,hJ.trans ?_,fun l hl => (hj l hl).trans hT'⟩
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hm') hη.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [sqrt_div hR'.le,sqrt_div (by positivity),sqrt_sq ha.le,sqrt_sq ht.le]
  unfold η
  field_simp

end OracleCount.GridCone
