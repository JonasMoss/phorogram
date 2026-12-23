module

public import GridH1.UpperBound
public import GridH1.NoEmpty
public import GridCounts.LowerProb

/-! # The sum of the levels, with the first scales bounded by the number of bins

The scales below k₀ contribute at most k₀ (2 m + 1), the others are bounded by the visited cells.
For large k₀ the visited cells of the remaining scales are few compared with the final order. -/

open MeasureTheory Set Filter Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {lam : ℝ} {n G : ℕ}

theorem posKnots_card {B : Bins} {m : ℕ} {t : ℕ → ℕ} (s : GridSeq B G m t) :
    (posKnots B).card ≤ m :=
  Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans (seq_card s))

/-- The number of visited cells of scale k in terms of the final order. -/
theorem cell_term {c T : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hn : 0 < n) (hG : 0 < G) (hT : 0 < T)
    (hnT : (n:ℝ) = T^3) (k : ℕ) :
    √(T/cellLen c n G k) ≤ gridOrder n G/c*(1/√((2:ℝ)^k)) + √T := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hq := criticalSize_pos hn hG
  have hJsq := gridOrder_sq hn hG hT hnT
  have hJ := gridOrder_nonneg (n := n) (G := G)
  unfold cellLen
  rcases min_choice 1 (c*criticalSize n G/G*2^k) with h | h
  · rw [h, div_one]
    have : 0 ≤ gridOrder n G/c*(1/√((2:ℝ)^k)) := by positivity
    linarith
  · rw [h]
    have e : T/(c*criticalSize n G/G*2^k) = gridOrder n G^2/c/2^k := by
      have : T*G = gridOrder n G^2*criticalSize n G := hJsq.symm
      field_simp
      linarith
    have h2 : √(gridOrder n G^2/c) ≤ gridOrder n G/c := by
      rw [sqrt_le_left (by positivity), div_pow]
      have : c^2 ≤ c := by nlinarith
      gcongr
    rw [e, sqrt_div (by positivity), mul_one_div]
    have := div_le_div_of_nonneg_right h2 (sqrt_nonneg ((2:ℝ)^k))
    have := sqrt_nonneg T
    linarith

theorem level_tail (hf : PosDens f g lam) (hV : VisitBound f g) : ∃ A L : ℝ, 0 ≤ A ∧ 0 ≤ L ∧
    ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    1 ≤ lam*criticalSize n G → ∃ (K : ℕ) (V : ℕ → (Fin n → ℝ) → ℝ),
      (K:ℝ) ≤ L*√((n:ℝ)^(1/3:ℝ)) ∧ (∀ k, Integrable (V k) (iidLaw (densLaw f) n)) ∧
      (∀ k X, 0 ≤ V k X) ∧ (∀ k, ∫ X, V k X ∂iidLaw (densLaw f) n ≤
        A*(gridOrder n G/lam*(1/√((2:ℝ)^k)) + √((n:ℝ)^(1/3:ℝ)))) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, GridFit f X G B → ∀ m t, GridSeq B G m t → ∀ k₀ : ℕ,
        ((∑ j ∈ Finset.range (m-1), lev g lam 1 n G (t j) (t (j+2)) : ℕ):ℝ) ≤
          k₀*(2*m+1) + ∑ k ∈ Finset.Ico k₀ K, (2*V k X + 1) := by
  have hlam := hf.pos
  have hlam1 := hf.lam_le_one
  obtain ⟨A, hA, hvis⟩ := hV
  let Γ := ∫ x in (0:ℝ)..1, g x ^ 2
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (1+Γ) (show (1:ℝ) < 2 by norm_num)
  refine ⟨A, L+13, hA, by positivity, ?_⟩
  filter_upwards [hvis, eventually_ge_atTop 1] with n hvis hn1 G hG hGn hcq
  obtain ⟨-, hn, -⟩ := cube_scale n
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hT1 : 1 ≤ (n:ℝ)^(1/3:ℝ) := one_le_rpow hn1' (by norm_num)
  have hvis := hvis G hG hGn
  set T := (n:ℝ)^(1/3:ℝ)
  have hT' : 0 < T := by linarith
  have hG1 : (1:ℝ) ≤ G := by linarith
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hG4 : (G:ℝ)^4 ≤ (n:ℝ)^3 := by
    calc _ ≤ ((n:ℝ)^(3/4:ℝ))^4 := by gcongr
      _ = _ := by rw [← rpow_mul_natCast (by positivity), ← rpow_natCast]; norm_num
  have hGle : (G:ℝ) ≤ n := hGn.trans (rpow_le_self_of_one_le hn1' (by norm_num))
  obtain ⟨p, hp1, hp2⟩ := log_power hG1
  let K := L+p
  have hK : (1+Γ)*G ≤ 2^K := by
    unfold K; rw [pow_add]; gcongr
  have hwG (k : ℕ) : 1/(G:ℝ) ≤ cellLen lam n G k := by
    refine le_min ((div_le_one hG').mpr hG1) ?_
    have h1 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    calc 1/(G:ℝ) ≤ lam*criticalSize n G/G := div_le_div_of_nonneg_right hcq hG'.le
      _ = lam*criticalSize n G/G*1 := (mul_one _).symm
      _ ≤ _ := by gcongr
  have hv (k : ℕ) := hvis (cellLen lam n G k) (hwG k) (min_le_left _ _)
  choose V hV hV0 hVm hVa using hv
  refine ⟨K, V, ?_, hV, hV0, fun k => (hVm k).trans (mul_le_mul_of_nonneg_left
    (cell_term hlam hlam1 hn1 hG0 hT' hn k) hA), ?_⟩
  · have h1 : log G ≤ log n := log_le_log hG' hGle
    have h2 : 1 ≤ √T := one_le_sqrt.mpr hT1
    have h3 : log n = 6*log √T := by
      rw [log_sqrt hT'.le, hn, log_pow]; push_cast; ring
    have h4 := log_le_sub_one_of_pos (show 0 < √T by linarith)
    have h5 : (0:ℝ) ≤ L := Nat.cast_nonneg L
    unfold K; push_cast
    nlinarith
  filter_upwards [ae_all_iff.mpr hVa] with X hXV B hB m t s k₀
  let F (k : ℕ) := 2*((posKnots B).image (stopCell g (cellLen lam n G k))).card + 1
  have h1 : ∑ j ∈ Finset.range (m-1), lev g lam 1 n G (t j) (t (j+2)) ≤
      ∑ k ∈ Finset.range K, F k :=
    lev_sum hf s hlam hlam1 (by linarith) hn1 hG0 hG4 hcq hK
  have h2 : ∑ k ∈ Finset.range K, F k ≤ k₀*(2*m+1) + ∑ k ∈ Finset.Ico k₀ K, F k := by
    have h3 : Finset.range K ⊆ Finset.range k₀ ∪ Finset.Ico k₀ K := by
      intro k hk
      rcases lt_or_ge k k₀ with h | h
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨h, Finset.mem_range.mp hk⟩)
    refine (Finset.sum_le_sum_of_subset h3).trans ((Finset.sum_union_inter (s₁ := Finset.range k₀)
      (s₂ := Finset.Ico k₀ K) (f := F)).le.trans' (Nat.le_add_right _ _) |>.trans ?_)
    refine Nat.add_le_add_right ?_ _
    refine (Finset.sum_le_card_nsmul _ F (2*m+1) fun k _ => ?_).trans (by simp)
    have := (Finset.card_image_le (s := posKnots B)
      (f := stopCell g (cellLen lam n G k))).trans (posKnots_card s)
    simp only [F]; omega
  have h3 : ((∑ k ∈ Finset.Ico k₀ K, F k : ℕ):ℝ) ≤ ∑ k ∈ Finset.Ico k₀ K, (2*V k X + 1) := by
    push_cast [F]
    exact Finset.sum_le_sum fun k _ => by linarith [hXV k B hB]
  have h4 : ((∑ j ∈ Finset.range (m-1), lev g lam 1 n G (t j) (t (j+2)) : ℕ):ℝ) ≤
      ((k₀*(2*m+1) + ∑ k ∈ Finset.Ico k₀ K, F k : ℕ):ℝ) := Nat.cast_le.mpr (h1.trans h2)
  rw [Nat.cast_add] at h4
  push_cast at h3 h4 ⊢
  linarith

end OracleCount.GridH1
