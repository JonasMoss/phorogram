module

public import PilotFine.Upper
public import GridH1.LevelTail

/-! # The sum of the levels of a pilot, with the first scales bounded by the number of bins

`level_tail` of `GridH1` for best fits to all pilots at once. -/

open MeasureTheory Set Filter Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotLower
open SharpRisk GridGeneral GridH1 PilotFine
variable {f g : ℝ → ℝ} {lam : ℝ}

set_option maxHeartbeats 800000 in
theorem pilot_tail (hf : PosDens f g lam) {E R : ℝ} (hE : 1 ≤ E) (hR : 0 ≤ R) :
    ∃ c A L : ℝ, 0 < c ∧ 0 ≤ A ∧ 0 ≤ L ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (n:ℝ)^(1/3:ℝ) ≤ 2^d →
    (2:ℝ)^d ≤ 2*(n:ℝ)^(1/3:ℝ) → ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) → G ≤ n →
    1 ≤ c*criticalSize n G → ∀ φ, SqInt φ → ∫ x in (0:ℝ)..1, φ x ^ 2 ≤ R →
    ∃ (K : ℕ) (V : ℕ → (Fin n → ℝ) → ℝ),
      (K:ℝ) ≤ L*√((n:ℝ)^(1/3:ℝ)) ∧ (∀ k, Integrable (V k) (iidLaw (densLaw f) n)) ∧
      (∀ k X, 0 ≤ V k X) ∧ (∀ k, ∫ X, V k X ∂iidLaw (densLaw f) n ≤
        A*(gridOrder n G/c*(1/√((2:ℝ)^k)) + √((n:ℝ)^(1/3:ℝ)))) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ a : ℕ → ℝ, ∑ i ∈ Finset.range (2^d), a i ^ 2 ≤ R*2^d →
        ∀ p, Continuous p → SlopeBound (fun x => φ x + blockFun d a x) p →
        ∀ B, GridFit p X G B → ∀ m t, GridSeq B G m t → ∀ k₀ : ℕ,
        ((∑ j ∈ Finset.range (m-1),
          lev (fun x => φ x + blockFun d a x) lam 1 n G (t j) (t (j+2)) : ℕ):ℝ) ≤
          k₀*(2*m+1) + ∑ k ∈ Finset.Ico k₀ K, (2*V k X + 1) := by
  have hlam := hf.pos
  have hlam1 := hf.lam_le_one
  obtain ⟨A, hA, hvis⟩ := pilot_visit hf E hR
  let Γ := 4*R
  have hΓ : 0 ≤ Γ := by positivity
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (1+Γ) (show (1:ℝ) < 2 by norm_num)
  have hE0 : 0 < E := by linarith
  have hD : 1 ≤ E^2 := one_le_pow₀ hE
  let c := lam/E^2
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 := (div_le_one (by positivity)).mpr (hlam1.trans hD)
  have hcD : c*E^2 ≤ 1*lam := by rw [one_mul]; unfold c; exact le_of_eq (by field_simp)
  refine ⟨c, A, L+13, hc, hA, by positivity, ?_⟩
  filter_upwards [hvis, eventually_ge_atTop 1] with n hvis hn1 d hd hd' G hG hGn hGle' hcq φ hφ hφR
  obtain ⟨-, hn, -⟩ := cube_scale n
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hT1 : 1 ≤ (n:ℝ)^(1/3:ℝ) := one_le_rpow hn1' (by norm_num)
  have hG1 : (1:ℝ) ≤ G := by linarith
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  have hvis := hvis d hd hd' G hG0 hGn φ hφ hφR
  have htie := critical_tie_mul hE hn1 hG0 hGn
  set T := (n:ℝ)^(1/3:ℝ)
  have hT' : 0 < T := by linarith
  have hGle : (G:ℝ) ≤ n := by exact_mod_cast hGle'
  obtain ⟨p, hp1, hp2⟩ := log_power hG1
  let K := L+p
  have hK : (1+Γ)*G ≤ 2^K := by
    unfold K; rw [pow_add]; gcongr
  have hw (k : ℕ) := cellLen_allowed_mul hc hc1 hD hcD hn1 hG0 htie k
  have hv (k : ℕ) := hvis (cellLen c n G k) (hw k).1 (min_le_left _ _)
  choose V hV hV0 hVm hVa using hv
  refine ⟨K, V, ?_, hV, hV0, fun k => (hVm k).trans (mul_le_mul_of_nonneg_left
    (cell_term hc hc1 hn1 hG0 hT' hn k) hA), ?_⟩
  · have h1 : log G ≤ log n := log_le_log hG' hGle
    have h2 : 1 ≤ √T := one_le_sqrt.mpr hT1
    have h3 : log n = 6*log √T := by
      rw [log_sqrt hT'.le, hn, log_pow]; push_cast; ring
    have h4 := log_le_sub_one_of_pos (show 0 < √T by linarith)
    have h5 : (0:ℝ) ≤ L := Nat.cast_nonneg L
    unfold K; push_cast
    nlinarith
  filter_upwards [ae_all_iff.mpr hVa] with X hXV a ha p hp hs B hB m t s k₀
  let ψ (x : ℝ) := φ x + blockFun d a x
  let F (k : ℕ) := 2*((posKnots B).image (stopCell ψ (cellLen c n G k))).card + 1
  have hKψ : (1 + ∫ x in (0:ℝ)..1, ψ x ^ 2)*G ≤ 2^K := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hG'.le) hK
    have h1 := sq_add_le hφ (blockFun_sqInt d a) (zero_le_one (α := ℝ))
    have h2 := blockFun_mean ha
    change 1 + ∫ x in (0:ℝ)..1, (φ x + blockFun d a x)^2 ≤ 1 + 4*R
    linarith
  have h1 : ∑ j ∈ Finset.range (m-1), lev ψ lam 1 n G (t j) (t (j+2)) ≤
      ∑ k ∈ Finset.range K, F k :=
    lev_sum_sq (hφ.add (blockFun_sqInt d a)) s hc hc1 hD hcD hn1 hG0 htie hcq hKψ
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
      (f := stopCell ψ (cellLen c n G k))).trans (posKnots_card s)
    simp only [F]; omega
  have h3 : ((∑ k ∈ Finset.Ico k₀ K, F k : ℕ):ℝ) ≤ ∑ k ∈ Finset.Ico k₀ K, (2*V k X + 1) := by
    push_cast [F]
    exact Finset.sum_le_sum fun k _ => by linarith [hXV k a ha p hp hs B hB]
  have h4 : ((∑ j ∈ Finset.range (m-1), lev ψ lam 1 n G (t j) (t (j+2)) : ℕ):ℝ) ≤
      ((k₀*(2*m+1) + ∑ k ∈ Finset.Ico k₀ K, F k : ℕ):ℝ) := Nat.cast_le.mpr (h1.trans h2)
  rw [Nat.cast_add] at h4
  push_cast at h3 h4 ⊢
  linarith

end OracleCount.PilotLower
