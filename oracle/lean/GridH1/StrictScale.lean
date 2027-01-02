module

public import GridH1.StrictVisits
public import GridH1.LevelTail

/-! Sum the energy levels with an optional lower bound on the length
cutoff. Short bins are charged at most logarithmically many times. -/
open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {lam : ℝ} {n G : ℕ}

/-- Both scales are large enough for one stopped cell to fit. -/
theorem pair_scales (hf : PosDens f g lam) {c c₀ r : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hcl : c ≤ c₀*lam) (hn : 0 < n) (hG : 0 < G)
    (hlo : (n:ℝ)^(1/3:ℝ) ≤ G) (hhi : G ≤ n^2)
    (hr : ∀ k : ℕ, cellLen c n G k ≤ r*2^k) :
    ∃ K : ℕ, (K:ℝ) ≤ 2*log ((1 + ∫ x in (0:ℝ)..1, g x ^ 2)/c) + 4*log n + 1 ∧
      ∀ B m t, GridSeq B G m t →
      ∑ j ∈ Finset.range (m-1), level g (c₀*lam/(G^2*n)) r G (t j) (t (j+2)) ≤
      ∑ k ∈ Finset.range K, (2*((posKnots B).image (stopCell g (cellLen c n G k))).card + 1) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hg1 : (1:ℝ) ≤ G := by exact_mod_cast hG
  let Γ := ∫ x in (0:ℝ)..1, g x ^ 2
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hq := criticalSize_pos hn hG
  have hq5 := criticalSize_pow (n := n) (G := G)
  let q := criticalSize n G
  have hq1 : 1 ≤ q := by
    have h2 := (cube_scale n).2.1
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) hq.le ?_
    rw [one_pow,show q^5 = _ from hq5,one_le_div hn']
    exact h2.le.trans (by gcongr)
  have h1 : 1 ≤ (1+Γ)/c := (one_le_div hc).mpr (by linarith)
  obtain ⟨K,hK,hK'⟩ := log_power (one_le_mul_of_one_le_of_one_le h1 hg1)
  refine ⟨K,?_,fun B m t s => ?_⟩
  · have ht := log_le_log hG' (by exact_mod_cast hhi : (G:ℝ) ≤ (n:ℝ)^2)
    rw [log_pow] at ht
    rw [log_mul (by positivity) hG'.ne'] at hK'
    change _ ≤ 2*log ((1+Γ)/c) + _ + _
    push_cast at ht
    linarith
  have hbig : 1+Γ ≤ c*q/G*2^K := by
    refine le_trans (b := c*1/G*2^K) ?_ (by gcongr)
    field_simp at hK ⊢
    linarith
  have scale (k : ℕ) : (c*q/G*2^k)^5 ≤ c₀*lam/(G^2*n)*32^k := by
    have h5 : c^5 ≤ c₀*lam := (pow_le_of_le_one hc.le hc1 (by norm_num : (5:ℕ) ≠ 0)).trans hcl
    calc _ = c^5*(q^5*32^k/G^5) := by
            rw [show (32:ℝ) = 2^5 by norm_num, ← pow_mul, mul_comm 5 k, pow_mul]; ring
      _ ≤ c₀*lam*(q^5*32^k/G^5) := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by rw [show q^5 = _ from hq5]; field_simp
  have hfit (a b : ℕ) (hab : a ≤ b) (hb : b ≤ G) : Fits g (c₀*lam/(G^2*n)) r G K a b := by
    have hx : (0:ℝ) ≤ (a:ℝ)/G := by positivity
    have hy : (b:ℝ)/G ≤ 1 := (div_le_one hG').mpr (by exact_mod_cast hb)
    obtain ⟨h1,h2⟩ := sq_mono hf.sq hx (grid_le G hab) hy
    have h3 := gridLen_nonneg (G := G) hab
    have h4 : gridLen G a b ≤ 1 := by rw [gridLen, sub_div]; linarith
    constructor
    · calc _ ≤ 1*Γ := mul_le_mul (pow_le_one₀ h3 h4) h2 h1 zero_le_one
        _ ≤ 1+Γ := by linarith
        _ ≤ (1+Γ)^5 := le_self_pow₀ (by linarith) (by norm_num)
        _ ≤ (c*q/G*2^K)^5 := pow_le_pow_left₀ (by linarith) hbig 5
        _ ≤ _ := scale K
    · exact (le_min h4 (h4.trans (by linarith : 1 ≤ c*q/G*2^K))).trans (hr K)
  calc _ ≤ ∑ j ∈ Finset.range (m-1), ((Finset.range K).filter fun k =>
        ¬ Fits g (c₀*lam/(G^2*n)) r G k (t j) (t (j+2))).card := by
        refine Finset.sum_le_sum fun j hj => level_card (hfit _ _ ?_ ?_)
        all_goals have hj' := Finset.mem_range.mp hj
        · exact s.le_of_le (by omega) (by omega)
        · have h4 := s.le_of_le (show j+2 ≤ m by omega) le_rfl
          rwa [s.last] at h4
    _ = ∑ k ∈ Finset.range K, ((Finset.range (m-1)).filter fun j =>
        ¬ Fits g (c₀*lam/(G^2*n)) r G k (t j) (t (j+2))).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hw : 0 < cellLen c n G k := lt_min one_pos (by positivity)
        refine unfit_le s hG hf.sq hw ((pow_le_pow_left₀ hw.le (min_le_right _ _) 5).trans
          (scale k)) ?_
        exact hr k

theorem strict_scales (hf : PosDens f g lam) {c c₀ : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hcl : c ≤ c₀*lam) (hn : 0 < n) (hG : 0 < G)
    (hlo : (n:ℝ)^(3/4:ℝ) ≤ G) (hhi : G ≤ n^2) :
    ∃ K : ℕ, (K:ℝ) ≤ 2*log ((1 + ∫ x in (0:ℝ)..1, g x ^ 2)/c) + 4*log n + 1 ∧
      ∀ B m t, GridSeq B G m t →
      ∑ j ∈ Finset.range (m-1), strictLev g lam c₀ n G (t j) (t (j+2)) ≤
      ∑ k ∈ Finset.range K, (2*((posKnots B).image (stopCell g (cellLen c n G k))).card + 1) := by
  refine pair_scales hf hc hc1 hcl hn hG
    ((rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num)).trans hlo)
    hhi (fun k => ?_)
  rw [one_mul]
  exact (min_le_left _ _).trans (one_le_pow₀ (by norm_num))

end OracleCount.GridH1
