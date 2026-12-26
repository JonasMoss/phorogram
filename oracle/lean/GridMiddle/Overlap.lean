module

public import GridMiddle.Visits

/-! Close the residual estimate for every fixed multiple of n^(8/9).
The auxiliary constants from the site supply are independent of l. -/

open MeasureTheory Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle
open GridFine

private theorem no_visits {n G : ℕ} {κ K L l ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hn : 0 < n) (hG : 0 < G) (hl : 32 ≤ l) (hk : 1 ≤ K)
    (hs : 16*K*((n:ℝ)^(1/3:ℝ))^2 ≤ G)
    (hq : K*criticalSize n G ≤ l^8*(n:ℝ)^(1/3:ℝ)) :
    FewVisits n G l κ K L ε := by
  let T := (n:ℝ)^(1/3:ℝ)
  let q := criticalSize n G
  let Q := window n G l
  let β := strip n G Q
  have ht : 0 < T := by unfold T; positivity
  have hnt : (n:ℝ) = T^3 := (cube_scale n).2.1
  have hq0 : 0 < q := criticalSize_pos hn hG
  have hq5 : q^5 = (G:ℝ)^3/n := criticalSize_pow
  have hk0 : 0 < K := by linarith
  have hl0 : 0 < l := by linarith
  have hQ : l^2*q ≤ Q := Nat.le_ceil _
  have hQ0 : (0:ℝ) < Q := lt_of_lt_of_le (by positivity) hQ
  have hb : 0 < β := by unfold β strip; positivity
  have hcut : K*((n:ℝ)/G) ≤ T*β^2 := by
    unfold β strip
    rcases min_choice ((n:ℝ)/G^2*(Q:ℝ)^2) (1/4) with e|e <;> rw [e]
    · calc K*((n:ℝ)/G) = (K*q)*(((n:ℝ)/G^2*q^2)^2) := by
             field_simp
             have h5 := (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mp hq5
             linarith only [h5]
           _ ≤ (l^8*T)*(((n:ℝ)/G^2*q^2)^2) := mul_le_mul_of_nonneg_right hq (sq_nonneg _)
           _ = T*((n:ℝ)/G^2*(l^2*q)^2)^2 := by ring
           _ ≤ _ := by gcongr
    · change 16*K*T^2 ≤ G at hs
      rw [hnt]
      field_simp
      linarith only [hs]
  have empty (v : ℝ) : ¬ residualHeight n G Q K v := by
    rintro ⟨r,p,hr,hr',hp,hp',hres⟩
    have hbr : (r:ℝ)*β ≤ 4 := (le_div_iff₀ hb).mp hr'
    have hs' : β^2*(r:ℝ)^2 ≤ 16 := by
      rw [← mul_pow,mul_comm]
      exact (pow_le_pow_left₀ (by positivity) hbr 2).trans_eq (by norm_num)
    exact hres.not_ge (calc
      K*((n:ℝ)/G)*r^2 ≤ T*β^2*r^2 := by gcongr
      _ ≤ 16*T := by linarith only [mul_le_mul_of_nonneg_left hs' ht.le])
  refine ⟨Set.univ,MeasurableSet.univ,by simpa using hε.le,?_⟩
  intro X _ B _ _ _ m g _ _
  have he : nearSites X B G m g (residualHeight n G Q K)
      (√((n:ℝ)/G)*√(Q:ℝ)) (L/T) = ∅ := by
    ext k
    simp [nearSites,okActive,empty]
  rw [he,Finset.card_empty,Nat.cast_zero]
  positivity

/-- Unconditional lower tail for any fixed multiplier of the old upper
endpoint. C bounds G⁹/n⁸ and may be chosen before the failure probability. -/
theorem grid_min_lower_overlap (C : ℕ) (hc : 1 ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, n^3 ≤ G^4 → G^9 ≤ C*n^8 →
      (iidLaw linearLaw n).real {X | gridMinCount G X < c*gridOrder n G} ≤ δ := by
  obtain ⟨κ,K,L,hκ,hK,_,hs⟩ := grid_min_lower_of_visits
  let l := max 32 (K*C)
  have hl : 32 ≤ l := le_max_left _ _
  obtain ⟨c,hc',hh⟩ := hs l hl δ hδ
  obtain ⟨N,hscale⟩ := middle_scale (by linarith : 6 ≤ l) (by linarith : 1 ≤ 16*K)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  refine ⟨c,hc',?_⟩
  filter_upwards [room_old,hh,ht.eventually_ge_atTop N,eventually_ge_atTop C] with n room hn hN hnC G hg hg'
  have hn0 : 0 < n := hc.trans hnC
  have hG : 0 < G := Nat.pos_of_ne_zero (by
    intro h
    rw [h] at hg
    exact (by positivity : 0 < n^3).not_ge (by simpa using hg))
  have hGn : G ≤ n := by
    refine le_of_pow_le_pow_left₀ (n := 9) (by norm_num) (by positivity) (hg'.trans ?_)
    exact (Nat.mul_le_mul_right _ hnC).trans_eq (by ring)
  have hsq : G^10 ≤ n^19 := (Nat.pow_le_pow_left hGn 10).trans (pow_le_pow_right₀ hn0 (by decide))
  let T := (n:ℝ)^(1/3:ℝ)
  have hnt : (n:ℝ) = T^3 := (cube_scale n).2.1
  have hg0 : (n:ℝ)^3 ≤ (G:ℝ)^4 := by exact_mod_cast hg
  have w := hscale n G T hN hnt (by rw [hnt] at hg0; convert hg0 using 1; ring)
    (room G hsq)
  refine hn G hg (room G hsq) (no_visits hκ (by positivity) hn0 hG hl hK w.sparse ?_)
  have ht0 : 0 < T := by unfold T; positivity
  have hq : criticalSize n G ≤ C*T := by
    refine le_of_pow_le_pow_left₀ (n := 15) (by norm_num) (by positivity) ?_
    have hu : (G:ℝ)^9 ≤ C*(n:ℝ)^8 := by exact_mod_cast hg'
    have hc15 : (C:ℝ) ≤ (C:ℝ)^15 := le_self_pow₀ (by exact_mod_cast hc) (by decide)
    rw [show 15 = 5*3 by decide,pow_mul,criticalSize_pow,div_pow,div_le_iff₀ (by positivity)]
    calc ((G:ℝ)^3)^3 = (G:ℝ)^9 := by ring
         _ ≤ C*(n:ℝ)^8 := hu
         _ ≤ (C:ℝ)^15*(n:ℝ)^8 := by gcongr
         _ = _ := by rw [hnt]; ring
  have hkl : K*C ≤ l^8 := (le_max_right _ _).trans (le_self_pow₀ (by linarith : 1 ≤ l) (by decide))
  exact (mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ K)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hkl ht0.le)

/-- Both mean bounds on the same fixed-multiplier extension. -/
theorem grid_order_overlap (C : ℕ) (hc : 1 ≤ C) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      n^3 ≤ G^4 → G^9 ≤ C*n^8 →
      c*gridOrder n G ≤ (∫ X, gridMinCount G X ∂iidLaw linearLaw n) ∧
      (∫ X, gridMinCount G X ∂iidLaw linearLaw n) ≤ D*gridOrder n G := by
  obtain ⟨c,hc',lower⟩ := grid_min_lower_overlap C hc (δ := 1/2) (by norm_num)
  obtain ⟨D,hD,N,upper⟩ := grid_min_upper_fine
  refine ⟨c/2,D,by positivity,hD,?_⟩
  filter_upwards [lower,eventually_ge_atTop (max N C)] with n hn hN G hg hg'
  obtain ⟨hnN,hnC⟩ := max_le_iff.mp hN
  constructor
  · rw [div_mul_eq_mul_div]
    exact mean_of_half (mul_nonneg hc'.le gridOrder_nonneg) (hn G hg hg')
  · refine upper n G hnN ?_ ?_
    · refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
      rw [← rpow_mul_natCast (by positivity)]
      norm_num
      exact_mod_cast hg
    · have hGn : G ≤ n := by
        refine le_of_pow_le_pow_left₀ (n := 9) (by norm_num) (by positivity) (hg'.trans ?_)
        exact (Nat.mul_le_mul_right _ hnC).trans_eq (by ring)
      exact_mod_cast hGn.trans (le_self_pow₀ (hc.trans hnC) (by decide : 2 ≠ 0))

end OracleCount.GridMiddle
