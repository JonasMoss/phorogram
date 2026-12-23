module

public import AlmostSure.LocalLoss
public import AlmostSure.MomentMajorant
import AlmostSure.FewMoving
import Mathlib.Tactic

/-! # The tail of the count in one block (Lemma 7)

All states of a block have a count of at most a tail variable plus 24T times their cost. The density
is the one of `exists_local`. It grows linearly next to the block, so only points within distance
3√(ℓ/T) can be close to the block in time. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f g F G : ℝ → ℝ} {a ℓ M T q ϱ D v : ℝ} {n : ℕ}

/-- Points close in time to the block are close to it. -/
theorem local_near (hF : Dens F G) (hℓ : 0 < ℓ) (hT : 0 < T) (hϱ : 0 < ϱ) (hϱℓ : ϱ ≤ ℓ/4)
    (hϱ2 : ϱ^2 = 9*(ℓ/T)) (h1 : ∀ x ≤ 1/2, 1/4*min 1 ((1/2-x)/(ℓ/4)) ≤ F x)
    (h2 : ∀ x, 1/2+ℓ ≤ x → 1/4*min 1 ((x-(1/2+ℓ))/(ℓ/4)) ≤ F x) :
    SharpCount.Near F T (Ico (1/2) (1/2+ℓ)) (Ioc (1/2-ϱ) (1/2+ℓ+ϱ)) := by
  have hmono {x y : ℝ} (h : x ≤ y) : prim F x ≤ prim F y := by
    have := prim_lower hF.cont h fun t _ => hF.nonneg t
    linarith
  have hh : 0 < ℓ/4 := by linarith
  have hlow {u : ℝ} (hu : ϱ/2 ≤ u) : ϱ/(2*ℓ) ≤ 1/4*min 1 (u/(ℓ/4)) := by
    have h3 : 2*ϱ/ℓ ≤ min 1 (u/(ℓ/4)) := by
      refine le_min ?_ ?_
      · rw [div_le_one hℓ]; linarith
      · rw [div_le_div_iff₀ hℓ hh]; nlinarith
    calc ϱ/(2*ℓ) = 1/4*(2*ϱ/ℓ) := by field_simp; ring
      _ ≤ _ := by linarith
  have hgain : 1/T < ϱ/(2*ℓ)*(ϱ/2) := by
    have : ϱ/(2*ℓ)*(ϱ/2) = 9/4*(1/T) := by
      rw [show ϱ/(2*ℓ)*(ϱ/2) = ϱ^2/(4*ℓ) by ring, hϱ2]; field_simp
    rw [this]
    have := one_div_pos.mpr hT
    linarith
  intro x hx y hy hxy
  obtain ⟨⟨x1, x2⟩, -⟩ := hx
  have hxy' := abs_le.mp hxy
  constructor
  · by_contra h
    push Not at h
    have h3 := prim_lower hF.cont (u := 1/2-ϱ) (v := 1/2-ϱ/2) (m := ϱ/(2*ℓ)) (by linarith)
      fun t ht => (hlow (by linarith [ht.2])).trans (h1 t (by linarith [ht.2]))
    rw [show 1/2-ϱ/2-(1/2-ϱ) = ϱ/2 by ring] at h3
    have h4 := hmono h
    have h5 := hmono (show 1/2-ϱ/2 ≤ x by linarith)
    linarith
  · by_contra h
    push Not at h
    have h3 := prim_lower hF.cont (u := 1/2+ℓ+ϱ/2) (v := 1/2+ℓ+ϱ) (m := ϱ/(2*ℓ)) (by linarith)
      fun t ht => (hlow (by linarith [ht.1])).trans (h2 t (by linarith [ht.1]))
    rw [show 1/2+ℓ+ϱ-(1/2+ℓ+ϱ/2) = ϱ/2 by ring] at h3
    have h4 := hmono h.le
    have h5 := hmono (show x ≤ 1/2+ℓ+ϱ/2 by linarith)
    linarith

/-- The squared slope near the block. -/
theorem local_slope (hD : Dens f g) (hF : Dens F G) (hϱ : 0 ≤ ϱ) (hv : 0 ≤ v) (hvℓ : 3*v ≤ ℓ)
    (h : ∀ x, G x ^ 2 ≤ (Ioc (1/2) (1/2+ℓ)).indicator (fun x => g (x + (a-1/2)) ^ 2) x +
      (Ioc (1/2) (1/2+ℓ))ᶜ.indicator (fun _ => D) x) :
    (∫ x in 1/2-ϱ-3*v..1/2+3*v, G x^2) + (∫ x in 1/2+ℓ-3*v..1/2+ℓ+ϱ+3*v, G x^2) ≤
      2*(∫ x in a..a+ℓ, g x^2) + 2*D*(ϱ+3*v) := by
  have hs (x y : ℝ) : IntervalIntegrable (fun t => g (t + (a-1/2)) ^ 2) volume x y := by
    simpa using (hD.sq (x+(a-1/2)) (y+(a-1/2))).comp_add_right (a-1/2)
  have hin {c d : ℝ} (hcd : c ≤ d) (hc : 1/2 ≤ c) (hd : d ≤ 1/2+ℓ) :
      (∫ x in c..d, G x^2) ≤ ∫ x in a..a+ℓ, g x^2 := by
    have e : (∫ x in (1/2:ℝ)..1/2+ℓ, g (x+(a-1/2))^2) = ∫ x in a..a+ℓ, g x^2 := by
      rw [intervalIntegral.integral_comp_add_right (fun t => g t^2)]
      congr 1 <;> ring
    rw [← e]
    refine le_trans ?_ (intervalIntegral.integral_mono_interval hc hcd hd
      (ae_of_all _ fun _ => sq_nonneg _) (hs _ _))
    rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hcd]
    refine setIntegral_mono_on (hF.sq c d).1 (hs c d).1 measurableSet_Ioc fun x hx => ?_
    have hx' : x ∈ Ioc (1/2) (1/2+ℓ) := ⟨hc.trans_lt hx.1, hx.2.trans hd⟩
    have := h x
    rwa [indicator_of_mem hx', indicator_of_notMem (notMem_compl_iff.mpr hx'), add_zero] at this
  have hout {c d : ℝ} (hcd : c ≤ d) (hd : d ≤ 1/2 ∨ 1/2+ℓ ≤ c) :
      (∫ x in c..d, G x^2) ≤ D*(d-c) := by
    have e : (∫ _ in c..d, D) = D*(d-c) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← e, intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hcd]
    refine setIntegral_mono_on (hF.sq c d).1 (intervalIntegrable_const (c := D)).1
      measurableSet_Ioc fun x hx => ?_
    have hx' : x ∉ Ioc (1/2) (1/2+ℓ) := fun h' => by
      rcases hd with hd | hd
      · linarith [hx.2, h'.1]
      · linarith [hx.1, h'.2]
    have := h x
    rwa [indicator_of_notMem hx', indicator_of_mem (mem_compl hx'), zero_add] at this
  rw [← intervalIntegral.integral_add_adjacent_intervals (hF.sq (1/2-ϱ-3*v) (1/2))
      (hF.sq (1/2) (1/2+3*v)),
    ← intervalIntegral.integral_add_adjacent_intervals (hF.sq (1/2+ℓ-3*v) (1/2+ℓ))
      (hF.sq (1/2+ℓ) (1/2+ℓ+ϱ+3*v))]
  have h1 := hout (c := 1/2-ϱ-3*v) (d := 1/2) (by linarith) (.inl le_rfl)
  have h2 := hin (c := 1/2) (d := 1/2+3*v) (by linarith) le_rfl (by linarith)
  have h3 := hin (c := 1/2+ℓ-3*v) (d := 1/2+ℓ) (by linarith) (by linarith) le_rfl
  have h4 := hout (c := 1/2+ℓ) (d := 1/2+ℓ+ϱ+3*v) (by linarith) (.inr le_rfl)
  rw [show 1/2-(1/2-ϱ-3*v) = ϱ+3*v by ring] at h1
  rw [show 1/2+ℓ+ϱ+3*v-(1/2+ℓ) = ϱ+3*v by ring] at h4
  linarith

/-- The mean size of the majorant is of order T²ℓ. -/
theorem local_size (hF : Dens F G) (hFM : ∀ x, F x ≤ M+4) (hM : 0 ≤ M) (hT : 0 < T)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1/4) (hT5 : 1 ≤ ℓ^5*T) (hϱ : 0 ≤ ϱ) (hϱℓ : ϱ ≤ ℓ/4) {Γ : ℝ}
    (hG : (∫ x in (0:ℝ)..1, |G x|) ≤ Γ + 2*(M+4)) :
    T^2*((∫ x in Ioc 0 1 ∩ Ioc (1/2-ϱ) (1/2+ℓ+ϱ), F x) +
      volume.real (Ioc 0 1 ∩ Pos F (Ioc (1/2-ϱ) (1/2+ℓ+ϱ)))) +
      T*√T*√(√T)*((∫ x in (0:ℝ)..1, |G x|) + 1) ≤ (4*M+19+Γ)*(T^2*ℓ) := by
  have e : Ioc (0:ℝ) 1 ∩ Ioc (1/2-ϱ) (1/2+ℓ+ϱ) = Ioc (1/2-ϱ) (1/2+ℓ+ϱ) :=
    inter_eq_self_of_subset_right (Ioc_subset_Ioc (by linarith) (by linarith))
  have h1 : (∫ x in Ioc 0 1 ∩ Ioc (1/2-ϱ) (1/2+ℓ+ϱ), F x) ≤ (M+4)*(2*ℓ) := by
    rw [e, ← intervalIntegral.integral_of_le (by linarith)]
    have h2 := intervalIntegral.integral_mono_on (μ := volume)
      (show 1/2-ϱ ≤ 1/2+ℓ+ϱ by linarith) (hF.cont.intervalIntegrable _ _)
      (intervalIntegrable_const (c := M+4)) fun x _ => hFM x
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have h2 : volume.real (Ioc 0 1 ∩ Pos F (Ioc (1/2-ϱ) (1/2+ℓ+ϱ))) ≤ 2*ℓ := by
    have h3 : Ioc 0 1 ∩ Pos F (Ioc (1/2-ϱ) (1/2+ℓ+ϱ)) ⊆ Ioc (1/2-ϱ) (1/2+ℓ+ϱ) :=
      fun x hx => hx.2.1
    refine (measureReal_mono h3 measure_Ioc_lt_top.ne).trans ?_
    rw [Real.volume_real_Ioc_of_le (by linarith)]
    linarith
  have h3 : T*√T*√(√T) ≤ T^2*ℓ := by
    set y := √(√T) with hy
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    have y2 : √T = y^2 := (Real.sq_sqrt (Real.sqrt_nonneg T)).symm
    have y4 : T = y^4 := by
      rw [show y^4 = (y^2)^2 by ring, ← y2, Real.sq_sqrt hT.le]
    have h4 : 1 ≤ y*ℓ := by
      by_contra h5
      push Not at h5
      have h6 : (y*ℓ)^4 < 1 := pow_lt_one₀ (by positivity) h5 (by norm_num)
      have h7 : ℓ^5*T ≤ (y*ℓ)^4 := by
        rw [mul_pow, ← y4, show ℓ^5*T = ℓ*(T*ℓ^4) by ring]
        exact mul_le_of_le_one_left (by positivity) (by linarith)
      linarith
    rw [y2]
    calc T*y^2*y = T*y^3*1 := by ring
      _ ≤ T*y^3*(y*ℓ) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = T*y^4*ℓ := by ring
      _ = T^2*ℓ := by rw [← y4]; ring
  have h4 : 0 ≤ (∫ x in (0:ℝ)..1, |G x|) :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => abs_nonneg _
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg T)
  have h6 := mul_le_mul h3 (add_le_add hG (le_refl (1:ℝ))) (by linarith) (by positivity)
  linarith

/-- **Lemma 7** for the moved density. -/
theorem local_tail : ∃ C : ℕ → ℝ, (∀ r, 0 < C r) ∧ ∀ (f g F G : ℝ → ℝ) (M a ℓ T q : ℝ) (n : ℕ),
    Dens f g → Dens F G → 0 ≤ M → (∀ x, F x ≤ M+4) →
    (∀ x ≤ 1/2, 1/4*min 1 ((1/2-x)/(ℓ/4)) ≤ F x) →
    (∀ x, 1/2+ℓ ≤ x → 1/4*min 1 ((x-(1/2+ℓ))/(ℓ/4)) ≤ F x) →
    (∫ x in (0:ℝ)..1, |G x|) ≤ (∫ x in (0:ℝ)..1, |g x|) + 2*(M+4) →
    (∀ x, G x ^ 2 ≤ (Ioc (1/2) (1/2+ℓ)).indicator (fun x => g (x + (a-1/2)) ^ 2) x +
        (Ioc (1/2) (1/2+ℓ))ᶜ.indicator (fun _ => (4*(M+4)/ℓ)^2) x) →
    0 < ℓ → ℓ ≤ 1/4 → 144 ≤ ℓ*T → 1 ≤ ℓ^5*T → (n:ℝ) = T^3 → 1 ≤ q →
    ∀ (r : ℕ) (E : Set (Fin n → ℝ)), (∀ X ∈ E, RegAt F n (1/T) q (draw n X)) →
      (iidLaw (densLaw F) n).real {X | ∃ s, IsState (draw n X) (1/2) (1/2+ℓ) True True s ∧
        ((∫ x in (0:ℝ)..1, |g x|) + 27648*(M+4)^2 + 4*M + 475) *
            (q*(T^2*ℓ) + T^2*∫ x in a..a+ℓ, g x^2) +
          24*T*stateCost F n (draw n X) (1/2) (1/2+ℓ) s < (occ (draw n X) s.bins).card} ≤
        (C r/q)^r + (iidLaw (densLaw F) n).real Eᶜ := by
  obtain ⟨C, hC, main⟩ := thin_majorant_tail
  refine ⟨C, hC, fun f g F G M a ℓ T q n hD hF hM hFM hl hr hG hG2 hℓ hℓ1 hℓT hT5 hnT hq r E
    hE => ?_⟩
  have := hF.prob
  have hT : 576 ≤ T := by nlinarith
  have hT0 : 0 < T := by linarith
  have hn : 0 < n := by
    have : (0:ℝ) < n := by rw [hnT]; positivity
    exact_mod_cast this
  set Γ := ∫ x in (0:ℝ)..1, |g x|
  have hΓ0 : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => abs_nonneg _
  set S := ∫ x in a..a+ℓ, g x^2 with hS
  have hS0 : 0 ≤ S := intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
  -- the width
  set y := √(ℓ*T) with hy
  have hy2 : y^2 = ℓ*T := Real.sq_sqrt (by positivity)
  have hy12 : 12 ≤ y := Real.le_sqrt_of_sq_le (by linarith)
  let ϱ := 3*y/T
  have hϱ : 0 < ϱ := by positivity
  have hϱT : ϱ*T = 3*y := div_mul_cancel₀ _ hT0.ne'
  have hϱℓ : ϱ ≤ ℓ/4 := by
    rw [div_le_iff₀ hT0]; nlinarith
  have hϱ2 : ϱ^2 = 9*(ℓ/T) := by
    simp only [ϱ]
    rw [div_pow, mul_pow, hy2]; field_simp; ring
  have hv : 0 < 1/T := one_div_pos.mpr hT0
  have hvT : 1/T*T = 1 := one_div_mul_cancel hT0.ne'
  have hvℓ : 3*(1/T) ≤ ℓ := by
    rw [mul_one_div, div_le_iff₀ hT0]; linarith
  have hv1 : 3*(1/T) ≤ 1/16 := by
    rw [mul_one_div, div_le_iff₀ hT0]; linarith
  obtain ⟨V, -, hV, hV'⟩ := main F G hF n T (by linarith) hnT 1 one_pos le_rfl _ _
    measurableSet_Ioc (local_near hF hℓ hT0 hϱ hϱℓ hϱ2 hl hr)
  have hQ := local_size hF hFM hM hT0 hℓ hℓ1 hT5 hϱ.le hϱℓ hG
  have h1 := hV r q ((4*M+19+Γ)*(T^2*ℓ)) (by linarith) (by positivity) hQ
  rw [one_pow, one_mul] at h1
  -- the loss
  have h2 := local_slope hD hF hϱ.le hv.le hvℓ hG2
  have h3 : 9*n*(1/T)^2*((∫ x in 1/2-ϱ-3*(1/T)..1/2+3*(1/T), G x^2) +
      ∫ x in 1/2+ℓ-3*(1/T)..1/2+ℓ+ϱ+3*(1/T), G x^2) ≤ 18*T*S + 1152*(M+4)^2*(ℓ*T) := by
    have e1 : 9*n*(1/T)^2 = 9*T := by rw [hnT]; field_simp
    rw [e1]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    have e2 : 9*T*(2*S + 2*(4*(M+4)/ℓ)^2*(ϱ+3*(1/T))) =
        18*T*S + 288*(M+4)^2*((ϱ*T+3*(1/T*T))/ℓ^2) := by field_simp; ring
    rw [e2, hϱT, hvT]
    have h4 : (3*y+3*1)/ℓ^2 ≤ 4*(ℓ*T) := by
      rw [div_le_iff₀ (by positivity)]
      have h5 : 1 ≤ ℓ^2*y := by
        by_contra h6
        push Not at h6
        have h7 : (ℓ^2*y)^2 < 1 := pow_lt_one₀ (by positivity) h6 (by norm_num)
        rw [mul_pow, hy2] at h7
        linarith [show (ℓ^2)^2*(ℓ*T) = ℓ^5*T by ring]
      have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ y by linarith)
      have h7 : y*(ℓ^2*y) = ℓ*T*ℓ^2 := by rw [← hy2]; ring
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 288*(M+4)^2 by positivity)
    linarith
  -- the event
  have h4 : {X | ∃ s, IsState (draw n X) (1/2) (1/2+ℓ) True True s ∧
        (Γ + 27648*(M+4)^2 + 4*M + 475) * (q*(T^2*ℓ) + T^2*S) +
          24*T*stateCost F n (draw n X) (1/2) (1/2+ℓ) s < (occ (draw n X) s.bins).card} ≤ᵐ[
      iidLaw (densLaw F) n] {X | q*((4*M+19+Γ)*(T^2*ℓ)) ≤ V X} ∪ Eᶜ := by
    filter_upwards [hV', hF.reg n] with X hX hXr ⟨s, hs, hlt⟩
    by_cases hXE : X ∈ E
    swap
    · exact .inr hXE
    refine .inl ?_
    by_contra hVX
    have hVX' : V X < q*((4*M+19+Γ)*(T^2*ℓ)) := not_le.mp hVX
    obtain ⟨B, hB, hsB, h5⟩ := state_loss hF hn hv (hE X hXE) (by linarith) hs hϱ.le
      (by linarith) (by linarith)
    have h6 := occ_le_ups (a := 1/2) (b := 1/2+ℓ) hB hsB hXr fun e he => by
      have := hs.part.proper e he
      exact ⟨hs.le_left.trans this.1, this.2.2.trans hs.le_right⟩
    have h6' : ((occ (draw n X) s.bins).card:ℝ) ≤ ups X B (Ico (1/2) (1/2+ℓ)) := by
      exact_mod_cast h6
    have h7 := hX B hB
    rw [inter_eq_self_of_subset_right (Ioc_subset_Ioc (by linarith) (by linarith)),
      ← intervalIntegral.integral_of_le (by linarith), mul_one] at h7
    have h8 : q*(2*(ϱ/(1/T))+14) ≤ q*(ℓ*T) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [div_div_eq_mul_div, div_one, hϱT]
      nlinarith
    have h9 := mul_le_mul_of_nonneg_left (h5.trans (add_le_add (add_le_add le_rfl h8) h3))
      (show 0 ≤ 24*T by positivity)
    have hTℓ : 0 ≤ T^2*ℓ := by positivity
    have hTS : 0 ≤ T^2*S := by positivity
    have k1 : (M+4)^2*(T^2*ℓ) ≤ (M+4)^2*(q*(T^2*ℓ)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hTℓ hq) (sq_nonneg _)
    have k2 : 0 ≤ (Γ + 27648*(M+4)^2 + 4*M + 43)*(T^2*S) := by positivity
    have k3 : 0 ≤ q*(T^2*ℓ) := by positivity
    linarith
  have h5 : (iidLaw (densLaw F) n).real {X | ∃ s, IsState (draw n X) (1/2) (1/2+ℓ) True True s ∧
        (Γ + 27648*(M+4)^2 + 4*M + 475) * (q*(T^2*ℓ) + T^2*S) +
          24*T*stateCost F n (draw n X) (1/2) (1/2+ℓ) s < (occ (draw n X) s.bins).card} ≤
      (iidLaw (densLaw F) n).real ({X | q*((4*M+19+Γ)*(T^2*ℓ)) ≤ V X} ∪ Eᶜ) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h4)
  exact h5.trans ((measureReal_union_le _ _).trans (add_le_add h1 le_rfl))

end OracleCount.AlmostSure
