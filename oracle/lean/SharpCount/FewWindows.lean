module

public import SharpCount.WindowChoice
public import SharpCount.WindowLoss

/-! # Few windows (the corollary of Lemma 2)

Section 3.2 of `oracle/notes/sharp-count-lean.md`. If the energy of the curve is at most ΛT, then
any choice of at most ςT unit windows contains at most C ς^{1/16} T² up-crossings in the mean. The
choice may depend on the data and on the curve. The same holds for the tube mass. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {T b t₀ t₁ w x h L : ℝ}

/-- The total of the four terms in the proof. The cells have length b in time TF. -/
theorem choice_total {C Λ R N : ℝ} (hT : 0 < T) (hw : 0 < w) (hw1 : w ≤ 1) (hC : 0 ≤ C)
    (hΛ : 1 ≤ Λ) (hb : 0 < b) (hb1 : b ≤ w^8) (hb2 : w^8 ≤ 2*b) (hR : R = T*√b) (hN : N ≤ T/b) :
    R*(w^16*T*(3/b)*(1/w^4) + (N*C)/(1/w^4)^3 + C*(1/w^3)*(Λ*T) + (N*C)/(1/w^3)^2) ≤
      (6 + 5*C)*Λ*w*T^2 := by
  have hs : √b ≤ w^4 := Real.sqrt_le_iff.mpr ⟨by positivity, by rw [← pow_mul]; exact hb1⟩
  have hs0 : 0 < √b := Real.sqrt_pos.mpr hb
  have hsq : √b*√b = b := Real.mul_self_sqrt hb.le
  have hs2 : w^4 ≤ 2*√b := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have h1 : R ≤ T*w^4 := by rw [hR]; gcongr
  have h2 : R/b ≤ 2*T/w^4 := by
    rw [hR, div_le_div_iff₀ hb (by positivity)]
    calc T*√b*w^4 ≤ T*√b*(2*√b) := by gcongr
      _ = 2*T*(√b*√b) := by ring
      _ = _ := by rw [hsq]
  have hRN : R*N ≤ 2*T^2/w^4 := by
    calc R*N ≤ R*(T/b) := by gcongr
      _ = R/b*T := by ring
      _ ≤ 2*T/w^4*T := by gcongr
      _ = _ := by ring
  have e1 : R*(w^16*T*(3/b)*(1/w^4)) ≤ 6*w^8*T^2 := by
    calc _ = R/b*(3*w^12*T) := by field_simp
      _ ≤ 2*T/w^4*(3*w^12*T) := by gcongr
      _ = _ := by field_simp; ring
  have e2 : R*((N*C)/(1/w^4)^3) ≤ 2*C*w^8*T^2 := by
    calc _ = R*N*(C*w^12) := by field_simp
      _ ≤ 2*T^2/w^4*(C*w^12) := by gcongr
      _ = _ := by field_simp
  have e3 : R*(C*(1/w^3)*(Λ*T)) ≤ C*Λ*w*T^2 := by
    calc _ ≤ T*w^4*(C*(1/w^3)*(Λ*T)) := by gcongr
      _ = _ := by field_simp
  have e4 : R*((N*C)/(1/w^3)^2) ≤ 2*C*w^2*T^2 := by
    calc _ = R*N*(C*w^6) := by field_simp
      _ ≤ 2*T^2/w^4*(C*w^6) := by gcongr
      _ = _ := by field_simp
  have p8 : w^8 ≤ w := pow_le_of_le_one hw.le hw1 (by norm_num)
  have p2 : w^2 ≤ w := pow_le_of_le_one hw.le hw1 (by norm_num)
  have hT2 : 0 ≤ T^2 := sq_nonneg T
  have f1 : 6*w^8*T^2 ≤ 6*Λ*w*T^2 := by
    refine mul_le_mul_of_nonneg_right ?_ hT2
    nlinarith
  have f2 : 2*C*w^8*T^2 ≤ 2*C*Λ*w*T^2 := by
    refine mul_le_mul_of_nonneg_right ?_ hT2
    have : w^8 ≤ Λ*w := p8.trans (le_mul_of_one_le_left hw.le hΛ)
    nlinarith
  have f4 : 2*C*w^2*T^2 ≤ 2*C*Λ*w*T^2 := by
    refine mul_le_mul_of_nonneg_right ?_ hT2
    have : w^2 ≤ Λ*w := p2.trans (le_mul_of_one_le_left hw.le hΛ)
    nlinarith
  rw [mul_add, mul_add, mul_add]
  calc _ ≤ 6*Λ*w*T^2 + 2*C*Λ*w*T^2 + C*Λ*w*T^2 + 2*C*Λ*w*T^2 := by
        linarith
    _ = _ := by ring

/-- Few windows at one sample size, on the interval of probability times from t₀ to t₁. -/
theorem few_windows_at : ∃ C : ℝ, 0 < C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (T : ℝ), 2 ≤ T →
    (n:ℝ) = T^3 → ∀ t₀ t₁ w Λ : ℝ, 0 ≤ t₀ → t₁ ≤ 1 → 0 < w → w ≤ 1 → 1 ≤ Λ →
    w^8 ≤ (t₁-t₀)*T → 2/T^2 ≤ w^8 →
    ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧ Integrable V (iidLaw (densLaw f) n) ∧
      (∫ X, V X ∂iidLaw (densLaw f) n) ≤ C*Λ*w*T^2 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        HasEnergyOn (timeCurve f X B T) t₀ t₁ (Λ*T) → ∀ S : Finset ℝ, (S.card:ℝ) ≤ w^16*T →
        upsTime f X B (chosen T S ∩ Ioc t₀ t₁) ≤ V X ∧
        ∀ a, 1/T ≤ a → tubeTime a T f X B (chosen T S ∩ Ioc t₀ t₁) ≤ V X := by
  obtain ⟨C, hC, hwin⟩ := window_charge
  refine ⟨6 + 5*C, by linarith, ?_⟩
  intro f g hD n T hT hn t₀ t₁ w Λ h0 h1 hw hw1 hΛ hlen hsmall
  have hT0 : 0 < T := by linarith
  have := hD.prob
  obtain ⟨N, h, hh, hNh, hb1, hb2⟩ := exists_cells hT0 (by positivity : 0 < w^8) hlen
  have hTh : 0 < T*h := by positivity
  have hw8 : w^8 ≤ 1 := pow_le_one₀ hw.le hw1
  have hnh : (n:ℝ)*h = T^2*(T*h) := by rw [hn]; ring
  have hnh1 : 1 ≤ (n:ℝ)*h := by
    rw [hnh]
    rw [div_le_iff₀ (by positivity)] at hsmall
    nlinarith [mul_le_mul_of_nonneg_right hb2 (sq_nonneg T)]
  have hh2 : h ≤ 1/2 := by nlinarith
  have hend (j : ℕ) (hj : j < N) : t₀+j*h+h ≤ 1 := by
    have : (j:ℝ) + 1 ≤ N := by exact_mod_cast hj
    nlinarith
  have hex (j : ℕ) (hj : j < N) := hwin f g hD n T hT0 hn (t₀+j*h) h (by positivity) hh
    (hend j hj) hh2 hnh1
  choose! Q U _ _ hpos hQ hU hU1 _ _ hall using hex
  let R := √((n:ℝ)*h)
  let D := w^16*T*(3/(T*h))
  let y := 1/w^4
  let A := 1/w^3
  have hA : 1 ≤ A := by
    unfold A; rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ hw.le hw1
  have hy : 0 < y := by unfold y; positivity
  have hD0 : 0 ≤ D := by unfold D; positivity
  let V₀ (X : Fin n → ℝ) := R*(D*y + (∑ j ∈ Finset.range N, Q j X^4)/y^3 + C*A*(Λ*T) +
    (∑ j ∈ Finset.range N, U j X)/A^2)
  have hQi (j) (hj : j ∈ Finset.range N) := hQ j (Finset.mem_range.mp hj) 4 (by norm_num)
  have i1 : Integrable (fun X => ∑ j ∈ Finset.range N, Q j X^4) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun j hj => (hQi j hj).1
  have i2 : Integrable (fun X => ∑ j ∈ Finset.range N, U j X) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun j hj => hU j (Finset.mem_range.mp hj)
  have i3 := ((integrable_const (μ := iidLaw (densLaw f) n) (D*y)).add (i1.div_const (y^3))).add
    (integrable_const (C*A*(Λ*T)))
  have hVi : Integrable V₀ (iidLaw (densLaw f) n) := (i3.add (i2.div_const (A^2))).const_mul R
  have m1 : (∫ X, ∑ j ∈ Finset.range N, Q j X^4 ∂iidLaw (densLaw f) n) ≤ N*C := by
    rw [integral_finsetSum _ fun j hj => (hQi j hj).1]
    exact (Finset.sum_le_sum fun j hj => (hQi j hj).2).trans (by simp)
  have m2 : (∫ X, ∑ j ∈ Finset.range N, U j X ∂iidLaw (densLaw f) n) ≤ N*C := by
    rw [integral_finsetSum _ fun j hj => hU j (Finset.mem_range.mp hj)]
    exact (Finset.sum_le_sum fun j hj => hU1 j (Finset.mem_range.mp hj)).trans (by simp)
  refine ⟨V₀, fun X => ?_, hVi, ?_, ?_⟩
  · have s1 : 0 ≤ ∑ j ∈ Finset.range N, U j X :=
      Finset.sum_nonneg fun j hj => (hpos j (Finset.mem_range.mp hj) X).2
    have : 0 < A := by linarith
    unfold V₀; positivity
  · have e : (∫ X, V₀ X ∂iidLaw (densLaw f) n) = R*(D*y +
        (∫ X, ∑ j ∈ Finset.range N, Q j X^4 ∂iidLaw (densLaw f) n)/y^3 + C*A*(Λ*T) +
        (∫ X, ∑ j ∈ Finset.range N, U j X ∂iidLaw (densLaw f) n)/A^2) := by
      unfold V₀
      rw [integral_const_mul]
      congr 1
      refine (integral_add i3 (i2.div_const _)).trans ?_
      congr 1
      · refine (integral_add ((integrable_const _).add (i1.div_const _))
          (integrable_const _)).trans ?_
        congr 1
        · refine (integral_add (integrable_const _) (i1.div_const _)).trans ?_
          rw [integral_div]; simp
        · simp
      · rw [integral_div]
    rw [e]
    have hN : (N:ℝ) ≤ T/(T*h) := by
      rw [le_div_iff₀ hTh]; nlinarith
    have hR : R = T*√(T*h) := by
      unfold R; rw [hnh, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT0.le]
    refine le_trans ?_ (choice_total hT0 hw hw1 (by linarith) hΛ hTh hb1 hb2 hR hN)
    unfold y A D
    gcongr
  · filter_upwards [(Finset.range N).eventually_all.mpr fun j hj =>
      hall j (Finset.mem_range.mp hj)] with X hX B hB hE S hS
    rw [← hNh] at hE ⊢
    obtain ⟨e, he, hes⟩ := energy_cells hh hE
    obtain ⟨J, hJ, hJc, hcov⟩ := chosen_cells hT0 hh (hb1.trans hw8) t₀ N S
    have hJD : (J.card:ℝ) ≤ D := hJc.trans (by unfold D; gcongr)
    have hbd (j) (hj : j < N) := hX j (Finset.mem_range.mpr hj) B hB A (e j) hA (he j hj)
    constructor
    · exact choice_bound (upsTime_sub f X B) hJ (Real.sqrt_nonneg _) (by linarith)
        (by linarith) hy (fun j hj => (hpos j hj X).1) (fun j hj => (hpos j hj X).2)
        (fun j hj => (he j hj).nonneg) hJD hes (fun j hj => (hbd j hj).1) hcov
    · intro a ha
      exact choice_bound (tubeTime_sub hD (lt_of_lt_of_le (by positivity) ha) T X B) hJ
        (Real.sqrt_nonneg _) (by linarith)
        (by linarith) hy (fun j hj => (hpos j hj X).1) (fun j hj => (hpos j hj X).2)
        (fun j hj => (he j hj).nonneg) hJD hes (fun j hj => (hbd j hj).2 a ha) hcov

/-- **Few windows**, for up-crossings and for the tube mass of every width at least 1/T. Times are
probability times, and the windows have length one in time TF. -/
theorem few_windows : ∃ C : ℝ, 0 < C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ t₀ t₁ ς Λ : ℝ, 0 ≤ t₀ →
    t₀ < t₁ → t₁ ≤ 1 → 0 < ς → ς ≤ 1 → 1 ≤ Λ → ∀ᶠ n : ℕ in atTop,
    ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧ Integrable V (iidLaw (densLaw f) n) ∧
      (∫ X, V X ∂iidLaw (densLaw f) n) ≤ C*Λ*ς^(1/16:ℝ)*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        HasEnergyOn (timeCurve f X B ((n:ℝ)^(1/3:ℝ))) t₀ t₁ (Λ*(n:ℝ)^(1/3:ℝ)) →
        ∀ S : Finset ℝ, (S.card:ℝ) ≤ ς*(n:ℝ)^(1/3:ℝ) →
        upsTime f X B (chosen ((n:ℝ)^(1/3:ℝ)) S ∩ Ioc t₀ t₁) ≤ V X ∧
        ∀ a, 1/(n:ℝ)^(1/3:ℝ) ≤ a →
          tubeTime a ((n:ℝ)^(1/3:ℝ)) f X B (chosen ((n:ℝ)^(1/3:ℝ)) S ∩ Ioc t₀ t₁) ≤ V X := by
  obtain ⟨C, hC, h⟩ := few_windows_at
  refine ⟨C, hC, fun f g hD t₀ t₁ ς Λ h0 h01 h1 hς hς1 hΛ => ?_⟩
  let w := ς^(1/16:ℝ)
  have hw : 0 < w := by positivity
  have hw1 : w ≤ 1 := Real.rpow_le_one hς.le hς1 (by norm_num)
  have hw16 : w^16 = ς := by
    unfold w; rw [← Real.rpow_natCast, ← Real.rpow_mul hς.le]; norm_num
  have hw8 : 0 < w^8 := by positivity
  have hd : 0 < t₁-t₀ := by linarith
  filter_upwards [cbrt_tendsto.eventually_ge_atTop 2,
    cbrt_tendsto.eventually_ge_atTop (w^8/(t₁-t₀)), cbrt_tendsto.eventually_ge_atTop (2/w^8)]
    with n hT h2 h3
  have hn : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num
  have hn2 : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num
  rw [hn2]
  generalize (n:ℝ)^(1/3:ℝ) = T at *
  have hfin := h f g hD n T hT hn t₀ t₁ w Λ h0 h1 hw hw1 hΛ ?_ ?_
  · rwa [hw16] at hfin
  · rwa [div_le_iff₀' hd] at h2
  · rw [div_le_iff₀ hw8] at h3
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- **Few windows on an interval where f is positive**, with the loss in place of the energy. The
set in the bound consists of the positions in the chosen windows. -/
theorem few_windows_loss {f : ℝ → ℝ} (h : H1Density f) {l r lo Λ : ℝ} (hl : 0 ≤ l) (hlr : l < r)
    (hr : r ≤ 1) (hlo : 0 < lo) (hf : ∀ x ∈ Icc l r, lo ≤ f x) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ς : ℝ, 0 < ς → ς ≤ 1 → ∀ᶠ n : ℕ in atTop,
    ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧ Integrable V (sampleLaw f n) ∧
      (∫ X, V X ∂sampleLaw f n) ≤ C*ς^(1/16:ℝ)*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ B, FreePartition B →
        n * (∫ x in l..r, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
        ∀ S : Finset ℝ, (S.card:ℝ) ≤ ς*(n:ℝ)^(1/3:ℝ) →
        (ups X B {x ∈ Icc l r | ∃ s ∈ S, (n:ℝ)^(1/3:ℝ)*prim f x ∈ Icc s (s+1)} : ℝ) ≤ V X := by
  obtain ⟨C, hC, hfew⟩ := few_windows
  have hD := h.dens
  have hmem {x : ℝ} (hx : x ∈ Icc l r) : x ∈ Icc (0:ℝ) 1 := ⟨hl.trans hx.1, hx.2.trans hr⟩
  have hf' : ∀ x ∈ Icc l r, lo ≤ ext f x := fun x hx => by rw [ext_eq (hmem hx)]; exact hf x hx
  have hll : l ∈ Icc l r := left_mem_Icc.mpr hlr.le
  have hrr : r ∈ Icc l r := right_mem_Icc.mpr hlr.le
  have hlt := hD.prim_lt hlr (.inl (hlo.trans_le (hf' l hll)))
  have h0 : 0 ≤ prim (ext f) l := prim_zero.symm.trans_le (hD.mono hl)
  have h1 : prim (ext f) r ≤ 1 := (hD.mono hr).trans_eq hD.prim_one
  refine ⟨C*(Λ/lo + 1), by positivity, fun ς hς hς1 => ?_⟩
  filter_upwards [hfew _ _ hD _ _ ς (Λ/lo + 1) h0 hlt h1 hς hς1
    (le_add_of_nonneg_left (by positivity)), eventually_gt_atTop 0]
    with n ⟨V, hV, hVi, hVe, hall⟩ hn0
  rw [h.law_ext] at hVi hVe hall
  refine ⟨V, hV, hVi, hVe, ?_⟩
  have hne := time_ne hD n (prim (ext f) l)
  rw [h.law_ext] at hne
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  have hn : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num
  filter_upwards [hall, hne] with X hX hne B hB hloss S hS
  have he := loss_energy (X := X) hD hB hT hn hl hlr hr hlo hf'
  have hi : (∫ z in l..r, (histogram X B z - ext f z)^2) =
      ∫ z in l..r, (histogram X B z - f z)^2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hlr.le] at hx
    simp only [ext_eq (hmem hx)]
  rw [hi] at he
  have he' := he.mono le_rfl le_rfl (E' := (Λ/lo + 1)*(n:ℝ)^(1/3:ℝ)) (by
    calc _ ≤ Λ*(n:ℝ)^(1/3:ℝ)/lo := by gcongr
      _ = Λ/lo*(n:ℝ)^(1/3:ℝ) := by ring
      _ ≤ _ := by gcongr; linarith)
  refine le_trans ?_ (hX B hB he' S hS).1
  refine Nat.cast_le.mpr (ups_le_of_imp fun i hi => ?_)
  obtain ⟨hx, s, hs, hsx⟩ := hi
  refine ⟨⟨s, hs, by rw [prim_ext (hmem hx)]; exact hsx⟩, ?_, hD.mono hx.2⟩
  exact (hD.mono hx.1).lt_of_ne (hne i).symm

end OracleCount.SharpCount
