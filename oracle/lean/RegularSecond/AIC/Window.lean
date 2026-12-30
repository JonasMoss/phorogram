module
public import RegularSecond.AIC.Control

/-! # Localization by fixed risk at the hindsight scale
See oracle/notes/regular-ranking.md section 15.3. -/
open Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC
variable {f f' : ℝ → ℝ} {n m : ℕ}

theorem risk_min (f : ℝ → ℝ) (n : ℕ) (hm : 0 < m) : unitRisk f n ≤ riskAt f n m := by
    have b : BddBelow (Set.range fun j : {j : ℕ // 0 < j} => riskAt f n j) :=
      ⟨0, by rintro _ ⟨j,rfl⟩; exact risk_nonneg _ _ _ _⟩
    exact ciInf_le b ⟨m,hm⟩

theorem inner_risk (hf : UnitDensity f f') {ε η : ℝ} (he : 0 < ε)
    (hη : 0 < η) (hu : η < 1/4) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ window f' (-η) n, 0 < m ∧ m ≤ n ∧
      riskAt f n m - unitRisk f n ≤ ε * unitScale f f' n := by
  have ha := hf.nonuniform
  obtain ⟨C,hc,r⟩ := hf.risk_expansion
  obtain ⟨B,_,b⟩ := near_error ha hc
  filter_upwards [inner_window ha hη hu, window_near ha hu,near_menu ha,menu_pos,menu_le,
    unitRisk_near hf (half_pos he),small_scale hf.toUnitH1 (B+4) (half_pos he),
    b,eventually_gt_atTop 0] with n w near menu pos le h s a hn m hm
  obtain ⟨i,j⟩ := w m hm
  have p := pos m (menu m (near m i))
  refine ⟨p,le m (menu m (near m i)),?_⟩
  unfold gap at j
  linarith [(abs_le.mp h).1,(abs_le.mp (r n m hn p)).2,a m (near m i),
    show 0 ≤ (n:ℝ)^(-(7/8):ℝ) by positivity]

theorem near_gap (hf : UnitH1 f f') {C η : ℝ} (hc : 0 < C) (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, CloseTo f' n m →
      gap f' n m ≤ C*unitScale f f' n → m ∈ window f' η n := by
  have ha := hf.nonuniform
  let z := √(∫ x in (0:ℝ)..1, f x ^ 2)
  have hz : 0 < z := norm_pos_of hf
  have p : 0 < 4*η := by positivity
  have h := (isLittleO_log_id_atTop.comp_tendsto
    (tendsto_bestCount_rpow ha p)).def (by positivity : 0 < 4*η/(2*C*z)^2)
  filter_upwards [h, eventually_gt_atTop 0,(tendsto_bestCount ha).eventually_ge_atTop 1]
    with n hn n0 h1 m hm hg
  set M := bestCount f' n
  have hM : 0 < M := by linarith
  have hl : 0 ≤ log M := log_nonneg h1
  change ‖log (M^(4*η))‖ ≤ _ * ‖M^(4*η)‖ at hn
  rw [log_rpow hM,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hn
  have b : 2*C*z*√(log M) ≤ M^(2*η) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hl,← rpow_natCast (M^(2*η)) 2,← rpow_mul hM.le]
    rw [show 2*η*(↑(2:ℕ):ℝ) = 4*η by push_cast; ring]
    field_simp at hn
    linarith
  have a := (gap_near ha n0 hm).1.trans hg
  rw [unitScale, sqrt_mul hM.le] at a
  change _ ≤ C*(z*(√M*√(log M))/n) at a
  rw [mem_window]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,← rpow_natCast (M^(3/4+η)) 2,← rpow_mul hM.le,
    show (3/4+η)*(↑(2:ℕ):ℝ) = 1+(1/2+2*η) by push_cast; ring,
    rpow_add hM,rpow_one,rpow_add hM,← sqrt_eq_rpow]
  field_simp at a
  rw [div_le_iff₀ hM] at a
  linarith only [a,mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ M*√M)]

theorem outer_risk (hf : UnitDensity f f') {D η : ℝ} (hD : 0 < D) (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m →
      riskAt f n m - unitRisk f n ≤ D*unitScale f f' n → m ∈ window f' η n := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  obtain ⟨C,hC,hR⟩ := hf.risk_expansion
  obtain ⟨c,hc,hb⟩ := unit_bias_lower hf.toUnitH1
  set A := slopeEnergy f'
  set q := ∫ x, f x ^ 2
  have hq : 0 ≤ q := by unfold q; positivity
  set d := √(6*c/(A*(2+q)))
  have hd : 0 < d := by unfold d; positivity
  have hd2 : d^2 = 6*c/(A*(2+q)) := sq_sqrt (by positivity)
  obtain ⟨B,_,hE⟩ := error_le hA hd
  filter_upwards [hE,small_scale hf.toUnitH1 (C*B) one_pos,unitRisk_near hf one_pos,
    unitScale_pos hf.toUnitH1, (tendsto_bestCount hA).eventually_ge_atTop 1,
    eventually_gt_atTop 0,near_gap hf.toUnitH1 (by positivity : 0 < D+2) he,
    scale_small hf.toUnitH1 (show 0 < 1/(20*(D+2)) by positivity)]
    with n e s r g a hn near h m hm u
  have h4 := bestCount_cube hA n
  set M := bestCount f' n
  have hM : 0 < M := by linarith
  have hn' : (0:ℝ) < n := by positivity
  have hm' : (0:ℝ) < m := by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 20*(D+2))] at h
  have y := (abs_le.mp r).2
  rcases le_or_gt (d*M) m with v|v
  · have b := (abs_le.mp (hR n m hn hm)).1
    have w := mul_le_mul_of_nonneg_left (e m v) hC.le
    have z : gap f' n m ≤ (D+2)*unitScale f f' n := by unfold gap; linarith
    apply near m _ z
    by_contra bad
    have k := gap_far hA hn hm' (lt_of_not_ge bad)
    unfold gap at k z
    linarith [mul_pos hD g]
  · exfalso
    have k : c / (m:ℝ)^2 - q/n ≤ riskAt f n m := by
      rw [riskAt_eq' hf.toUnitH1 hm hn]
      have i : (q-bias f (1/m) 0)/n ≤ q/n := by gcongr; linarith [bias_nonneg f (1/m) 0]
      linarith [hb m hm,show 0 ≤ (m:ℝ)/n by positivity]
    have l : (2+q)*M/n ≤ c/(m:ℝ)^2 := by
      calc
        _ = c/(d*M)^2 := by
          have hn2 : (n:ℝ) = 6*M^3/A := by rw [h4]; change (n:ℝ) = 6*(A*n/6)/A; field_simp
          rw [mul_pow,hd2,hn2]; field_simp
        _ ≤ _ := by gcongr
    have j : q/n ≤ q*M/n := by gcongr; nlinarith
    unfold floorRisk at y h
    change unitRisk f n - 3/2*M/n ≤ _ at y
    change unitScale f f' n * (20*(D+2)) ≤ 1*(3/2*M/n) at h
    simp only [div_eq_mul_inv] at h y k l j
    linarith [mul_pos hD g]

end OracleCount.RegularSecond.AIC
