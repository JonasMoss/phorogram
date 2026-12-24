module

public import Information.Local
public import Information.Moments
public import Information.Bias

@[expose] public section

/-! The deterministic clipped floor via bias and fourth moments.
No minimum width and no triangular array central limit theorem. -/
open MeasureTheory Set Filter
open scoped Topology
namespace OracleCount.Information
open GeneralPilot SharpRisk
noncomputable section
variable {f : ℝ → ℝ}

theorem scale_top : Tendsto widthScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop

private theorem short_mean {m h a b η D p : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hd : a^2/12 - η ≤ D/h^3) (hp : b-η ≤ p*(1-p)/h) :
    (a^2/12 - η)*(m*h)^2 + (b-η)/(m*h) ≤
      m^2*(D/h) + p*(1-p)/(m*h^2) := by
  refine add_le_add ((mul_le_mul_of_nonneg_right hd (sq_nonneg (m*h))).trans_eq ?_)
    ((div_le_div_of_nonneg_right hp (mul_pos hm hh).le).trans_eq ?_)
  all_goals field_simp

private theorem short_tiny {n : ℕ} (hn : 0 < n) {l r b p : ℝ}
    (_hlr : l < r) (hb : 0 < b) (hp : b/2 ≤ p/(r-l)) (hnp : n*p ≤ 1/2)
    (X : Fin n → ℝ) :
    widthScale n ^ 2 * (b/2)^2 ≤
      (widthScale n * (sampleMass X l r - p)/(r-l))^2 := by
  rw [mul_div_assoc, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (pow_le_pow_left₀ (by positivity) hp 2).trans ?_
  rw [div_pow, div_pow]
  exact div_le_div_of_nonneg_right (tiny_bin X hn hnp) (sq_nonneg _)

set_option maxHeartbeats 600000 in
theorem local_floor (hf : H1Density f) :
    CellFloor f (fun x => target (deriv f x) (f x)) := by
  filter_upwards [ext_ae_deriv hf, ae_restrict_mem measurableSet_Ico] with x hd hx
  intro ε he
  let g := target (deriv f x) (f x)
  change ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ∀ l r : ℝ, 0 ≤ l → l ≤ x → x < r → r ≤ 1 →
    g - ε ≤ binMean f n M l r
  by_cases hsmall : g ≤ ε
  · refine ⟨1,one_pos,Eventually.of_forall fun n l r _ hl hr _ => ?_⟩
    exact (sub_nonpos.mpr hsmall).trans (binMean_nonneg f n zero_le_one (hl.trans hr.le))
  have hg := lt_of_not_ge hsmall
  have hx' := Ico_subset_Icc_self hx
  have ha : deriv f x ≠ 0 := by
    intro h
    simp [g, target,h,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)] at hg
    linarith
  have hb : 0 < f x := (hf.nonneg x hx').lt_of_ne fun h => by
    simp [g,target,← h,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)] at hg
    linarith
  obtain ⟨η,hη,hmn⟩ := robust_min ha hb (half_pos he)
  obtain ⟨ρ,hρ,hbias⟩ := bias_small_ratio hf.dens.cont hd hη
  obtain ⟨σ,hσ,hmass⟩ := mass_small_ratio hf.dens.cont
    (show 0 < ext f x by rwa [ext_eq hx']) hη
  obtain ⟨κ,hκ,hbig⟩ := bias_large_ratio hf.dens.cont hd ha (lt_min hρ hσ)
  let b := g-ε/2
  have hb' : 0 < b := by unfold b; linarith
  let M := max b (7*b^2/(ε/2))
  have hMb : b ≤ M := le_max_left _ _
  have hM := hb'.trans_le hMb
  have hcut : 7*b^2/M ≤ ε/2 := by
    rw [div_le_iff₀ hM, mul_comm (ε/2)]
    exact (div_le_iff₀ (half_pos he)).mp (le_max_right _ _)
  have hlim : Tendsto (fun n => widthScale n ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp scale_top
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_gt_atTop 0, (hlim.atTop_mul_const hκ).eventually_ge_atTop b,
    (hlim.atTop_mul_const (show 0 < (f x/2)^2 by positivity)).eventually_ge_atTop b]
    with n hn hn1 hn2
  intro l r hl hlx hxr hr
  have hlr := hlx.trans_lt hxr
  have hh := sub_pos.mpr hlr
  have hm : 0 < widthScale n := by unfold widthScale; positivity
  have hb0 : 0 ≤ widthScale n ^ 2 * (SharpRisk.bias (ext f) l r / (r-l)) :=
    mul_nonneg (sq_nonneg _) (div_nonneg (bias_nonneg hlr.le) hh.le)
  rcases le_total (min ρ σ) (r-l) with hw | hw
  · refine le_trans (show g-ε ≤ b by unfold b; linarith)
      (pointwise_bin hf hl hlr hr hMb hM.le fun X => ?_)
    exact (hn1.trans (mul_le_mul_of_nonneg_left (hbig l r hl hlx hxr.le hr hw)
      (sq_nonneg _))).trans (le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨hρ',hσ'⟩ := le_min_iff.mp hw
  have hp := hmass l r hlx hxr.le hlr hσ'
  rw [ext_eq hx',ext_mass hf hl hlr hr] at hp
  obtain ⟨hp1,hp2,hp3⟩ := hp
  rcases le_total ((n:ℝ)*(∫ t in l..r, f t)) (1/2) with hn3 | hn3
  · refine le_trans (show g-ε ≤ b by unfold b; linarith)
      (pointwise_bin hf hl hlr hr hMb hM.le fun X => ?_)
    exact (hn2.trans (short_tiny hn hlr hb hp2 hn3 X)).trans (le_add_of_nonneg_left hb0)
  have := sampleLaw_prob hf n
  obtain ⟨i2,i4,e2,e4⟩ := bin_moments_ratio hf hn hl hlr hr hn3 hp1
  rw [normalized_bin hf hl hlr hr]
  refine le_trans (show g-ε ≤ b-7*b^2/M by unfold b at *; linarith only [hcut])
    (truncate_lower i2 i4 e2 e4 hb0 hb' ?_ hM)
  exact (hmn _ (mul_pos hm hh)).trans (short_mean hm hh (hbias l r hlx hxr.le hlr hρ') hp3)

/-- The exact classical constant, uniformly over deterministic finite partitions. -/
theorem classical_floor (hf : H1Density f) :
    FixedFloor f (classicalK * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) := by
  rw [← intervalIntegral.integral_const_mul]
  apply fixedFloor_of_cells hf ((riskDensity_integrable hf).const_mul classicalK) _ (local_floor hf)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  have := hf.nonneg x (Ico_subset_Icc_self hx)
  unfold classicalK
  positivity

end
end OracleCount.Information
