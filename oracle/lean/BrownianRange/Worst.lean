module

public import BrownianRange.Moments
public import BrownianRange.Price
import Mathlib.Tactic

/-! # The integral of the worst coupling

`worst_le`: on a grid of n splits the integral `worst` is at most
((1-2/n)^{-2}(2 + 3Γ(7/3)Γ(5/3)) - 120949/302400)/H². The subtracted number is a lower bound for the
smaller of the two signs. -/

open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange

variable {n : ℕ} {H u v : ℝ}

private theorem term_eq (hH : 0 < H) {d : ℝ} (hd : 0 < d ∧ d < 1) (x y : ℝ) :
    (x/(2*(d*H)))^2 + (y/(2*((1-d)*H)))^2 = (x^2/d^2 + y^2/(1-d)^2)/(4*H^2) := by
  have h1 := hd.1.ne'
  have h2 := (sub_pos.2 hd.2).ne'
  field_simp; ring

private def cell (n : ℕ) (hn : (grid n).Nonempty) (H u v : ℝ) : ℝ :=
  least (grid n) hn (quant (fun d => 2*(d*H)) u) fun d => quant (fun d => 2*((1-d)*H)) v d^2

private theorem cell_le (hn : 3 ≤ n) (hg : (grid n).Nonempty) (hH : 0 < H) (hu : u ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) 1) : cell n hg H u v ≤ 1/((1-2/n)^2*(4*H^2)) * cub u v := by
  have hx := neg_pos.2 (Real.log_neg hu.1 hu.2)
  have hy := neg_pos.2 (Real.log_neg hv.1 hv.2)
  have p3 {x : ℝ} (hx : 0 ≤ x) : (x^(2/3:ℝ))^3 = x^2 := by
    rw [← Real.rpow_mul_natCast hx]; norm_num
  obtain ⟨d, hd, h⟩ := grid_opt hn (rpow_pos_of_pos hx (2/3)) (rpow_pos_of_pos hy (2/3))
  rw [p3 hx.le, p3 hy.le] at h
  refine (Finset.inf'_le _ hd).trans ?_
  simp only [quant]
  rw [term_eq hH (grid_mem d hd)]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
  rw [cub, div_div, one_div, inv_mul_eq_div]

private theorem le_cell (hg : (grid n).Nonempty) (hH : 0 < H) {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ -Real.log u) (hy : y ≤ -Real.log v) :
    (x^2 + y^2 + 6*(x*y))/4/H^2 ≤ cell n hg H u v := by
  unfold cell least
  refine Finset.le_inf' _ _ fun d hd => ?_
  have hd := grid_mem d hd
  simp only [quant]
  rw [term_eq hH hd, div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ (split_lower (hx0.trans hx) (hy0.trans hy) hd.1 hd.2)
  have hX := hx0.trans hx
  have hY := hy0.trans hy
  generalize -Real.log u = X at *
  generalize -Real.log v = Y at *
  gcongr

private theorem smaller_le (hg : (grid n).Nonempty) (hH : 0 < H) (hu : u ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) 1) :
    smaller u v/H^2 ≤ min (cell n hg H u v) (cell n hg H (1-u) (1-v)) := by
  have n0 {s : ℝ} (h : 0 ≤ s) : 0 ≤ ser s := by unfold ser; positivity
  have h1 {s t : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) (ht : 0 < t) (h : t ≤ 1-s) :
      ser s ≤ -Real.log t :=
    (ser_le hs hs1).trans (neg_le_neg (Real.log_le_log ht h))
  have hu0 := hu.1; have hu1 := hu.2; have hv0 := hv.1; have hv1 := hv.2
  have comm (s t : ℝ) : low s t = low t s := by unfold low; ring
  unfold smaller; split_ifs with h
  · refine le_min ?_ ?_
    · rw [comm]
      exact le_cell hg hH (n0 hv0.le) (n0 hu0.le) (h1 hv0.le hv1 hu0 (by linarith))
        (h1 hu0.le hu1 hv0 (by linarith))
    · exact le_cell hg hH (n0 hu0.le) (n0 hv0.le) (h1 hu0.le hu1 (by linarith) le_rfl)
        (h1 hv0.le hv1 (by linarith) le_rfl)
  · refine le_min ?_ ?_
    · exact le_cell hg hH (n0 (by linarith)) (n0 (by linarith))
        (h1 (by linarith) (by linarith) hu0 (by linarith))
        (h1 (by linarith) (by linarith) hv0 (by linarith))
    · rw [comm]
      exact le_cell hg hH (n0 (by linarith)) (n0 (by linarith))
        (h1 (by linarith) (by linarith) (by linarith) (by linarith))
        (h1 (by linarith) (by linarith) (by linarith) (by linarith))

private theorem flip_int (f : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioo (0:ℝ) 1, f (1-u) = ∫⁻ u in Ioo (0:ℝ) 1, f u := by
  have h := (Measure.measurePreserving_sub_left volume (1:ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.subLeft (1:ℝ)).measurableEmbedding f (Ioo (0:ℝ) 1)
  rw [← h]
  congr 2
  ext x; simp only [mem_Ioo, mem_preimage]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private theorem cub_meas : Measurable (Function.uncurry fun v u => ENNReal.ofReal (cub u v)) := by
  unfold cub Function.uncurry; fun_prop

private theorem point (hn : 3 ≤ n) (hg : (grid n).Nonempty) (hH : 0 < H) (hu : u ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) 1) :
    ENNReal.ofReal (max (cell n hg H u v) (cell n hg H (1-u) (1-v))) +
        ENNReal.ofReal (H^2)⁻¹ * ENNReal.ofReal (smaller u v) ≤
      ENNReal.ofReal (1/((1-2/(n:ℝ))^2*(4*H^2))) *
        (ENNReal.ofReal (cub u v) + ENNReal.ofReal (cub (1-u) (1-v))) := by
  have hc0 : 0 ≤ 1/((1-2/(n:ℝ))^2*(4*H^2)) := by positivity
  have hH2 : 0 ≤ (H^2)⁻¹ := by positivity
  have hu' : 1-u ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hv' : 1-v ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have a1 := cell_le hn hg hH hu hv
  have a2 := cell_le hn hg hH hu' hv'
  have a3 := smaller_le hg hH hu hv
  have pc {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) : 0 ≤ cub u v := by
    have hx := Real.rpow_nonneg (neg_pos.2 (Real.log_neg hu.1 hu.2)).le (2/3)
    have hy := Real.rpow_nonneg (neg_pos.2 (Real.log_neg hv.1 hv.2)).le (2/3)
    exact pow_nonneg (add_nonneg hx hy) 3
  have ps : 0 ≤ smaller u v := by
    unfold smaller; split_ifs
    · exact low_nonneg hu.1.le hv.1.le
    · exact low_nonneg hu'.1.le hv'.1.le
  have pm : 0 ≤ max (cell n hg H u v) (cell n hg H (1-u) (1-v)) :=
    (div_nonneg ps (sq_nonneg H)).trans (a3.trans min_le_max)
  rw [← ENNReal.ofReal_mul hH2, ← ENNReal.ofReal_add pm (mul_nonneg hH2 ps),
    ← ENNReal.ofReal_add (pc hu hv) (pc hu' hv'), ← ENNReal.ofReal_mul hc0]
  refine ENNReal.ofReal_le_ofReal ?_
  have := max_add_min (cell n hg H u v) (cell n hg H (1-u) (1-v))
  rw [div_eq_inv_mul] at a3
  rw [mul_add]
  linarith

private theorem worst_add (hn : 3 ≤ n) (hg : (grid n).Nonempty) (hH : 0 < H) :
    worst (grid n) hg H + ENNReal.ofReal (H^2)⁻¹ * ENNReal.ofReal (120949/302400) ≤
      ENNReal.ofReal (1/((1-2/(n:ℝ))^2*(4*H^2))) *
        (ENNReal.ofReal (4 + 6*(Real.Gamma (7/3) * Real.Gamma (5/3))) +
        ENNReal.ofReal (4 + 6*(Real.Gamma (7/3) * Real.Gamma (5/3)))) := by
  have hcm (v : ℝ) : Measurable fun u => ENNReal.ofReal (cub u v) := by
    unfold cub; fun_prop
  have hcm2 : Measurable fun v => ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (cub u v) := by
    have h := cub_meas.lintegral_prod_right' (ν := volume.restrict (Ioo (0:ℝ) 1))
    simpa only [Function.uncurry_apply_pair] using h
  calc _ ≤ worst (grid n) hg H + ENNReal.ofReal (H^2)⁻¹ *
        ∫⁻ v in Ioo (0:ℝ) 1, ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (smaller u v) := by
        gcongr; exact smaller_int
    _ = (∫⁻ v in Ioo (0:ℝ) 1, ∫⁻ u in Ioo (0:ℝ) 1,
          ENNReal.ofReal (max (cell n hg H u v) (cell n hg H (1-u) (1-v)))) +
        ∫⁻ v in Ioo (0:ℝ) 1, ∫⁻ u in Ioo (0:ℝ) 1,
          ENNReal.ofReal (H^2)⁻¹ * ENNReal.ofReal (smaller u v) := by
        simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
    _ ≤ ∫⁻ v in Ioo (0:ℝ) 1, ∫⁻ u in Ioo (0:ℝ) 1, (ENNReal.ofReal
          (max (cell n hg H u v) (cell n hg H (1-u) (1-v))) +
            ENNReal.ofReal (H^2)⁻¹ * ENNReal.ofReal (smaller u v)) :=
        (le_lintegral_add _ _).trans (lintegral_mono fun v => le_lintegral_add _ _)
    _ ≤ ∫⁻ v in Ioo (0:ℝ) 1, ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (1/((1-2/(n:ℝ))^2*(4*H^2))) *
          (ENNReal.ofReal (cub u v) + ENNReal.ofReal (cub (1-u) (1-v))) :=
        setLIntegral_mono' measurableSet_Ioo fun v hv =>
          setLIntegral_mono' measurableSet_Ioo fun u hu => point hn hg hH hu hv
    _ = _ := by
        simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        rw [← cub_int]
        have e (v : ℝ) : ∫⁻ u in Ioo (0:ℝ) 1, (ENNReal.ofReal (cub u v) +
            ENNReal.ofReal (cub (1-u) (1-v))) = (∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (cub u v)) +
              ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (cub u (1-v)) := by
          rw [lintegral_add_left (hcm v), flip_int fun u => ENNReal.ofReal (cub u (1-v))]
        simp only [e]
        rw [lintegral_add_left hcm2,
          flip_int fun v => ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (cub u v)]

theorem worst_le (hn : 3 ≤ n) (hH : 0 < H) :
    worst (grid n) (grid_nonempty (by omega)) H ≤
      ENNReal.ofReal ((1/(1-2/n)^2*(2 + 3*(Real.Gamma (7/3) * Real.Gamma (5/3))) -
        120949/302400)/H^2) := by
  have hg : (grid n).Nonempty := grid_nonempty (by omega)
  set c := 1/((1-2/(n:ℝ))^2*(4*H^2)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hH2 : 0 ≤ (H^2)⁻¹ := by positivity
  have h2 := worst_add hn hg hH
  rw [← hc] at h2
  have g : 0 ≤ Real.Gamma (7/3) * Real.Gamma (5/3) := mul_nonneg
    (Real.Gamma_pos_of_pos (by norm_num)).le (Real.Gamma_pos_of_pos (by norm_num)).le
  generalize Real.Gamma (7/3) * Real.Gamma (5/3) = G at *
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hc0,
    ← ENNReal.ofReal_mul hH2] at h2
  refine (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top h2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  have hr : (1-2/(n:ℝ)) ≠ 0 := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    rw [Ne, sub_eq_zero, eq_div_iff (by linarith)]; linarith
  rw [hc]
  generalize 1-2/(n:ℝ) = r at *
  field_simp; ring

end OracleCount.BrownianRange
