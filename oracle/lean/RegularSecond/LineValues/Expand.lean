module

public import RegularSecond.LineValues.Dev

/-! # The bias of a smooth function

If u' is Lipschitz and has bounded support, the bias is $h^2\|u'\|^2/12+O(h^3)$ for all origins. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineValues

variable {u u' : ℝ → ℝ} {h a c x : ℝ}

/-- u' is the derivative of u, is Lipschitz and has bounded support. -/
structure Smooth (u u' : ℝ → ℝ) : Prop where
  deriv : ∀ x, HasDerivAt u (u' x) x
  lip : ∃ L, 0 ≤ L ∧ ∀ x y, |u' x - u' y| ≤ L * |x - y|
  supp : ∃ R, 0 < R ∧ ∀ x, R < |x| → u' x = 0

theorem continuous_of_lip (H : ∃ L, 0 ≤ L ∧ ∀ x y, |u x - u y| ≤ L * |x - y|) : Continuous u := by
  obtain ⟨L, h0, hL⟩ := H
  exact (LipschitzWith.of_dist_le_mul (K := ⟨L, h0⟩) fun x y => by
    rw [Real.dist_eq, Real.dist_eq]; exact hL x y).continuous

theorem Smooth.cont' (H : Smooth u u') : Continuous u' := continuous_of_lip H.lip

theorem Smooth.cont (H : Smooth u u') : Continuous u :=
  continuous_iff_continuousAt.mpr fun x => (H.deriv x).continuousAt

/-- A function is constant where its derivative vanishes. -/
theorem const_on (hd : ∀ x, HasDerivAt u (u' x) x) {s : Set ℝ} (hs : Convex ℝ s)
    (h0 : ∀ x ∈ s, u' x = 0) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : u y = u x := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun w _ => (hd w).hasDerivWithinAt) (fun w hw => by rw [h0 w hw, norm_zero]) hs hx hy
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  exact this

theorem Smooth.ev (H : Smooth u u') : Ev u := by
  obtain ⟨R, hR, h0⟩ := H.supp
  refine ⟨H.cont, R + 1, by positivity, fun x hx => ?_, fun x hx => ?_⟩
  · refine const_on H.deriv (convex_Iic (-(R + 1))) (fun y hy => h0 y ?_) self_mem_Iic hx
    have : y ≤ -(R + 1) := hy
    rw [lt_abs]; right; linarith
  · refine const_on H.deriv (convex_Ici (R + 1)) (fun y hy => h0 y ?_) self_mem_Ici hx
    have : R + 1 ≤ y := hy
    rw [lt_abs]; left; linarith

theorem Smooth.bound (H : Smooth u u') : ∃ M, 0 ≤ M ∧ ∀ x, |u' x| ≤ M := by
  obtain ⟨R, _, h0⟩ := H.supp
  exact (Ev.of_supp H.cont' h0).bound

theorem cell_eq (h a : ℝ) (j : ℤ) : cell h a j =
    Ioc (a + (j + 1 / 2) * h - h / 2) (a + (j + 1 / 2) * h + h / 2) := by
  rw [cell]; congr 1 <;> ring

theorem integral_lin (hh : 0 < h) (c s q : ℝ) :
    ∫ x in Ioc (c - h / 2) (c + h / 2), (s * (x - c) + q) = h * q := by
  have hd (y : ℝ) : HasDerivAt (fun y => s * (y - c) ^ 2 / 2 + q * y) (s * (y - c) + q) y := by
    have h1 := (hasDerivAt_id' y).sub_const c
    refine ((((h1.pow 2).const_mul s).div_const 2).add ((hasDerivAt_id' y).const_mul q)).congr_deriv ?_
    norm_num; ring
  rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => hd y) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

theorem integral_quad (hh : 0 < h) (c s : ℝ) :
    ∫ x in Ioc (c - h / 2) (c + h / 2), ((s * (x - c)) ^ 2 - h ^ 2 / 12 * s ^ 2) = 0 := by
  have hd (y : ℝ) : HasDerivAt (fun y => s ^ 2 * (y - c) ^ 3 / 3 - h ^ 2 / 12 * s ^ 2 * y)
      ((s * (y - c)) ^ 2 - h ^ 2 / 12 * s ^ 2) y := by
    have h1 := (hasDerivAt_id' y).sub_const c
    refine ((((h1.pow 3).const_mul (s ^ 2)).div_const 3).sub
      ((hasDerivAt_id' y).const_mul (h ^ 2 / 12 * s ^ 2))).congr_deriv ?_
    norm_num; ring
  rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => hd y) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- On a bin the error is nearly linear. -/
theorem dev_line (hd : ∀ x, HasDerivAt u (u' x) x) (hh : 0 < h) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x y, |u' x - u' y| ≤ L * |x - y|) {j : ℤ} (hx : x ∈ cell h a j) :
    |dev u h a x - u' (a + (j + 1 / 2) * h) * (x - (a + (j + 1 / 2) * h))| ≤ 2 * (L * h ^ 2) := by
  set c := a + (j + 1 / 2) * h with hc
  have e := cell_eq h a j
  rw [← hc] at e
  have hcm : c ∈ cell h a j := by rw [e]; constructor <;> linarith
  have cl {y z : ℝ} (hy : y ∈ cell h a j) (hz : z ∈ cell h a j) : |y - z| ≤ h := by
    rw [e] at hy hz; rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hz.1, hz.2]
  let r : ℝ → ℝ := fun y => u y - (u' c * (y - c) + u c)
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hr {y : ℝ} (hy : y ∈ cell h a j) : |r y| ≤ L * h ^ 2 := by
    have hrd (y : ℝ) : HasDerivAt r (u' y - u' c) y := by
      have := (hd y).sub ((((hasDerivAt_id' y).sub_const c).const_mul (u' c)).add_const (u c))
      rw [mul_one] at this; exact this
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := L * h)
      (fun w _ => (hrd w).hasDerivWithinAt) (fun w hw => (hL w c).trans
        (mul_le_mul_of_nonneg_left (cl hw hcm) hL0)) (convex_Ioc _ _) hcm hy
    have e0 : r c = 0 := by simp [r]
    rw [e0, sub_zero] at this
    calc _ ≤ L * h * ‖y - c‖ := this
      _ ≤ L * h * h := by gcongr; exact cl hy hcm
      _ = _ := by ring
  have hrc : Continuous r := by fun_prop
  have h1 : mass u h a j = mass r h a j + h * u c := by
    rw [← integral_lin hh c (u' c) (u c), ← e, mass, mass,
      ← integral_add (cont_cell hrc j) (cont_cell (by fun_prop) j)]
    congr 1; ext y; simp only [r]; ring
  have h2 : dev u h a x - u' c * (x - c) = r x - mass r h a j / h := by
    rw [dev, avg, (bin_eq_iff hh).mpr hx, h1]; simp only [r]; field_simp; ring
  have h3 := norm_setIntegral_le_of_norm_le_const (volume_cell_ne_top (h := h) (a := a) j).lt_top
    fun y hy => (Real.norm_eq_abs (r y)).le.trans (hr hy)
  rw [volume_cell hh, Real.norm_eq_abs] at h3
  have h4 : |mass r h a j / h| ≤ L * h ^ 2 := by rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]; exact h3
  rw [h2]
  exact (abs_sub _ _).trans (by linarith [hr hx])

/-- **The expansion of the bias**, uniform in the origin. -/
theorem Smooth.expansion (H : Smooth u u') : ∃ C, 0 < C ∧ ∀ h a : ℝ, 0 < h → h ≤ 1 →
    |bias u h a - h ^ 2 / 12 * ∫ x, u' x ^ 2| ≤ C * h ^ 3 := by
  obtain ⟨L, hL0, hL⟩ := H.lip
  obtain ⟨M, hM0, hM⟩ := H.bound
  obtain ⟨R, hR, h0⟩ := H.supp
  set K := 4 * L * M + 4 * L ^ 2 + L * M
  refine ⟨K * (2 * R + 2) + 1, by positivity, fun h a hh h1 => ?_⟩
  have i1 := H.ev.integrable hh a
  have i2 : Integrable fun x => u' x ^ 2 := (memLp_of_supp H.cont' h0).integrable_sq
  have i3 : Integrable fun x => dev u h a x ^ 2 - h ^ 2 / 12 * u' x ^ 2 := i1.sub (i2.const_mul _)
  have e : bias u h a - h ^ 2 / 12 * ∫ x, u' x ^ 2 =
      ∫ x, (dev u h a x ^ 2 - h ^ 2 / 12 * u' x ^ 2) := by
    rw [integral_sub i1 (i2.const_mul _), integral_const_mul]; rfl
  set S := Icc (-(R + 1)) (R + 1)
  have i4 : Integrable (S.indicator fun _ => K * h ^ 3) :=
    (integrableOn_const (by simp [S])).integrable_indicator measurableSet_Icc
  have key (j : ℤ) : |∫ x in cell h a j, (dev u h a x ^ 2 - h ^ 2 / 12 * u' x ^ 2)| ≤
      ∫ x in cell h a j, S.indicator (fun _ => K * h ^ 3) x := by
    by_cases hS : cell h a j ⊆ S
    · have q0 : ∫ x in cell h a j, S.indicator (fun _ => K * h ^ 3) x = h * (K * h ^ 3) := by
        rw [← setIntegral_const_cell (a := a) hh _ j]
        exact setIntegral_congr_fun (measurableSet_cell h a j) fun x hx => indicator_of_mem (hS hx) _
      rw [q0]
      set c := a + (j + 1 / 2) * h with hc
      have e2 := cell_eq h a j
      rw [← hc] at e2
      have hcm : c ∈ cell h a j := by rw [e2]; constructor <;> linarith
      have q1 : IntegrableOn (fun x => (u' c * (x - c)) ^ 2 - h ^ 2 / 12 * u' c ^ 2) (cell h a j) :=
        cont_cell (by fun_prop) j
      have q2 := integral_quad hh c (u' c)
      rw [← e2] at q2
      have q3 : ∫ x in cell h a j, (dev u h a x ^ 2 - h ^ 2 / 12 * u' x ^ 2) =
          ∫ x in cell h a j, ((dev u h a x ^ 2 - h ^ 2 / 12 * u' x ^ 2) -
            ((u' c * (x - c)) ^ 2 - h ^ 2 / 12 * u' c ^ 2)) := by
        rw [integral_sub i3.integrableOn q1, q2, sub_zero]
      rw [q3]
      have := norm_setIntegral_le_of_norm_le_const (volume_cell_ne_top (h := h) (a := a) j).lt_top
        (f := fun x => (dev u h a x ^ 2 - h ^ 2 / 12 * u' x ^ 2) -
            ((u' c * (x - c)) ^ 2 - h ^ 2 / 12 * u' c ^ 2)) (C := K * h ^ 3) fun x hx => ?_
      · rw [volume_cell hh, Real.norm_eq_abs] at this; linarith
      have b1 := dev_line H.deriv hh hL0 hL hx
      rw [← hc] at b1
      have b2 : |x - c| ≤ h := by
        rw [e2] at hx; rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      have b3 : |u' c * (x - c)| ≤ M * h := by rw [abs_mul]; gcongr; exact hM c
      set D := dev u h a x
      set l := u' c * (x - c)
      have b4 : |D + l| ≤ 2 * (M * h) + 2 * (L * h ^ 2) := by
        have := abs_add_le (D - l) (2 * l)
        rw [show D - l + 2 * l = D + l by ring, abs_mul, abs_two] at this; linarith
      have b5 : |u' c - u' x| ≤ L * h := (hL c x).trans (by rw [abs_sub_comm c x]; gcongr)
      have b6 : |u' c + u' x| ≤ 2 * M := (abs_add_le _ _).trans (by linarith [hM c, hM x])
      have b7 : D ^ 2 - h ^ 2 / 12 * u' x ^ 2 - (l ^ 2 - h ^ 2 / 12 * u' c ^ 2) =
          (D - l) * (D + l) + h ^ 2 / 12 * ((u' c - u' x) * (u' c + u' x)) := by ring
      rw [Real.norm_eq_abs, b7]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < h ^ 2 / 12)]
      calc _ ≤ 2 * (L * h ^ 2) * (2 * (M * h) + 2 * (L * h ^ 2)) + h ^ 2 / 12 * (L * h * (2 * M)) := by
            gcongr
        _ = (4 * L * M) * h ^ 3 + (4 * L ^ 2) * (h ^ 3 * h) + L * M / 6 * h ^ 3 := by ring
        _ ≤ (4 * L * M) * h ^ 3 + (4 * L ^ 2) * (h ^ 3 * 1) + L * M * h ^ 3 := by
            have : 0 ≤ L * M := by positivity
            gcongr; linarith
        _ = _ := by ring
    · obtain ⟨y, hy, hyS⟩ := not_subset.mp hS
      have hy2 : R + 1 < |y| := by
        by_contra hcon; exact hyS (abs_le.mp (not_lt.mp hcon))
      have far (x) (hx : x ∈ cell h a j) : u' x = 0 := by
        refine h0 x ?_
        have k : |y - x| ≤ h := mem_cell_near (a := a) hh (by rwa [(bin_eq_iff hh).mpr hx])
        have := abs_sub_abs_le_abs_sub y x
        linarith
      rw [setIntegral_congr_fun (g := fun _ => (0:ℝ)) (measurableSet_cell h a j) fun x hx => ?_]
      · rw [integral_zero, abs_zero]
        exact integral_nonneg fun x => indicator_nonneg (fun _ _ => by positivity) x
      · have k : dev u h a x = 0 := dev_const (c := u x) hh fun z hz => by
          rw [(bin_eq_iff hh).mpr hx] at hz
          exact const_on H.deriv (convex_Ioc _ _) far hx hz
        simp only [k, far x hx]; ring
  have s1 := hasSum_cells (a := a) hh i3
  have s2 := hasSum_cells (a := a) hh i4
  have s3 : |∫ x, (dev u h a x ^ 2 - h ^ 2 / 12 * u' x ^ 2)| ≤ ∫ x, S.indicator (fun _ => K * h ^ 3) x := by
    rw [abs_le]
    exact ⟨hasSum_le (fun j => (abs_le.mp (key j)).1) s2.neg s1, hasSum_le (fun j => (abs_le.mp (key j)).2) s1 s2⟩
  rw [e]
  refine s3.trans ?_
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le (by linarith),
    smul_eq_mul]
  have : 0 < h ^ 3 := by positivity
  nlinarith

end OracleCount.RegularSecond.LineValues
