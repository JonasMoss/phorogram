module

public import TautString.CellLimit
public import SharpRisk.BlockLimit

/-! # The scales near a point

At a point x with f'(x) = -θ < 0 and f(x) > 0 let θ²λ³ = 4f(x) and T = n^{1/3}. Times are scaled
by λ/T and heights by 2T²/(θλ²). Then the distribution function minus the line of slope
f(x) + uθλ/T is close to -t² - 2ut (`drift_limit`), and the count errors of the cells of a mesh
of width 1/l are close to independent normal variables (`point_closed`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {x θ lam : ℝ} {K l n : ℕ} {u : ℝ}

/-- A point where the density falls, and its length scale. -/
structure Falls (f g : ℝ → ℝ) (x θ lam : ℝ) : Prop where
  dens : Dens f g
  mem : x ∈ Ioo (0:ℝ) 1
  der : HasDerivAt f (-θ) x
  slope : 0 < θ
  pos : 0 < f x
  len : 0 < lam
  scale : θ^2*lam^3 = 4*f x

/-- n^{1/3}. -/
def cube (n : ℕ) : ℝ := (n:ℝ)^(1/3:ℝ)

/-- The unit of height, n^{2/3} / (θλ²/2). -/
def rho (θ lam : ℝ) (n : ℕ) : ℝ := cube n ^ 2 / (θ*lam^2/2)

/-- The slope of the line. -/
def line (f : ℝ → ℝ) (x θ lam u : ℝ) (n : ℕ) : ℝ := f x + u*(θ*lam)/cube n

/-- The point at time t. -/
def at_ (x lam : ℝ) (n : ℕ) (t : ℝ) : ℝ := x + t*(lam/cube n)

/-- The mesh of width 1/l, with x at the index m. -/
def mesh (x lam : ℝ) (m l n : ℕ) (j : ℕ) : ℝ := at_ x lam n (((j:ℝ)-m)/l)

theorem cube_nonneg (n : ℕ) : 0 ≤ cube n := by unfold cube; positivity
theorem cube_pos (hn : 0 < n) : 0 < cube n := by unfold cube; positivity
theorem cube_pow (n : ℕ) : cube n ^ 3 = n := by
  rw [cube, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
theorem cube_atTop : Tendsto cube atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
theorem unit_tendsto (lam : ℝ) : Tendsto (fun n => lam/cube n) atTop (𝓝 0) :=
  cube_atTop.const_div_atTop lam

/-- Second order expansion of the distribution function. -/
theorem prim_expand (hf : Continuous f) (hd : HasDerivAt f (-θ) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h, |h| ≤ δ → |prim f (x+h) - prim f x - f x*h + θ*h^2/2| ≤ ε*h^2 := by
  have h1 := (hasDerivAt_iff_isLittleO_nhds_zero.mp hd).def hε
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.mp h1
  refine ⟨δ/2, by positivity, fun h hh => ?_⟩
  let φ (y : ℝ) : ℝ := prim f (x+y) - prim f x - f x*y + θ*y^2/2
  have hφ (y : ℝ) : HasDerivAt φ (f (x+y) - f x + θ*y) y := by
    have h3 : HasDerivAt (fun y => prim f (x+y)) (f (x+y)) y :=
      (prim_deriv hf (x+y)).comp_const_add x y
    have h4 := ((h3.sub_const (prim f x)).sub ((hasDerivAt_id' y).const_mul (f x))).add
      (((hasDerivAt_pow 2 y).const_mul θ).div_const 2)
    convert h4 using 1
    simp; ring
  have h5 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ)
    (s := Icc (-|h|) |h|) (x := 0) (y := h) (C := ε*|h|)
    (fun y _ => (hφ y).hasDerivWithinAt) (fun y hy => ?_) (convex_Icc _ _)
    ⟨by linarith [abs_nonneg h], abs_nonneg h⟩ (abs_le.mp le_rfl)
  · have h6 : φ 0 = 0 := by simp [φ]
    rw [h6, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h5
    refine h5.trans_eq ?_
    rw [mul_assoc, abs_mul_abs_self]; ring
  · have hy' : |y| ≤ |h| := abs_le.mpr hy
    have h7 := h2 (y := y) (by rw [dist_zero_right, Real.norm_eq_abs]; linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at h7
    rw [Real.norm_eq_abs]
    calc _ = |f (x+y) - f x - y * -θ| := by congr 1; ring
      _ ≤ ε*|y| := h7
      _ ≤ _ := by gcongr

namespace Falls
variable (h : Falls f g x θ lam)
include h

theorem unit : 0 < θ*lam^2/2 := by have := h.slope; have := h.len; positivity
theorem unit_sq : (θ*lam^2/2)^2 = f x*lam := by linear_combination lam/4*h.scale
theorem rho_nonneg (n : ℕ) : 0 ≤ rho θ lam n := div_nonneg (sq_nonneg _) h.unit.le

/-- **The deterministic part.** -/
theorem drift_limit (K : ℕ) (u : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ K →
    |rho θ lam n * (prim f (at_ x lam n t) - prim f x - line f x θ lam u n * (at_ x lam n t - x)) +
      (t^2 + 2*u*t)| ≤ ε := by
  have hc := h.unit
  have hlam := h.len
  set c := θ*lam^2/2
  let ε' := ε*c/(lam^2*(K^2+1))
  obtain ⟨δ, hδ, h1⟩ := prim_expand h.dens.cont h.der (show 0 < ε' by positivity)
  have h2 : Tendsto (fun n => K*(lam/cube n)) atTop (𝓝 0) := by
    simpa using (unit_tendsto lam).const_mul (K:ℝ)
  filter_upwards [h2.eventually_le_const hδ, eventually_gt_atTop 0] with n hn hn0 t ht
  have hT := cube_pos hn0
  have h3 := h1 (t*(lam/cube n)) (by
    rw [abs_mul, abs_of_pos (div_pos hlam hT)]
    exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans hn)
  have e : rho θ lam n * (prim f (at_ x lam n t) - prim f x -
      line f x θ lam u n * (at_ x lam n t - x)) + (t^2 + 2*u*t) =
      rho θ lam n * (prim f (x + t*(lam/cube n)) - prim f x - f x*(t*(lam/cube n)) +
        θ*(t*(lam/cube n))^2/2) := by
    have h4 : rho θ lam n * (θ*(t*(lam/cube n))^2/2) = t^2 := by
      simp only [rho]; have := h.slope; field_simp
    have h5 : rho θ lam n * (u*(θ*lam)/cube n * (t*(lam/cube n))) = 2*u*t := by
      simp only [rho]; have := h.slope; field_simp
    simp only [at_, line]
    linear_combination -h4-h5
  rw [e, abs_mul, abs_of_nonneg (h.rho_nonneg n)]
  refine (mul_le_mul_of_nonneg_left h3 (h.rho_nonneg n)).trans ?_
  have h6 : rho θ lam n * (ε'*(t*(lam/cube n))^2) = ε*(t^2/(K^2+1)) := by
    have h7 : 2*c = θ*lam^2 := by simp only [c]; ring
    have := h.slope
    simp only [rho, ε']; field_simp; linear_combination t^2*h7
  rw [h6]
  refine mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr ?_)
  nlinarith [sq_abs t, abs_nonneg t]

theorem mesh_mono (m l n : ℕ) : Monotone (mesh x lam m l n) := by
  intro i j hij
  have := cube_nonneg n
  have := h.len
  unfold mesh at_
  gcongr

omit h in
theorem mesh_tendsto (m l j : ℕ) : Tendsto (fun n => mesh x lam m l n j) atTop (𝓝 x) := by
  simpa [mesh, at_] using ((unit_tendsto lam).const_mul (((j:ℝ)-m)/l)).const_add x

theorem mesh_inside (m l : ℕ) : ∀ᶠ n in atTop, 0 ≤ mesh x lam m l n 0 ∧
    mesh x lam m l n (2*m) ≤ 1 :=
  ((mesh_tendsto m l 0).eventually_const_le h.mem.1).and
    ((mesh_tendsto m l (2*m)).eventually_le_const h.mem.2)

/-- The scaled probability of a cell. -/
theorem cell_tendsto (m : ℕ) (hl : 0 < l) (j : ℕ) :
    Tendsto (fun n : ℕ => l*cube n*cellProb f (mesh x lam m l n) j) atTop (𝓝 (f x*lam)) := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hlam := h.len
  have e (n : ℕ) : mesh x lam m l n (j+1) - mesh x lam m l n j = lam/cube n/l := by
    simp only [mesh, at_]; push_cast; field_simp; ring
  have h1 := mean_tendsto h.dens.cont (l := fun n => mesh x lam m l n j)
    (r := fun n => mesh x lam m l n (j+1)) (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : 0 < lam/cube n/l := div_pos (div_pos hlam (cube_pos hn)) hl'
      linarith [e n]) (mesh_tendsto m l j) (mesh_tendsto m l (j+1))
  refine (h1.mul_const lam).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have := cube_pos hn
  rw [e, cellProb]; field_simp

theorem cell_zero (m l j : ℕ) :
    Tendsto (fun n : ℕ => cellProb f (mesh x lam m l n) j) atTop (𝓝 0) := by
  have h1 := ((prim_cont h.dens.cont).tendsto x).comp (mesh_tendsto (lam := lam) m l (j+1))
  have h2 := ((prim_cont h.dens.cont).tendsto x).comp (mesh_tendsto (lam := lam) m l j)
  simpa [cellProb] using h1.sub h2

/-- **The scaled count errors near x**: bound for closed sets. -/
theorem point_closed (m : ℕ) (hl : 0 < l) {A : Set (EuclideanSpace ℝ (Fin (2*m)))}
    (hA : IsClosed A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (iidLaw (densLaw f) n).real
      {X | errVec f (√l*(rho θ lam n/n)) (mesh x lam m l n) (2*m) X ∈ A} ≤
      gaussLaw.real {g | limitVec 1 (2*m) g ∈ A} + ε := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hc := h.unit
  have e (n : ℕ) (hn : 0 < n) : rho θ lam n/n = (θ*lam^2/2)⁻¹ * (cube n)⁻¹ := by
    have := cube_pos hn
    rw [rho, ← cube_pow n]; field_simp
  refine cells_closed h.dens (fun n => h.mesh_mono m l n)
    (s := fun n => √l*(rho θ lam n/n))
    (fun n => mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (h.rho_nonneg n) (Nat.cast_nonneg n)))
    ?_ (h.mesh_inside m l) (fun j _ => ?_) (fun j _ => h.cell_zero m l j) hA hε
  · have h1 : Tendsto (fun n => √l*((θ*lam^2/2)⁻¹ * (cube n)⁻¹)) atTop
        (𝓝 (√l*((θ*lam^2/2)⁻¹*0))) :=
      ((tendsto_inv_atTop_zero.comp cube_atTop).const_mul _).const_mul _
    rw [mul_zero, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [e n hn]
  · have h1 := (h.cell_tendsto m hl j).const_mul ((f x*lam)⁻¹)
    rw [inv_mul_cancel₀ (mul_pos h.pos h.len).ne'] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h2 := cube_pos hn
    rw [e n hn, mul_pow, Real.sq_sqrt hl'.le, mul_pow, inv_pow, h.unit_sq]
    have h3 := cube_pow n
    have := h.pos
    have := h.len
    field_simp
    linear_combination cellProb f (mesh x lam m l n) j*h3

end Falls

end OracleCount.TautString
