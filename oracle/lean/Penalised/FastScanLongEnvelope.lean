module
public import Penalised.FastModulus
public import Penalised.FastScanPower
public import H1Counts.Public
import Mathlib.Tactic

/-! The observed path on the entire enlargement, including points to the
left of its center. One exceptional set suffices for all subintervals
and both signs. At a support endpoint we truncate the physical window. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanLongEnvelope
open MeasureTheory Set Real ScanPower

def window (y h R : ℝ) := Icc (max 0 (y-h*R)) (min 1 (y+h*R))
def size (U M R : ℝ) := 2*R*(U+M*R)
def K (b U M R : ℝ) := (2*(√(size U M R+1)*√12+4) + M*R^2)/√b

variable {f : ℝ → ℝ} {y h R U b M L σ t x : ℝ} {n : ℕ} {X : Fin n → ℝ}

theorem K_pos (hb : 0 < b) (hm : 0 ≤ M) (U R : ℝ) : 0 < K b U M R := by
  unfold K
  positivity

theorem slope_of_derivative {F : ℝ → ℝ}
    (hf : ∀ x ∈ window y h R, HasDerivAt f (F x) x)
    (hd : ∀ x ∈ window y h R, |F x| ≤ M) :
    ∀ᵐ x : ℝ, x ∈ window y h R → |deriv f x| ≤ M := by
  refine ae_of_all _ fun x hx => ?_
  rw [(hf x hx).deriv]
  exact hd x hx

theorem mem_window : x ∈ window y h R ↔ x ∈ Icc (0:ℝ) 1 ∧ |x-y| ≤ h*R := by
  simp only [window,mem_Icc,max_le_iff,le_min_iff,abs_le]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;> exact ⟨⟨by linarith,by linarith⟩,
    by linarith,by linarith⟩

private theorem between {z : ℝ} (hy : y ∈ window y h R) (hx : x ∈ window y h R)
    (hz : z ∈ uIoc y x) : z ∈ window y h R :=
  uIcc_subset_Icc hy hx (uIoc_subset_uIcc hz)

/-- The derivative only needs to be bounded almost everywhere locally. -/
theorem oscillation (hf : H1Density f) (hy : y ∈ window y h R) (hm : 0 ≤ M)
    (hd : ∀ᵐ z : ℝ, z ∈ window y h R → |deriv f z| ≤ M) (hx : x ∈ window y h R) :
    |f x - f y| ≤ M * (h*R) := by
  have hi := hf.dens.ftc y x
  rw [ext_eq (mem_window.mp hx).1,ext_eq (mem_window.mp hy).1] at hi
  rw [hi, ← norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := M) ?_).trans
    (mul_le_mul_of_nonneg_left (mem_window.mp hx).2 hm)
  filter_upwards [hd] with z hz hz'
  rw [norm_eq_abs, Set.indicator]
  split
  · exact hz (between hy hx hz')
  · simpa

theorem bias (hf : H1Density f) (hy : y ∈ window y h R) (hm : 0 ≤ M)
    (hd : ∀ᵐ z : ℝ, z ∈ window y h R → |deriv f z| ≤ M) (hx : x ∈ window y h R) :
    |prim (ext f) x - prim (ext f) y - (x-y)*f y| ≤ M * h^2 * R^2 := by
  have he : prim (ext f) x - prim (ext f) y - (x-y)*f y =
      ∫ z in y..x, ext f z - f y := by
    rw [intervalIntegral.integral_sub (hf.dens.cont.intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,prim_sub hf.dens.cont]
  rw [he,← norm_eq_abs]
  have hu : 0 ≤ h*R := (abs_nonneg _).trans (mem_window.mp hx).2
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * (h*R)) ?_).trans ?_
  · intro z hz
    have hz' := between hy hx hz
    rw [norm_eq_abs,ext_eq (mem_window.mp hz').1]
    exact oscillation hf hy hm hd hz'
  exact (mul_le_mul_of_nonneg_left (mem_window.mp hx).2
    (mul_nonneg hm hu)).trans_eq (by ring)

theorem mass (hf : H1Density f) (hy : y ∈ window y h R) (hu : f y ≤ U)
    (hm : 0 ≤ M) (hr : 0 ≤ R) (hh : h ≤ 1)
    (hd : ∀ᵐ z : ℝ, z ∈ window y h R → |deriv f z| ≤ M) :
    prim (ext f) (min 1 (y+h*R)) - prim (ext f) (max 0 (y-h*R)) ≤ h * size U M R := by
  have hU := (hf.nonneg y (mem_window.mp hy).1).trans hu
  have h₁ := max_le_iff.mp hy.1
  have h₂ := le_min_iff.mp hy.2
  have hl : max 0 (y-h*R) ≤ min 1 (y+h*R) := hy.1.trans hy.2
  rw [prim_sub hf.dens.cont]
  refine (intervalIntegral.integral_mono_on hl (hf.dens.cont.intervalIntegrable _ _)
    (intervalIntegrable_const (μ := volume) (c := U+M*R)) ?_).trans ?_
  · intro z hz
    rw [ext_eq (mem_window.mp hz).1]
    have hv := (abs_le.mp (oscillation hf hy hm hd hz)).2
    have hs := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr hh) hm
    linarith
  rw [intervalIntegral.integral_const,smul_eq_mul]
  have hw : min 1 (y+h*R) - max 0 (y-h*R) ≤ 2*h*R := by
    linarith only [min_le_right 1 (y+h*R),le_max_right 0 (y-h*R)]
  exact (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ U+M*R)).trans_eq
    (by unfold size; ring)


private theorem radius_le {N D m : ℝ} (hl : 1 ≤ L) (hn : L ≤ N)
    (hm : m ≤ N*D) :
    radius m (6*L) ≤ 2*(√(D+1)*√12+4) * √N * √L := by
  have hp := zero_lt_one.trans_le hl
  have hq := hp.trans_le hn
  have hs : √(m+1) ≤ √N * √(D+1) := by
    rw [← sqrt_mul hq.le]
    exact sqrt_le_sqrt (by linarith)
  have hu : L ≤ √N*√L := by
    calc L = √L*√L := by rw [← sq,sq_sqrt hp.le]
         _ ≤ _ := mul_le_mul_of_nonneg_right (sqrt_le_sqrt hn) (sqrt_nonneg L)
  unfold radius
  rw [show 2 * (6*L) = 12*L by ring, sqrt_mul (by norm_num : (0:ℝ) ≤ 12)]
  linarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ √12*√L),hu]

private theorem noise {v : ℝ} (hy : y ∈ window y h R) (hx : x ∈ window y h R)
    (hg : ∀ l r, max 0 (y-h*R) ≤ l → l ≤ r → r ≤ min 1 (y+h*R) →
      |n * massErr (ext f) X l r| ≤ v) :
    |(n:ℝ)*(leftCDF X x - leftCDF X y - (prim (ext f) x - prim (ext f) y))| ≤ v := by
  rcases le_total y x with h|h
  · simpa only [massErr,sampleMass_eq X h] using hg y x hy.1 h hx.2
  · rw [← abs_neg,← mul_neg,show -(leftCDF X x - leftCDF X y -
      (prim (ext f) x - prim (ext f) y)) = leftCDF X y - leftCDF X x -
        (prim (ext f) y - prim (ext f) x) by ring]
    simpa only [massErr,sampleMass_eq X h] using hg x y hx.1 h hy.2

private theorem normalize {D v N a : ℝ} (hb : 0 < b) (ha : b ≤ a)
    (hn : 0 < N) (hd : 0 ≤ D) (hv : v ≤ D*√N*√L) :
    v / √(N*a) ≤ D/√b * √L := by
  have hp := hb.trans_le ha
  rw [div_le_iff₀ (by positivity),sqrt_mul hn.le]
  refine hv.trans ?_
  calc D*√N*√L = D/√b * √L * (√N*√b) := by field_simp
       _ ≤ _ := by gcongr

theorem pathwise (hf : H1Density f) (hy : y ∈ window y h R) (hu : f y ≤ U)
    (hb : 0 < b) (ha : b ≤ f y) (hm : 0 ≤ M) (hr : 0 ≤ R) (hh : h ≤ 1)
    (hd : ∀ᵐ z : ℝ, z ∈ window y h R → |deriv f z| ≤ M)
    (hl : 1 ≤ L) (hc : (n:ℝ)*h^3 = L) (hp : 0 < h)
    (hg : ∀ l r, max 0 (y-h*R) ≤ l → l ≤ r → r ≤ min 1 (y+h*R) →
      |n * massErr (ext f) X l r| ≤ radius (n *
        (prim (ext f) (min 1 (y+h*R)) - prim (ext f) (max 0 (y-h*R)))) (6*L))
    (hσ : |σ| = 1) (ht : y+h*t ∈ window y h R) :
    |observed X (f y) σ y h t| ≤ K b U M R * √L := by
  have hL := zero_lt_one.trans_le hl
  have hn : L ≤ n*h := by
    rw [← hc]
    exact mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_of_le_one hp.le hh (by decide : 1 ≤ 3)) (Nat.cast_nonneg _)
  have hN := hL.trans_le hn
  have hmass := mul_le_mul_of_nonneg_left (mass hf hy hu hm hr hh hd) (Nat.cast_nonneg n)
  rw [← mul_assoc] at hmass
  have hnoise := (noise hy ht hg).trans (radius_le hl hn hmass)
  have hbias := bias hf hy hm hd ht
  rw [add_sub_cancel_left] at hbias
  have hs : (n:ℝ)*h^2 = √(n*h)*√L := by
    rw [← sqrt_mul hN.le,← hc,show (n:ℝ)*h*(n*h^3) = (n*h^2)^2 by ring,
      sqrt_sq (by positivity)]
  rw [observed,abs_div,abs_mul,hσ,one_mul,abs_of_nonneg (sqrt_nonneg _),K]
  refine normalize hb ha hN (by positivity) ?_
  rw [show leftCDF X (y+h*t)-leftCDF X y - h*t*f y =
    (leftCDF X (y+h*t)-leftCDF X y - (prim (ext f) (y+h*t) - prim (ext f) y)) +
      (prim (ext f) (y+h*t) - prim (ext f) y - h*t*f y) by ring,mul_add]
  refine (abs_add_le ..).trans ((add_le_add hnoise (d := (n:ℝ)*(M*h^2*R^2)) ?_).trans_eq ?_)
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hbias (Nat.cast_nonneg n)
  · linarith only [congrArg (fun q => q*(M*R^2)) hs]


/-- At Bernstein parameter 6L the bound is still proportional to √L.
The exponential tail is weakened here to the common sixth-power budget. -/
theorem envelope :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : ℝ → ℝ} {n : ℕ} {y h L b U M R : ℝ},
    H1Density f → 2 ≤ n → y ∈ Icc (0:ℝ) 1 → 0 < h → h ≤ 1 →
    1 ≤ L → (n:ℝ)*h^3 = L → 0 < b → b ≤ f y → f y ≤ U → 0 ≤ M → 0 ≤ R →
    (∀ᵐ z : ℝ, z ∈ window y h R → |deriv f z| ≤ M) → h * size U M R ≤ 1/2 →
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) n).real E ≤ C/L^6 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, X ∉ E → ∀ σ : ℝ, |σ| = 1 →
        ∀ t ∈ Icc (-R) R, y+h*t ∈ Icc (0:ℝ) 1 →
          |observed X (f y) σ y h t| ≤ K b U M R * √L := by
  obtain ⟨C,hC,h⟩ := local_modulus
  refine ⟨C,hC,?_⟩
  intro f n y h₀ L b U M R hf hn hy hp hh hl hc hb ha hu hm hr hd hw
  have hy' : y ∈ window y h₀ R :=
    mem_window.mpr ⟨hy,by rw [sub_self, abs_zero]; positivity⟩
  obtain ⟨E,hE,hbound,hgood⟩ := h _ _ hf.dens n hn _ _ (le_max_left ..)
    (hy'.1.trans hy'.2) (min_le_left ..) ((mass hf hy' hu hm hr hh hd).trans hw)
    (6*L) (by linarith)
  rw [hf.law_ext] at hbound hgood
  refine ⟨E,hE,hbound.trans ?_,?_⟩
  · have hpL := zero_lt_one.trans_le hl
    rw [div_eq_mul_inv,← exp_log (pow_pos hpL 6),← exp_neg]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (zero_le_one.trans hC)
    rw [log_pow]
    push_cast
    linarith only [log_le_self hpL.le]
  filter_upwards [hgood] with X hX he σ hσ t ht ht'
  refine pathwise hf hy' hu hb ha hm hr hh hd hl hc hp (hX he) hσ
    (mem_window.mpr ⟨ht',?_⟩)
  rw [add_sub_cancel_left,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ht) hp.le

/-- Restrict the single uniform envelope to any enlargement as needed
by the observation control theorem. Both endpoints may depend on X. -/
theorem interval {A B : ℝ} (hp : 0 < h)
    (henv : ∀ t ∈ Icc (-R) R, y+h*t ∈ Icc (0:ℝ) 1 →
      |observed X (f y) σ y h t| ≤ K b U M R * √L)
    (hA : -R ≤ A) (hB : B ≤ R) (hl : 0 ≤ y+h*A) (hr : y+h*B ≤ 1) :
    ∀ t ∈ Icc A B, |observed X (f y) σ y h t| ≤ K b U M R * √L := by
  intro t ht
  exact henv _ (Icc_subset_Icc hA hB ht)
    ⟨hl.trans (add_le_add_right (mul_le_mul_of_nonneg_left ht.1 hp.le) y),
      (add_le_add_right (mul_le_mul_of_nonneg_left ht.2 hp.le) y).trans hr⟩

end OracleCount.Penalised.Extreme.Fast.ScanLongEnvelope
