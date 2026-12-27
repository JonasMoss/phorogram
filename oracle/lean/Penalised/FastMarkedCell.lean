module
public import Penalised.FastMarkedBias
import Mathlib.Tactic

/-! A simultaneous expansion on every admissible short interval. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.MarkedCell
open Real MeasureTheory Set Filter Topology MarkedBase MarkedBias ShapePacking ScanSampleRate
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {e : ℝ × ℝ} {X : Fin n → ℝ}
  {b U γ ε T K w h L : ℝ}

structure Model (f g : ℝ → ℝ) (b U T : ℝ) : Prop where
  dens : Dens f g
  pos : 0 < b
  lower : ∀ x ∈ Icc (0:ℝ) 1, b ≤ f x
  upper : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ U
  nn : 0 ≤ T
  lip : Lip f T

theorem Model.positive (H : Model f g b U T) (x) (hx : x ∈ Icc (0:ℝ) 1) : 0 < f x :=
  H.pos.trans_le (H.lower x hx)

theorem Model.slopes (H : Model f g b U T) : Slopes f b U :=
  ShapeHeight.slopes H.dens.cont H.lower H.upper

theorem Model.ordered (H : Model f g b U T) : b ≤ U :=
  (H.lower 0 (left_mem_Icc.mpr zero_le_one)).trans (H.upper 0 (left_mem_Icc.mpr zero_le_one))

def cost (γ : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (L : ℝ) (e : ℝ × ℝ) :=
  (n:ℝ)/L * MarkedBase.cell γ f X e

def noise (f : ℝ → ℝ) (X : Fin n → ℝ) (L : ℝ) (e : ℝ × ℝ) :=
  L⁻¹ * square (densLaw f) X e

theorem noise_nn (hL : 0 < L) : 0 ≤ noise f X L e := by
  unfold noise square
  positivity

private theorem combine {a d Z V G Y W C J : ℝ} (hL : 0 < L)
    (h₁ : |a*G| ≤ C) (h₂ : |a*d*(W-Y)| ≤ J) (h₃ : |a*d*Y - V*Z| ≤ ε*Z)
    (h₄ : C+J ≤ ε*L) :
    |a/L*(G+d*W) - V*(L⁻¹*Z)| ≤ ε*(1+L⁻¹*Z) := by
  rw [← mul_le_mul_iff_right₀ hL,
    (show L*|a/L*(G+d*W) - V*(L⁻¹*Z)| =
      |L*(a/L*(G+d*W) - V*(L⁻¹*Z))| by rw [abs_mul,abs_of_pos hL])]
  rw [show L*(a/L*(G+d*W) - V*(L⁻¹*Z)) = a*G + a*d*(W-Y) + (a*d*Y - V*Z) by
        field_simp; ring,
    show L*(ε*(1+L⁻¹*Z)) = ε*L+ε*Z by field_simp]
  exact (abs_add_le ..).trans (add_le_add
    (((abs_add_le ..).trans (add_le_add h₁ h₂)).trans h₄) h₃)

def Accurate (γ : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (w h L ε : ℝ) : Prop :=
  ∀ e : ℝ × ℝ, Bias.Inside e → w ≤ e.2-e.1 → e.2-e.1 ≤ h/L^6 →
    |cost γ f X L e - (f e.1)^γ*noise f X L e| ≤ ε*(1+noise f X L e)

/-- The tolerance is fixed before observing any sample or selecting a partition. -/
theorem uniform {ι : Type*} {l : Filter ι} {N : ι → ℕ} {V H W : ι → ℝ}
    (reg : Regime l N V H W) (P : Model f g b U T) (hg : 0 ≤ γ) (K : ℝ) (he : 0 < ε) :
    ∀ᶠ i in l, ∀ X : Fin (N i) → ℝ, ShapeHeight.Heights f X (W i) b U K →
      Accurate γ f X (W i) (H i) (V i) ε := by
  obtain ⟨m,B,hm,h1,hm',hB,hF⟩ := power_range P.dens.cont P.positive P.pos U
  obtain ⟨C,hC,hk⟩ := curvature_cap hm (h1.1.trans h1.2) γ
  obtain ⟨δ,hδ,hd⟩ := MarkedTaylor.local_quadratic hg hm B he
  have ht := (ShapeHeight.rate_limit reg K).add (reg.h_zero.const_mul T)
  rw [mul_zero,add_zero] at ht
  filter_upwards [reg.size.eventually (eventually_ge_atTop 2),reg.pos,reg.cube,
    reg.level.eventually (eventually_ge_atTop 1),ht.eventually (gt_mem_nhds hδ),
    (reg.level.const_mul_atTop he).eventually (eventually_ge_atTop (C*T^2+2*C*B*B))]
    with i hn hh hc hL hδ' hbound X hx e hi hw hs
  have hy := hx _ _ hi.1 hi.2.2 hw
  let y := sampleHeight X e.1 e.2
  let A := Bias.avg f e
  have hu := hF e.1 ⟨hi.1,hi.2.1.le.trans hi.2.2⟩
  obtain ⟨x,hx',hx''⟩ := Bias.avg_attained P.dens.cont hi
  have hA : A ∈ Icc m B := by
    rw [show A = f x from hx''.symm]
    exact hF x (Icc_subset_Icc hi.1 hi.2.2 (Ioo_subset_Icc_self hx'))
  have hy' : y ∈ Icc m B := ⟨hm'.trans hy.2.2.1,hy.2.2.2.trans hB⟩
  have hos : |A-f e.1| ≤ T*H i := by
    rw [abs_sub_comm]
    exact (oscillation P.dens.cont P.nn P.lip hi (left_mem_Icc.mpr hi.2.1.le)).trans
      (mul_le_mul_of_nonneg_left (hs.trans (div_le_self hh.le (one_le_pow₀ hL))) P.nn)
  have hrate : |y-A|+|A-f e.1| < δ := (add_le_add hy.2.1 hos).trans_lt hδ'
  have ht' := hd hA hy' hu ((le_add_of_nonneg_left (abs_nonneg _)).trans_lt hrate)
    ((abs_sub_le y A (f e.1)).trans_lt hrate)
  have hz := ShapeResidual.score_eq P.dens P.slopes P.pos hn hi.1 hi.2.1 hi.2.2 X
  have hst := MarkedTaylor.scaled (mul_nonneg (Nat.cast_nonneg (N i))
    (sub_nonneg.mpr hi.2.1.le)) (hm.trans_le hA.1) hz ht'
  have hproj := projection P.dens.cont hg hm hC hk hF P.nn P.lip hi hA (small_cube hh hL hc hs)
  have hmix := smoothing hg hm h1 hC hk hn hi hA hy'
  unfold cost MarkedBase.cell noise powerDev
  rw [Bias.decomposition P.dens.cont ((Bias.phi_cont hg).comp P.dens.cont) hi]
  exact combine (zero_lt_one.trans_le hL) hproj hmix hst hbound

end OracleCount.Penalised.Extreme.Fast.MarkedCell
