import LocalMinimax.Average
import LocalMinimax.Tiles
import LocalMinimax.Pieces
import LocalMinimax.Unit

/-! # Densities near f

`Near f r g`: g is within r of f and is monotone where f is. The alternatives of `Base.many_blocks` are
near f (`Base.near`). -/

open Set MeasureTheory Function Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.LocalMinimax
open GeneralPilot NoUniform

/-- g is a positive density in H¹[0,1] within r of f on [0,1]. On every interval on which f is
nondecreasing so is g, and on every interval on which f is nonincreasing so is g. -/
structure Near (f : ℝ → ℝ) (r : ℝ) (g : ℝ → ℝ) : Prop where
  h1 : H1Density g
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < g x
  close : ∀ x ∈ Icc (0:ℝ) 1, |g x - f x| ≤ r
  mono : ∀ S ⊆ Icc (0:ℝ) 1, S.OrdConnected → MonotoneOn f S → MonotoneOn g S
  anti : ∀ S ⊆ Icc (0:ℝ) 1, S.OrdConnected → AntitoneOn f S → AntitoneOn g S

variable {f : ℝ → ℝ}

/-- f, continued by constants. -/
def ext (f : ℝ → ℝ) (x : ℝ) : ℝ := f (clip x)

theorem ext_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ext f x = f x := by
  rw [ext, clip_of_mem hx.1 hx.2]

theorem clip_mem (x : ℝ) : clip x ∈ Icc (0:ℝ) 1 := ⟨clip_nonneg x, clip_le_one x⟩

theorem ext_base (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hmass : ∫ x in (0:ℝ)..1, f x = 1) : ∃ lo hi lam, Base (ext f) lo hi lam := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hf.continuousOn
  obtain ⟨x₁, hx₁, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf.continuousOn
  refine ⟨f x₀, f x₁, K, ?_, hpos _ hx₀, fun x => ⟨hmin (clip_mem x), hmax (clip_mem x)⟩, K.2,
    fun x y => ?_, ?_⟩
  · exact hf.continuousOn.comp_continuous clip_cont clip_mem
  · have := hK.dist_le_mul _ (clip_mem x) _ (clip_mem y)
    rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_left (clip_lip x y) K.2)
  · have : ∫ x in (0:ℝ)..1, ext f x = ∫ x in (0:ℝ)..1, f x :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le zero_le_one] at hx
        exact ext_eq hx
    rw [this, hmass]

theorem Base.near {ι : Type} [Fintype ι] {lo hi lam δ h : ℝ} {B : Blocks ι}
    (H : Base (ext f) lo hi lam) (h0 : 0 < δ) (h1 : δ < 1) (hh : 0 ≤ h) (hB : ∀ i, B.l i ≤ h)
    (hlam : lam*h ≤ 1/2) (hF : ∀ i, StrictMonoOn (ext f) (Icc (B.a i) (B.a i + B.l i)) ∨
      StrictAntiOn (ext f) (Icc (B.a i) (B.a i + B.l i))) (θ : ι → Fin 5) :
    Near f (2*lam*(1+hi)*h) (alt (ext f) B δ θ) := by
  have hm := H.total_pos (B := B) h0 θ
  have hmn := H.mass_near h0 h1 hh hB θ
  have hS {S : Set ℝ} (h : S ⊆ Icc (0:ℝ) 1) : EqOn f (ext f) S := fun x hx => (ext_eq (h hx)).symm
  refine ⟨H.alt_h1 h0 θ, fun x _ => H.alt_pos h0 θ x, fun x hx => ?_, fun S hS1 hS2 hS3 => ?_,
    fun S hS1 hS2 hS3 => ?_⟩
  · rw [← ext_eq (f := f) hx]
    have hm2 : 1/2 ≤ total (ext f) B δ θ := by linarith [(abs_le.mp hmn).1]
    have e : alt (ext f) B δ θ x - ext f x =
        ((ext f (move B δ θ x) - ext f x) + ext f x * (1 - total (ext f) B δ θ)) /
          total (ext f) B δ θ := by
      unfold alt; field_simp; ring
    have a1 : |ext f (move B δ θ x) - ext f x| ≤ lam*h :=
      (H.lip _ _).trans (mul_le_mul_of_nonneg_left (move_near h0 h1 hh hB x) H.lam0)
    have a2 : |ext f x * (1 - total (ext f) B δ θ)| ≤ hi*(lam*h) := by
      have := H.mem x
      rw [abs_mul, abs_of_pos (H.pos.trans_le this.1), abs_sub_comm]
      exact mul_le_mul this.2 hmn (abs_nonneg _) (H.pos.le.trans (this.1.trans this.2))
    have hi0 : 0 ≤ hi := H.pos.le.trans ((H.mem 0).1.trans (H.mem 0).2)
    have hlh : 0 ≤ lam*h := mul_nonneg H.lam0 hh
    rw [e, abs_div, abs_of_pos hm, div_le_iff₀ hm]
    refine (abs_add_le _ _).trans ((add_le_add a1 a2).trans ?_)
    have : 0 ≤ lam*h + hi*(lam*h) := by positivity
    nlinarith
  · have := move_monoOn (B := B) (θ := θ) h0 h1 hS2 hF (hS3.congr (hS hS1))
    exact fun x hx y hy hxy => div_le_div_of_nonneg_right (this hx hy hxy) hm.le
  · have := move_antiOn (B := B) (θ := θ) h0 h1 hS2 hF (hS3.congr (hS hS1))
    exact fun x hx y hy hxy => div_le_div_of_nonneg_right (this hx hy hxy) hm.le

end OracleCount.LocalMinimax
