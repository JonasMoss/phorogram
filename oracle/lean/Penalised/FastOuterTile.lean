module
public import Penalised.FastOuterDelete
public import Penalised.FastOuterCompare
import Mathlib.Tactic

/-! The two physical comparisons in (2) of the exterior argument, with
the empty approximation error and the global fitting tolerance explicit.
The no-cut alternative only excludes cuts in the open tile. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterTile
open Real Set ShapeInterface OuterFrame OuterTable OuterCompare
open OracleCount.Penalised.Local

variable {n : ℕ} {X : Fin n → ℝ} {D : Bins} {f g : ℝ → ℝ}
    {w y h τ ρ α z v σ a L ξ t u l r η δ ε R p q b U M P C : ℝ} {W : Path}

def loss (α v U C L ε : ℝ) :=
  1/v^α + 2*ε + OuterDelete.coeff α U C * log L / v^α

structure Site (f g : ℝ → ℝ) (X : Fin n → ℝ) (D : Bins)
    (w y h τ ρ α z v L η δ R p q b U M P C : ℝ) : Prop where
  setup : ShapeIsolate.Setup f g X α z b U w h L p q M R C
  fit : NearMax w 1 (criterion α z X) D
  price : L ≤ z
  shape : ShapeIsolate.Shape f X D p q h L R δ z (7+ShapeIsolate.slack α b)
  spacing : Spacing D (h/L^6) h ρ η p q P
  cut : h/L^6 < δ*h
  floor : ShapeResidual.cutoff b M ≤ δ
  radius : 0 < R
  small : w ≤ h*(ρ/2)
  time : 0 ≤ τ
  height : 0 < v
  tol : 0 < η
  tight : 10*η ≤ ρ
  short : 10*τ ≤ ρ
  scale : h/L^6 ≤ η*h
  before : p ≤ y-32*(R*h)
  after : y+h*τ+32*(R*h) ≤ q
  left : p ≤ y-(P+η)*h
  right : y+τ*h+(P+η)*h ≤ q

namespace Site

variable (S : Site f g X D w y h τ ρ α z v L η δ R p q b U M P C)
include S

theorem ends : 0 ≤ y ∧ y+h*τ ≤ 1 ∧ w ≤ 1 := by
  have hr := mul_pos S.radius S.setup.calibrated.pos
  have hl : 0 ≤ y := by linarith only [S.setup.left,S.before,hr]
  have hb : y+h*τ ≤ 1 := by linarith only [S.setup.right,S.after,hr]
  obtain ⟨e,he,_⟩ := S.fit.valid.1.covers 0 (left_mem_Ico.mpr zero_lt_one)
  have hp := S.fit.valid.1.proper e he
  exact ⟨hl,hb,by linarith only [hp.1,hp.2.2,S.fit.valid.2 _ he]⟩

theorem regular (ht : t ∈ Icc 0 τ) (c : Cut D (h/L^6) l (y+h*t) u r) :
    ShapeAnchor.Regular ((l-y)/h) ((r-y)/h) τ ρ η := by
  have hh := S.setup.calibrated.pos
  exact ShapeCore.anchors S.fit.valid.1 c S.spacing hh S.tol S.tight S.short S.scale
    S.left S.right (by linarith only [mul_le_mul_of_nonneg_left ht.2 hh.le])
    ((le_add_of_nonneg_right (mul_nonneg hh.le ht.1)).trans (c.ordered S.fit.valid.1).2.1)

theorem selected (he : 0 ≤ ε) (hu : Uniform X w y h τ ρ α z v σ a L ξ ε W)
    (ht : t ∈ Icc 0 τ) (c : Cut D (h/L^6) l (y+h*t) u r) :
    ∃ F, Allowed w y h τ ρ ((l-y)/h) ((r-y)/h) F ∧
      Leads (full X w y h τ ρ α z v σ a L ξ) W t
        (row X y h α z v σ a L ((l-y)/h) ((r-y)/h) F) (loss α v U C L ε) := by
  have hh := S.setup.calibrated.pos
  obtain ⟨hy,hb,hw⟩ := S.ends
  refine lead S.fit hh S.setup.width hw S.small hy hb S.height he hu ht c (S.regular ht c) ?_
  exact OuterDelete.buffered_cut S.setup S.price S.fit.valid S.shape S.cut S.floor c
    (by linarith only [S.before,mul_nonneg hh.le ht.1])
    (by linarith only [S.after,mul_le_mul_of_nonneg_left ht.2 hh.le]) S.height

theorem comparison (he : 0 ≤ ε) (hu : Uniform X w y h τ ρ α z v σ a L ξ ε W) :
    Compared D (h/L^6) y h (full X w y h τ ρ α z v σ a L ξ) W (loss α v U C L ε) := by
  have hh := S.setup.calibrated.pos
  obtain ⟨hy,hb,hw⟩ := S.ends
  constructor
  · intro hn x hx
    have hnone : ∀ A s u B, s ∈ Ioo y (y+h*τ) → ¬ Cut D (h/L^6) A s u B := by
      intro A s u B hs c
      have ht : (s-y)/h ∈ Ioo 0 τ := ⟨div_pos (sub_pos.mpr hs.1) hh,
        (div_lt_iff₀ hh).mpr (by linarith only [hs.2])⟩
      exact hn _ ht ⟨A,u,B,by simpa only [mul_div_cancel₀ _ hh.ne',add_sub_cancel] using c⟩
    have hskip := OuterDelete.no_cut_best_open S.setup S.price S.fit.valid S.shape
      S.cut S.floor S.radius (le_add_of_nonneg_right (mul_nonneg hh.le S.time))
      S.before S.after hnone S.height
    change x ≤ OuterSkip.best w y (y+h*τ) α z v X + loss α v U C L ε
    unfold loss
    linarith only [hskip,he,upper S.fit hh S.setup.width hw S.small hy hb S.height he hu x hx]
  · rintro t ht ⟨l,u,r,c⟩
    obtain ⟨F,_,hF⟩ := S.selected he hu ht c
    exact ⟨_,hF⟩

end Site
end OracleCount.Penalised.Extreme.Fast.OuterTile
