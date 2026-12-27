module
public import Penalised.FastSlopeSumOuterLead
public import Penalised.FastSlopeSumOuterNoCut
public import Penalised.FastSlopeSumOuterDelete
public import Penalised.FastSlopeSumOuterTilt
import Mathlib.Tactic

/-! The same comparison covers a mark crossing the window and the case of no collapsed cut. See oracle/notes/rare-exterior.md, A proxy for all exterior choices. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumOuterApply
open Real Set MeasureTheory ScanWinShift SlopeSumOuterFrame SlopeSumMarked SlopeSumOffer PressureValue SlopeSumOuterTable SlopeSumOuterSkip SlopeSumBounds SlopeSumFit OuterCondition ShapeInterface OuterCompare SlopeSumTrial SlopeSumOuterLaw OracleCount.Penalised.Local
open scoped Classical
variable {n k : ℕ} {Y : Fin n → ℝ} {F D : Bins} {W : Path}
  {w x y h τ ρ α p v σ a L ξ A B l r γ K u q d ε η δ M t b C U R T : ℝ}
  {f : ℝ → ℝ}

def cost (α v L K q ε C : ℝ) :=
  1/v^α + 2*ε + (C*log L + 2*K)/v^α + 2*(3*(K+q)/v^α)

theorem comparison (J : Site n k f α γ w h L p u x)
    (hfit : Trial w x (x+tileWidth h L) 1 (marked α p Y (reward γ f h L K u q Y)) D)
    (hsep : SlopeSumRunScale.Separated f Y D h L p δ R T)
    (hc : OuterEmpty.Closed Y W y h τ b U α p v σ a L ξ ε)
    (hdel : SlopeSumOuterDelete.Bound Y D α p h L C)
    (hfloor : h/L^6 < δ*h) (hR : 0 < R) (ht : 0 ≤ τ)
    (hy : x ≤ y-3*(R*h)) (hz : y+h*τ+3*(R*h) ≤ x+tileWidth h L)
    (hl : b ≤ ρ/2) (hr : 3*ρ ≤ U) (hw : w ≤ h*(ρ/2))
    (hv : 0 < v) (he : 0 ≤ ε) (hk : 0 ≤ K) (hq : 0 ≤ q)
    (hreg : ∀ A t u B, t ∈ Icc 0 τ → Cut D (h/L^6) A (y+h*t) u B →
      ShapeAnchor.Regular ((A-y)/h) ((B-y)/h) τ ρ η) :
    OuterCompare.Compared D (h/L^6) y h
      (full Y (reward γ f h L K u q Y) w x (x+tileWidth h L) y h τ ρ α p v σ a L ξ) W
      (cost α v L K q ε C) := by
  have hh := J.safe.small.1
  have hl' : x ≤ y := by linarith only [hy,mul_pos hR hh]
  have hr' : y+h*τ ≤ x+tileWidth h L := by linarith only [hz,mul_pos hR hh]
  have hC := add_nonneg hdel.nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hk)
  refine SlopeSumOuterLead.comparison J hl' hr' hc hl hr hfit (add_nonneg hk hq)
    (SlopeSumRunScale.mark hk J.tilt hq γ f _ _ hdel.level Y) hv hw he ?_ hreg ?_
  · intro hnone
    apply SlopeSumOuterNoCut.no_cut_best_open J hfit.feasible hsep hfloor hR
      (le_add_of_nonneg_right (mul_nonneg hh.le ht)) hy hz hnone hv hk hC
    intro t r B ht hr hs
    have hin := hdel.marked_pair hfit.feasible.1 ht hr hs hk J.tilt hq γ f
    dsimp only at hin
    linarith only [hin,hq]
  intro A t r B h
  exact (hdel.cut_value h hv).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (rpow_pos_of_pos hv _).le))


def factor (α l K c C : ℝ) := (1+C+2*K+6*(K+c))/l^α+2

theorem cost_le {c : ℝ} (ha : 0 ≤ α) (hl : 0 < l) (hv : l ≤ v)
    (hlog : 1 ≤ log L) (hk : 0 ≤ K) (hq : 0 ≤ q) (hq' : q ≤ c*log L)
    (he : ε ≤ 1) (hC : 0 ≤ C) :
    cost α v L K q ε C ≤ factor α l K c C * log L := by
  have ht := zero_le_one.trans hlog
  have h₁ : 1 + C*log L + 2*K + 6*(K+q) ≤ (1+C+2*K+6*(K+c))*log L := by
    linarith only [hlog,hq',mul_le_mul_of_nonneg_left hlog hk]
  have h₂ := (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ 1 + C*log L + 2*K + 6*(K+q))
    (rpow_pos_of_pos hl α) (rpow_le_rpow hl.le hv ha)).trans
      (div_le_div_of_nonneg_right h₁ (rpow_pos_of_pos hl α).le)
  unfold cost factor
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₂,he,hlog]

theorem anchors (hfit : ShapeReplace.Feasible w x (x+tileWidth h L) D)
    (hclose : ∀ e ∈ D, h/L^6 < e.2-e.1 → |(e.2-e.1)/h-ρ| < η)
    (hh : 0 < h) (he : 0 < η) (hρ : 10*η ≤ ρ) (ht : 10*τ ≤ ρ)
    (hcut : h/L^6 ≤ η*h) (ht₀ : t ∈ Icc 0 τ)
    (hf : Cut D (h/L^6) A (y+h*t) r B) :
    ShapeAnchor.Regular ((A-y)/h) ((B-y)/h) τ ρ η := by
  have h₁ : y+h*t ≤ r := hf.2.2.2.2.elim (fun h => h.ge)
    (fun h => (hfit.1.proper _ h.1).2.1.le)
  have h₂ : r-(y+h*t) ≤ η*h := by
    rcases hf.2.2.2.2 with rfl|h
    · rw [sub_self];positivity
    exact h.2.trans hcut
  have h₃ : y ≤ r := (le_add_of_nonneg_right (mul_nonneg hh.le ht₀.1)).trans h₁
  refine ShapeAnchor.regular (t := (y+h*t-y)/h) (u := (r-y)/h) he hρ ht
    (by rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hh.ne'];exact ht₀.2)
    (div_nonneg (sub_nonneg.mpr h₃) hh.le) (by gcongr) ?_ ?_ ?_
  · rwa [← sub_div,sub_sub_sub_cancel_right,div_le_iff₀ hh]
  · rw [← sub_div,sub_sub_sub_cancel_right]
    exact hclose _ hf.1 hf.2.2.1
  rw [← sub_div,sub_sub_sub_cancel_right]
  exact hclose _ hf.2.1 hf.2.2.2.1


/-- Keep the actual anchors of the empirical fit, including for a mark
crossing the right edge. Later shifts evaluate the row at these anchors. -/
structure Detailed (Y : Fin n → ℝ) (D : Bins) (y h τ ρ η α p v σ a L : ℝ)
    (tab : Table) (W : Path) (E : ℝ) : Prop where
  compared : OuterCompare.Compared D (h/L^6) y h tab W E
  selected : ∀ t ∈ Icc 0 τ, ∀ l u r, Cut D (h/L^6) l (y+h*t) u r →
    ShapeAnchor.Regular ((l-y)/h) ((r-y)/h) τ ρ η ∧
    ∃ z, Leads tab W t (ScanObserved.anchor Y α p v σ y h ((l-y)/h) ((r-y)/h) a L z) E

theorem detailed (J : Site n k f α γ w h L p u x)
    (hfit : Trial w x (x+tileWidth h L) 1 (marked α p Y (reward γ f h L K u q Y)) D)
    (hsep : SlopeSumRunScale.Separated f Y D h L p δ R T)
    (hc : OuterEmpty.Closed Y W y h τ b U α p v σ a L ξ ε)
    (hdel : SlopeSumOuterDelete.Bound Y D α p h L C)
    (hfloor : h/L^6 < δ*h) (hR : 0 < R) (ht : 0 ≤ τ)
    (hy : x ≤ y-3*(R*h)) (hz : y+h*τ+3*(R*h) ≤ x+tileWidth h L)
    (hl : b ≤ ρ/2) (hr : 3*ρ ≤ U) (hw : w ≤ h*(ρ/2))
    (hv : 0 < v) (he : 0 ≤ ε) (hk : 0 ≤ K) (hq : 0 ≤ q)
    (hreg : ∀ A t u B, t ∈ Icc 0 τ → Cut D (h/L^6) A (y+h*t) u B →
      ShapeAnchor.Regular ((A-y)/h) ((B-y)/h) τ ρ η) :
    Detailed Y D y h τ ρ η α p v σ a L
      (full Y (reward γ f h L K u q Y) w x (x+tileWidth h L) y h τ ρ α p v σ a L ξ) W
      (cost α v L K q ε C) := by
  refine ⟨comparison J hfit hsep hc hdel hfloor hR ht hy hz hl hr hw hv he hk hq hreg,?_⟩
  intro t h₁ A z B hcut
  have hh := J.safe.small.1
  have hl' : x ≤ y := by linarith only [hy,mul_pos hR hh]
  have hr' : y+h*τ ≤ x+tileWidth h L := by linarith only [hz,mul_pos hR hh]
  have hg := hreg A t z B h₁ hcut
  have hdelete := (hdel.cut_value hcut hv).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ 2*K))
      (rpow_pos_of_pos hv α).le))
  obtain ⟨F,_,h⟩ := SlopeSumOuterLead.lead J hl' hr' hc hl hr hfit (add_nonneg hk hq)
    (SlopeSumRunScale.mark hk J.tilt hq γ f _ _ hdel.level Y) hv hw he h₁ hcut hg hdelete
  exact ⟨hg,_,h⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumOuterApply
