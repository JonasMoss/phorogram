module
public import Penalised.FastSlopeSumOuterLaw
import Mathlib.Tactic

/-! Compare all exterior rows, including a no-cut rival, with the selected local interface. See oracle/notes/rare-exterior.md, A proxy for all exterior choices. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumOuterLead
open Real Set MeasureTheory ScanWinShift SlopeSumOuterFrame SlopeSumMarked SlopeSumOffer PressureValue SlopeSumOuterTable SlopeSumOuterSkip SlopeSumBounds SlopeSumFit OuterCondition ShapeInterface OuterCompare SlopeSumTrial SlopeSumOuterLaw OracleCount.Penalised.Local
open scoped Classical
variable {n k : ℕ} {Y : Fin n → ℝ} {F D : Bins} {W : Path}
  {w x y h τ ρ α p v σ a L ξ A B l r γ K u q d ε η δ M t b C U : ℝ}
  {f : ℝ → ℝ} {H : ℝ × ℝ → ℝ}

theorem allowance (hK : 0 ≤ K) (hmark : ∀ e, |H e| ≤ K) (hv : 0 < v)
    (α A B t u : ℝ) : |(∑ e ∈ ShapeSwap.bins A B t u, H e)/v^α| ≤ 3*K/v^α := by
  have hc : ((ShapeSwap.bins A B t u).card:ℝ) ≤ 3 := by
    norm_cast
    unfold ShapeSwap.bins
    split
    · exact (Finset.card_union_le ..).trans (by simp)
    refine (Finset.card_union_le ..).trans ?_
    exact (Nat.add_le_add_right (Finset.card_union_le ..) _).trans (by simp)
  rw [abs_div,abs_of_pos (rpow_pos_of_pos hv α)]
  apply div_le_div_of_nonneg_right _ (rpow_pos_of_pos hv α).le
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun e _ => hmark e)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hK

variable (J : Site n k f α γ w h L p u x) (hy : x ≤ y) (hb : y+h*τ ≤ x+tileWidth h L)
    (hc : OuterEmpty.Closed Y W y h τ b U α p v σ a L ξ ε)
    (hl : b ≤ ρ/2) (hr : 3*ρ ≤ U)
include J hc hl hr

theorem approx (hf : Allowed w x (x+tileWidth h L) y h τ ρ A B F)
    (ht : t ∈ Icc 0 τ) (H : ℝ × ℝ → ℝ) :
    |outside α p v Y H (y+h*A) (y+h*B) F +
      ShapeSwap.value α p v Y (y+h*A) (y+h*B) (y+h*t) (y+h*t) -
      ScanWinShift.value (full Y H w x (x+tileWidth h L) y h τ ρ α p v σ a L ξ) W t
        (row Y H y h α p v σ a L A B F)| ≤ ε := by
  obtain ⟨h₁,_,h₂⟩ := hf.frame.valid.1.proper _ hf.frame.span
  exact hc A B (by linarith only [hr,hf.left]) (hf.right.trans hr) (J.left.trans h₁)
    (h₂.trans J.right) ((add_le_add_right hl A).trans hf.before)
    ((add_le_add_right hl τ).trans hf.after) _ _ rfl rfl rfl t ht

variable (hfit : Trial w x (x+tileWidth h L) δ (marked α p Y H) D)
    (hK : 0 ≤ K) (hmark : ∀ e, |H e| ≤ K) (hv : 0 < v)
    (hw : w ≤ h*(ρ/2)) (he : 0 ≤ ε)
include hy hb hfit hK hmark hv hw he

theorem upper (z : ℝ)
    (hz : z ∈ rivals (full Y H w x (x+tileWidth h L) y h τ ρ α p v σ a L ξ) W ∅) :
    z ≤ (∑ e ∈ D, marked α p Y H e)/v^α + δ/v^α + ε + 3*K/v^α := by
  rcases hz with h|⟨t,ht,_,e,⟨A,B,F,hf,rfl⟩,rfl⟩
  · rw [h]
    exact ((best_le_near J hy hb hv hfit).trans (le_add_of_nonneg_right he)).trans
      (le_add_of_nonneg_right (by positivity))
  have h₁ := hf.frame.bound J.safe.width hv hfit (hf.fits J.safe.small.1 hw ht)
  have h₂ := (abs_le.mp (approx J hc hl hr hf ht H)).1
  have h₃ := (abs_le.mp (allowance hK hmark hv α (y+h*A) (y+h*B) (y+h*t) (y+h*t))).1
  linarith only [h₁,h₂,h₃]

theorem lead (ht : t ∈ Icc 0 τ) (hcut : Cut D d l (y+h*t) r B)
    (hg : ShapeAnchor.Regular ((l-y)/h) ((B-y)/h) τ ρ η)
    (hdel : ShapeSwap.value α p v Y l B (y+h*t) r ≤
      ShapeSwap.value α p v Y l B (y+h*t) (y+h*t) + C) :
    ∃ F, Allowed w x (x+tileWidth h L) y h τ ρ ((l-y)/h) ((B-y)/h) F ∧
      Leads (full Y H w x (x+tileWidth h L) y h τ ρ α p v σ a L ξ) W t
        (row Y H y h α p v σ a L ((l-y)/h) ((B-y)/h) F)
        (δ/v^α + 2*ε + C + 2*(3*K/v^α)) := by
  have hh := J.safe.small.1
  obtain ⟨F,hf,hval⟩ := SlopeSumOuterFrame.selected hfit.feasible J.safe.width hh hcut hg α p v Y H
  refine ⟨F,hf,⟨_,_,_,hf,rfl⟩,fun z hz => ?_⟩
  have h₁ := (abs_le.mp (approx J hc hl hr hf ht H)).2
  simp only [mul_div_cancel₀ _ hh.ne',add_sub_cancel] at h₁
  have h₂ := (abs_le.mp (allowance hK hmark hv α l B (y+h*t) r)).2
  linarith only [hval,h₁,h₂,hdel,upper J hy hb hc hl hr hfit hK hmark hv hw he z hz]


theorem comparison
    (hmiss : (∀ A t u B, t ∈ Ioo y (y+h*τ) → ¬ Cut D d A t u B) →
      (∑ e ∈ D, marked α p Y H e)/v^α ≤
        best w x (x+tileWidth h L) y (y+h*τ) α p v Y H + C)
    (hreg : ∀ A t u B, t ∈ Icc 0 τ → Cut D d A (y+h*t) u B →
      ShapeAnchor.Regular ((A-y)/h) ((B-y)/h) τ ρ η)
    (hdel : ∀ A t u B, Cut D d A t u B → ShapeSwap.value α p v Y A B t u ≤
      ShapeSwap.value α p v Y A B t t + C) :
    OuterCompare.Compared D d y h (full Y H w x (x+tileWidth h L) y h τ ρ α p v σ a L ξ) W
      (δ/v^α + 2*ε + C + 2*(3*K/v^α)) := by
  constructor
  · intro hn z hz
    have hh := J.safe.small.1
    have h₁ := hmiss (by
      intro A t u B ht hc
      have hx : (t-y)/h ∈ Ioo 0 τ := ⟨div_pos (sub_pos.mpr ht.1) hh,
        (div_lt_iff₀ hh).mpr (by linarith only [ht.2])⟩
      exact hn _ hx ⟨A,u,B,by simpa only [mul_div_cancel₀ _ hh.ne',add_sub_cancel] using hc⟩)
    have h₂ := upper J hy hb hc hl hr hfit hK hmark hv hw he z hz
    change z ≤ best w x (x+tileWidth h L) y (y+h*τ) α p v Y H + _
    linarith only [h₁,h₂,he,show 0 ≤ 3*K/v^α by positivity]
  rintro t ht ⟨A,u,B,hcut⟩
  obtain ⟨_,_,hlead⟩ := lead J hy hb hc hl hr hfit hK hmark hv hw he ht hcut
    (hreg A t u B ht hcut) (hdel _ _ _ _ hcut)
  exact ⟨_,hlead⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumOuterLead
