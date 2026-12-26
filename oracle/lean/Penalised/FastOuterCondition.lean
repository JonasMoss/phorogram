module
public import Penalised.FastOuterTable
public import Penalised.FastScanPhysical
import Mathlib.Tactic

/-! A partition containing a spanning bin can only query cumulative
counts outside the open tile. This holds simultaneously for the entire
table, even for samples with ties at either endpoint. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterCondition
open MeasureTheory Real Set OuterFrame OuterTable

variable {n : ℕ} {X Y : Fin n → ℝ} {F : Bins}
  {w y b h τ ρ α z v σ a L ξ A B l r : ℝ}

def Agree (X Y : Fin n → ℝ) (y b : ℝ) : Prop :=
  ∀ x, x ≤ y ∨ b ≤ x → leftCDF X x = leftCDF Y x

theorem Agree.mass (ha : Agree X Y y b) (hlr : l ≤ r)
    (hl : l ≤ y ∨ b ≤ l) (hr : r ≤ y ∨ b ≤ r) :
    sampleMass X l r = sampleMass Y l r := by
  rw [sampleMass_eq X hlr,sampleMass_eq Y hlr,ha l hl,ha r hr]

theorem Agree.score (ha : Agree X Y y b) (hd : OuterSkip.Fits w y b F)
    (α z : ℝ) : criterion α z X F = criterion α z Y F := by
  obtain ⟨hf,e,he,hl,hr⟩ := hd
  rw [ShapeReplace.criterion_sum α z X,ShapeReplace.criterion_sum α z Y]
  apply Finset.sum_congr rfl
  intro d hd
  have ht := (hf.1.proper d hd).2.1.le
  have hm : sampleMass X d.1 d.2 = sampleMass Y d.1 d.2 := by
    rcases hf.1.sep d hd e he with rfl|h|h
    · exact ha.mass ht (.inl hl) (.inr hr)
    · exact ha.mass ht (.inl (ht.trans (h.trans hl))) (.inl (h.trans hl))
    · exact ha.mass ht (.inr (hr.trans h)) (.inr ((hr.trans h).trans ht))
  simp only [criterion,penalty,Finset.sum_singleton,sampleHeight,hm]

theorem Agree.best (ha : Agree X Y y b) (w α z v : ℝ) :
    OuterSkip.best w y b α z v X = OuterSkip.best w y b α z v Y := by
  apply congrArg sSup
  ext s
  constructor <;> rintro ⟨D,hd,rfl⟩ <;> exact ⟨D,hd,by rw [ha.score hd]⟩

theorem Agree.row_eq (ha : Agree X Y y (y+h*τ)) (hh : 0 < h) (hρ : 0 ≤ ρ)
    (hf : Allowed w y h τ ρ A B F) (α z v σ a L : ℝ) :
    row X y h α z v σ a L A B F = row Y y h α z v σ a L A B F := by
  have hl : y+h*A ≤ y := le_of_eq_of_le rfl (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hh.le
    (show A ≤ 0 by linarith only [hf.before,hρ])))
  have hr : y+h*τ ≤ y+h*B := by
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [hρ,hf.after]) hh.le) y
  have hd : OuterSkip.Fits w y (y+h*τ) F := ⟨hf.frame.valid,_,hf.frame.span,hl,hr⟩
  have hlr : y+h*A ≤ y+h*B := (hf.frame.valid.1.proper _ hf.frame.span).2.1.le
  have hm := ha.mass hlr (.inl hl) (.inr hr)
  simp only [row,ScanObserved.anchor,ScanObserved.deviation,ScanPower.observed,
    ha _ (.inl hl),ha y (.inl le_rfl),ha _ (.inr hr),outside,ha.score hd,
    ScanPower.affine,ScanPower.tangent,hm]
  simp only [criterion,penalty,Finset.sum_singleton,sampleHeight,hm]

theorem Agree.full_eq (ha : Agree X Y y (y+h*τ)) (hh : 0 < h) (hρ : 0 ≤ ρ)
    (w α z v σ a L ξ : ℝ) :
    full X w y h τ ρ α z v σ a L ξ = full Y w y h τ ρ α z v σ a L ξ := by
  unfold full OuterTable.mk
  rw [ha.best]
  congr 1
  ext e
  constructor <;> rintro ⟨A,B,F,hf,h⟩ <;>
    exact ⟨A,B,F,hf,by first | rwa [← ha.row_eq hh hρ hf] | rwa [ha.row_eq hh hρ hf]⟩

open ScanHungarian ScanPhysical ScanTransfer

theorem exterior {I : Finset (Fin n)} {G : ScanClock.Weight} {f : ℝ → ℝ}
    {p C c : ℝ} {P : Measure (Input I.card)}
    (loc : Location f y (y+h*τ) h τ p G) (he : Experiment G τ C c P) :
    ∀ᵐ ω ∂(ScanPhysical.window f y (y+h*τ) I).prod P, ∀ ρ : ℝ, 0 ≤ ρ → ∀ w α z v σ a L ξ,
      full (obs I f y p ω) w y h τ ρ α z v σ a L ξ =
        full (dummy I f y p ω.1) w y h τ ρ α z v σ a L ξ := by
  filter_upwards [ScanPhysical.outside loc he] with ω ho
  exact fun _ hρ => Agree.full_eq ho loc.scale hρ

end OracleCount.Penalised.Extreme.Fast.OuterCondition
