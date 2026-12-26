module
public import Penalised.FastOuterTable
public import Penalised.FastScanLowerShift
import Mathlib.Tactic

/-! Compare with every exterior directly. No choice of a maximising row
is needed, even for a family of rows indexed by real partitions. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterCompare
open Real Set ShapeInterface OuterFrame OuterTable ScanWinShift
open OracleCount.Penalised.Local hiding value

variable {n : ℕ} {X : Fin n → ℝ} {D F : Bins}
  {w y h τ ρ α z v σ a L ξ s A B t u l r d η δ ε R : ℝ} {W : Path} {tab : Table}

def Has (D : Bins) (d y h t : ℝ) : Prop :=
  ∃ l u r, Cut D d l (y+h*t) u r

def Leads (tab : Table) (W : Path) (t : ℝ) (e : Anchor) (R : ℝ) :=
  e ∈ tab.anchors ∧ ∀ x ∈ rivals tab W ∅, x ≤ value tab W t e + R

structure Compared (D : Bins) (d y h : ℝ) (tab : Table) (W : Path) (R : ℝ) : Prop where
  skip : (∀ t ∈ Ioo 0 tab.τ, ¬ Has D d y h t) →
    ∀ x ∈ rivals tab W ∅, x ≤ tab.skip + R
  cut : ∀ t ∈ Icc 0 tab.τ, Has D d y h t → ∃ e, Leads tab W t e R

theorem Compared.forces {C : Set ℝ} (hc : Compared D d y h tab W R) (he : R ≤ ε)
    (ht : t ∈ Icc 0 tab.τ) (hwin : winsAt tab W C t ε) :
    ∃ u ∈ C, u ∈ Ioo 0 tab.τ ∧ Has D d y h u := by
  obtain ⟨e,he',η,hη,hw⟩ := hwin
  have hm : value tab W t e ∈ rivals tab W ∅ :=
    .inr ⟨t,ht,notMem_empty _,e,he',rfl⟩
  by_contra hn
  by_cases ha : ∀ u ∈ Ioo 0 tab.τ, ¬ Has D d y h u
  · linarith only [hc.skip ha _ hm,hw _ (.inl rfl),he,hη]
  push Not at ha
  obtain ⟨u,hu,ha⟩ := ha
  obtain ⟨e',hea,hb⟩ := hc.cut u (Ioo_subset_Icc_self hu) ha
  have hne : u ∉ C := fun h => hn ⟨u,h,hu,ha⟩
  linarith only [hb _ hm,hw _ (.inr ⟨u,Ioo_subset_Icc_self hu,hne,e',hea,rfl⟩),he,hη]

theorem Compared.strict {Ξ : Type*} {H : Ξ → Table} {i : Ξ} {C : Set ℝ}
    (hc : Compared D d y h (H i) W R) (he : R ≤ ε)
    (hwin : (i,W) ∈ ScanWinShift.strict H C ε) :
    ∃ u ∈ C, u ∈ Ioo 0 (H i).τ ∧ Has D d y h u := by
  obtain ⟨t,_,ht,hw⟩ := hwin
  exact hc.forces he ht hw

theorem Compared.decisive {Ξ : Type*} {H : Ξ → Table} {i : Ξ} {o T V : ℝ}
    (hc : Compared D d y h (H i) W R) (he : R ≤ ε)
    (ht : 0 < T) (ho : 0 ≤ o)
    (hwin : (i,ScanReveal.seen ht o W) ∈ ScanLowerShift.decisive H o T L B V ε) :
    ∃ u ∈ Ioo o (o+T), u ∈ Ioo 0 (H i).τ ∧ Has D d y h u := by
  have hτ : o+T ≤ (H i).τ := hwin.1
  obtain ⟨hz,_,hw⟩ := (ScanLowerShift.decisive_iff ht ho hτ).mp hwin
  exact hc.forces he ⟨ho.trans hz.1.le,hz.2.le.trans hτ⟩ hw

theorem Leads.near {e : Anchor} (hc : Leads tab W t e R) (he : R ≤ ε) (C : Set ℝ) :
    ScanWinShift.near tab W C t ε := by
  intro η hη
  refine ⟨e,hc.1,fun x hx => ?_⟩
  have hx' : x ∈ rivals tab W ∅ := by
    rcases hx with hx|⟨u,hu,_,a,ha,hx⟩
    · exact .inl hx
    exact .inr ⟨u,hu,notMem_empty _,a,ha,hx⟩
  linarith only [hc.2 x hx',hη,he]

theorem upper (hfit : NearMax w δ (criterion α z X) D)
    (hh : 0 < h) (hw : 0 < w) (hw' : w ≤ 1) (hwρ : w ≤ h*(ρ/2))
    (hy : 0 ≤ y) (hb : y+h*τ ≤ 1) (hv : 0 < v) (he : 0 ≤ ε)
    (hu : Uniform X w y h τ ρ α z v σ a L ξ ε W)
    (x : ℝ) (hx : x ∈ rivals (full X w y h τ ρ α z v σ a L ξ) W ∅) :
    x ≤ criterion α z X D / v^α + δ / v^α + ε := by
  rcases hx with h|⟨t,ht,_,e,⟨A,B,F,hf,rfl⟩,rfl⟩
  · rw [h]
    exact (OuterSkip.best_le_near hw' hy hb hv hfit).trans (le_add_of_nonneg_right he)
  have hb' := hf.frame.bound hw hv hfit (hf.fits hh hwρ ht)
  linarith only [hb',(abs_le.mp (hu A B F hf t ht)).1]

/-- The near-optimal row has the actual endpoints. This extra information
is used in the estimate of the variation along the shifted core. -/
theorem lead (hfit : NearMax w δ (criterion α z X) D)
    (hh : 0 < h) (hw : 0 < w) (hw' : w ≤ 1) (hwρ : w ≤ h*(ρ/2))
    (hy : 0 ≤ y) (hb : y+h*τ ≤ 1) (hv : 0 < v) (he : 0 ≤ ε)
    (hu : Uniform X w y h τ ρ α z v σ a L ξ ε W)
    (ht : t ∈ Icc 0 τ) (c : Cut D d l (y+h*t) u r)
    (hg : ShapeAnchor.Regular ((l-y)/h) ((r-y)/h) τ ρ η)
    (hdel : ShapeSwap.value α z v X l r (y+h*t) u ≤
      ShapeSwap.value α z v X l r (y+h*t) (y+h*t) + s) :
    ∃ F, Allowed w y h τ ρ ((l-y)/h) ((r-y)/h) F ∧
      Leads (full X w y h τ ρ α z v σ a L ξ) W t
        (row X y h α z v σ a L ((l-y)/h) ((r-y)/h) F) (δ / v^α + 2*ε + s) := by
  obtain ⟨F,hf,hval⟩ := OuterFrame.selected hfit.valid hw hh c hg α z v X
  refine ⟨F,hf,⟨_,_,_,hf,rfl⟩,fun x hx => ?_⟩
  have hb' := (abs_le.mp (hu _ _ F hf t ht)).2
  simp only [mul_div_cancel₀ _ hh.ne',add_sub_cancel] at hb'
  linarith only [hb',hval,hdel,upper hfit hh hw hw' hwρ hy hb hv he hu x hx]

end OracleCount.Penalised.Extreme.Fast.OuterCompare
