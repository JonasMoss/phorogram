module
public import Penalised.FastShapeAnchor
public import Penalised.FastShapeSwap
public import Penalised.FastShapeBalance
public import Penalised.FastShapeProxy
import Mathlib.Tactic

/-! The local tolerance, anchor coordinates and empirical imbalance
used by the scan tests. A strict local improvement is charged in the
units of the original fit, even when the reference height varies. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeCore
open Set Real ShapeInterface ShapeAnchor ScanBlocks
open OracleCount.Penalised.Local

variable {n : ℕ} {X : Fin n → ℝ} {D : Bins}
  {w h α z f σ y a L C o T τ A B u t δ d η ρ p q P : ℝ}

theorem same_bins (A t u B : ℝ) :
    ShapeSwap.bins A B t u = ShapeInterface.cells A t u B := by
  unfold ShapeSwap.bins ShapeInterface.cells
  split <;> simp

theorem count_failures {ι : Type*} {s : Finset ι} {l v r b : ι → ℝ} {ε : ℝ}
    (hfit : NearMax w ε (criterion α z X) D)
    (hc : ∀ i ∈ s, Cut D d (l i) (v i) (r i) (b i)) (hinj : InjOn v (s : Set ι))
    (hbad : ∀ i ∈ s, ¬ ShapeSwap.Optimal w δ α z X (l i) (b i) (v i) (r i)) :
    (s.card:ℝ)*δ ≤ 2*ε := by
  refine count_improvements hfit hc hinj ?_
  intro i hi
  have c := hc i hi
  have hf := (ShapeSwap.selected hfit.valid c.1
    (c.2.2.2.2.imp_right And.left) c.2.1).2
  by_contra! h
  exact hbad i hi ⟨hf,fun E hE => by rw [same_bins]; exact h E hE⟩

theorem anchors (hD : FreePartition D) (c : Cut D (h/L^6) A t u B)
    (fit : Spacing D (h/L^6) h ρ η p q P)
    (hh : 0 < h) (hη : 0 < η) (hη' : 10*η ≤ ρ) (hτ : 10*τ ≤ ρ)
    (hs : h/L^6 ≤ η*h)
    (hp : p ≤ y-(P+η)*h) (hq : y+τ*h+(P+η)*h ≤ q)
    (ht : t ≤ y+τ*h) (hu : y ≤ u) :
    Regular ((A-y)/h) ((B-y)/h) τ ρ η := by
  refine physical fit hh hη hη' hτ hs hp hq ht hu (c.ordered hD).2.1
    ?_ c.1 c.2.2.1 c.2.1 c.2.2.2.1
  rcases c.2.2.2.2 with hu|hu
  · rw [hu,sub_self]
    positivity
  exact hu.2

theorem core_near (hg : Regular ((A-y)/h) ((B-y)/h) τ ρ η)
    (hw : 0 < w) (hh : 0 < h) (hw' : w ≤ h*width L)
    (hmin : width L ≤ ρ/2) (ho : 0 ≤ o) (ht : o+T+1/L^6 ≤ τ)
    (hf : 0 < f) (hopt : ShapeSwap.Optimal w δ α z X A B t u)
    (W : Path) (s C : ℝ) :
    ScanTest.Near (ScanObserved.table X W T α z f σ y h ((A-y)/h) ((B-y)/h) o a s L C)
      L (δ/f^α) (C + ShapeSwap.value α z f X A B t u) := by
  obtain ⟨_,_,ha,hb,hl,hr⟩ := hg.scaled hh (le_refl (ρ/2)) ho ht
  have hroom := ShapeSwap.Room.of_scaled hh hw' hmin hl hr y
  rw [ha,hb] at hroom
  unfold ScanObserved.table
  dsimp only
  rw [ha,hb]
  exact hopt.interface hw hf hroom _ _ _

open ScanObserved ScanCellScale ScanProxyLimit

/-- Proxy comparison for an actual selected interface. Only empirical
scores enter the midpoint test. All motion bounds are on the given
core, with no need to evaluate a motion at the competing midpoint. -/
theorem core_compared {R J M K a₀ hi H s : ℝ} {W : Path} {i : ScanTest.Time T}
    (est : ShapeBlock.Estimates X α z f p q y a h w L R)
    (hfit : NearMax w 1 (criterion α z X) D) (hf : 0 < f)
    (hh : 0 < h) (hL : 1 ≤ L) (hl : 1 ≤ log L)
    (ha : 0 < a₀) (ha' : a₀ ≤ a) (hhi : a ≤ hi)
    (hd : 0 < d) (hw : w ≤ d*h) (hcut : h/L^6 ≤ d*h)
    (hleft : p ≤ A) (hright : B ≤ q) (c : Cut D (h/L^6) A t u B)
    (hls : d*h ≤ t-A) (hrs : d*h ≤ B-u)
    (hM : (B-A)/h ≤ M) (hJ : 1/f^α ≤ J) (hR : R ≤ J*√(L*log L))
    (hk : ShapeBalance.coeff a₀ d J M ≤ K) (hK : M ≤ K)
    (hpos : t = y+h*(o+i.val))
    (hA : d ≤ o-(A-y)/h) (hB : d ≤ (B-y)/h-(o+T))
    (hH : 0 ≤ H) (hH' : 4*H ≤ K)
    (hu : |deviation (ScanPower.observed X f σ y h) a L ((A-y)/h)| ≤ H * √(log L))
    (hv : |deviation (ScanPower.observed X f σ y h) a L ((B-y)/h)| ≤ H * √(log L))
    (he : ∀ j, |ScanTest.noise (ScanOutside.core o T W) o (W o) s j| ≤ H * √(log L))
    (hT : T ≤ duration L) (hs : |s| ≤ K/2 * √(log L))
    (hm : ∀ j, |ScanOutside.core o T W j - ScanOutside.core o T W i| ≤ K/2 * √(duration L * log L))
    (offset : ℝ) :
    ScanTest.Compared (table X W T α z f σ y h ((A-y)/h) ((B-y)/h) o a s L offset).proxy
      (ScanOutside.core o T W) L (a*((B-y)/h-(A-y)/h)) (bound L hi K d) i := by
  have hb := ShapeBalance.of_estimates est hfit hf hh hL hl ha ha' hd hw hcut
    hleft hright c.1 c.2.1 hls hrs c.2.2.2.2 hM hJ hR
  refine ShapeProxy.observed_table hL hd hA hB (ha.le.trans ha') hhi hH hu hv he
    ?_ hT ?_ hH' hs hm offset
  · rw [show 2*(o+i.val)-(A-y)/h-(B-y)/h = (2*t-A-B)/h by rw [hpos]; field_simp; ring]
    have hn := log_nonneg hL
    have hp := zero_lt_one.trans_le hL
    exact hb.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  rw [← sub_div,sub_sub_sub_cancel_right]
  exact hM.trans hK


open ScanTest ScanOutside ScanArgmin

/-- Local comparison on the actual selected bins. The physical mark
need not be parametrised in advance. Its length in local units comes
from the empirical cut. The two tests have deterministic coefficients
independent of the particular anchors. -/
theorem tests {x s b ε ξ : ℝ} {W U : Path} {i : Time T}
    (hT : 0 < T) (hw : 0 < w) (hh : 0 < h) (hw' : w = h*width L)
    (hmin : width L ≤ ρ/2) (ho : 0 ≤ o) (ht : o+T+1/L^6 ≤ τ)
    (hf : 0 < f) (ha : 0 ≤ a) (hρ : 10*η ≤ ρ)
    (hg : Regular ((A-y)/h) ((B-y)/h) τ ρ η)
    (hpos : t = y+h*(o+i.val)) (c : Cut D (h/L^6) A t u B)
    (hopt : ShapeSwap.Optimal w δ α z X A B t u)
    (approx : Approx (table X W T α z f σ y h ((A-y)/h) ((B-y)/h) o a s L C) L x o ε U)
    (cmp : Compared (table X W T α z f σ y h ((A-y)/h) ((B-y)/h) o a s L C).proxy
      (ScanOutside.core o T W) L (a*((B-y)/h-(A-y)/h)) ε i)
    (hξ : δ/f^α + 3*ε < ξ) :
    let V := ScanOutside.core o T W
    (u ≠ t → L*i.val ∈ Icc b (L*T-b) →
      (mark hT V,V,U) ∈ ScanCell.event T L (x-ξ) o (a*(2*ρ-3*η)) b) ∧
    (u = t → (mark hT V,V,U) ∉ ScanCell.event T L (x+ξ) o (a*(2*ρ+3*η)) 0) := by
  have hn := core_near (σ := σ) (a := a) hg hw hh hw'.le hmin ho ht hf hopt W s C
  obtain ⟨hl,hr⟩ := abs_le.mp hg.span
  constructor
  · intro hne htrim
    have hd : (u-t)/h ∈ Icc (width L) (1/L^6) := by
      have hm := hopt.fits.middle.resolve_left hne
      exact ⟨(le_div_iff₀ hh).mpr (by linarith only [hw',hm]),
        (div_le_iff₀ hh).mpr ((c.short hne).2.trans_eq (by ring))⟩
    refine selected_mark hT approx cmp ?_ hd htrim
      (mul_le_mul_of_nonneg_left (by linarith only [hl]) ha) hξ
    have h₁ : y+h*(o+i.val+(u-t)/h) = u := by
      rw [mul_add,mul_div_cancel₀ _ hh.ne']
      linarith only [hpos]
    simp only [table,ScanPower.scores,h₁,hpos.symm,mul_div_cancel₀ _ hh.ne',add_sub_cancel]
    simpa only [table,ScanPower.scores,ShapeSwap.value,ite_eq_right hne,add_assoc,
      mul_div_cancel₀ _ hh.ne',add_sub_cancel] using hn
  intro heq
  refine selected_empty hT approx cmp ?_
    (mul_nonneg ha (by linarith only [hl,hρ,abs_nonneg (((B-y)/h)-((A-y)/h)-2*ρ),hg.span]))
    (mul_le_mul_of_nonneg_left (by linarith only [hr]) ha) hξ.le
  subst u
  simpa only [table,ScanPower.scores,ShapeSwap.value,ite_true,hpos.symm,zero_add,add_assoc,
    mul_div_cancel₀ _ hh.ne',add_sub_cancel] using hn

end OracleCount.Penalised.Extreme.Fast.ShapeCore
