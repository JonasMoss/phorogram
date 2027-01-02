module
public import Penalised.FastSlopeSumOuterJoint
public import Penalised.FastEventPoint
import Mathlib.Tactic

/-! Use the observed midpoint bound to control the selected row under both motions. See oracle/notes/rare-exterior.md, Two shifts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanRow
open Real Set Filter Topology ScanWinShift ScanCellScale ScanObserved ScanMove
  SlopeSumOuterApply
open OracleCount.Penalised.Local hiding value
open scoped Classical

variable {Ξ : Type*} {tab : Ξ → Table} {i : Ξ} {Z₀ : Table}
  {n : ℕ} {X : Fin n → ℝ} {D : Bins} {W U : Path} {Y : ℝ × ℝ → ℝ}
  {o T b Δ L t τ ξ H K d y h l r α z v σ a u p q w R J M a₀ hi ρ η : ℝ}
  {ε E G V₀ Z A B x e tol lo up : ℝ}

open ScanPower
theorem trend_at (ha : 0 ≤ a) (hr : 0 ≤ r) (hr' : r ≤ ρ/2) (hR : 3*ρ ≤ R)
    (he : ∀ u, r ≤ |u| → |u| ≤ R →
      |deviation (observed X v σ y h) a L u| ≤ E)
    (hw : ∀ u ∈ Icc 0 τ, |W u+(ξ-W τ)/τ*u| ≤ J) (hh : E+J ≤ H)
    (w α z p q : ℝ) (Y : ℝ × ℝ → ℝ) :
    ∀ u ∈ Icc 0 τ, trend (SlopeSumOuterLaw.full X Y w p q y h τ ρ α z v σ a L ξ) W u r H := by
  intro u hu
  refine ⟨mul_nonneg ha (sqrt_nonneg _),?_⟩
  rintro _ ⟨A,B,F,hf,rfl⟩
  have hl : r ≤ -A := by linarith only [hr',hf.before]
  have hb : r ≤ B := by linarith only [hr',hu.1,hu.2,hf.after]
  have ha' := he A (hl.trans (neg_le_abs _)) (by
    rw [abs_of_nonpos (by linarith only [hl,hr])]
    linarith only [hf.left,hR])
  have hb' := he B (hb.trans (le_abs_self _)) (by
    rw [abs_of_nonneg (hr.trans hb)]
    exact hf.right.trans hR)
  have hw' := hw _ hu
  refine ⟨show r ≤ u-A by linarith only [hu.1,hl],show r ≤ B-u by
    linarith only [hu.2,hf.after,hr'],?_,?_⟩
  · exact (abs_sub ..).trans ((add_le_add hw' ha').trans (by rwa [add_comm]))
  exact (abs_sub ..).trans ((add_le_add hb' hw').trans hh)

private theorem core_diff (U : Path) (o : ℝ) (i j : ScanTest.Time T) :
    ScanOutside.core o T U j - ScanOutside.core o T U i = U (o+j.val)-U (o+i.val) := by
  change ScanGaussian.advance o U j.val - ScanGaussian.advance o U i.val = _
  simp [ScanGaussian.advance,max_eq_left j.property.1,max_eq_left i.property.1]


theorem variation
    (hτ' : Z₀.τ = τ) (hg : Z₀.g = a*√L) (hξ : Z₀.ξ = ξ)
    (src : OuterNoise.Source X W y h τ v σ a ξ L d M H K)
    (ha : 0 ≤ a) (hhi : a ≤ hi) (hd : 0 < d) (hH : 0 ≤ H) (hH' : 4*(H+1) ≤ K)
    (hL : 1 ≤ L) (hA : d ≤ -A) (hB : τ+d ≤ B) (hl : -M ≤ A) (hr : B ≤ M)
    (hK : 2*M ≤ K) (hmid : |2*t-A-B| ≤ K*ScanProxyLimit.quarter L)
    (ho : 0 ≤ o) (hT : T ≤ duration L) (hτ : o+T ≤ τ)
    (hb : 0 < b) (hδ : 0 ≤ Δ) (hsmall : Δ ≤ √(duration L * log L))
    (ht : t ∈ Icc (o+2*b) (o+T-2*b)) (α z cost : ℝ) :
    let e := ScanObserved.anchor X α z v σ y h A B a L cost
    ∀ U ∈ ({W,inner o T b Δ W} : Set Path), ∀ s ∈ Icc o (o+T),
      |value Z₀ U s e - value Z₀ U t e +
        a*(B-A)*√L*(U s-U t)| ≤ ScanProxyLimit.bound L hi K d := by
  intro e U hU
  have hpt : t ∈ Icc o (o+T) := ⟨by linarith only [ht.1,hb],by linarith only [ht.2,hb]⟩
  have hp := ho.trans hpt.1
  have hτ₀ := hp.trans (hpt.2.trans hτ)
  have he := fun s (hs : s ∈ Icc o (o+T)) => src.bridge s ⟨ho.trans hs.1,hs.2.trans hτ⟩
  have hm := src.osc ho hT hτ hpt
  let i : ScanTest.Time T := ⟨t-o,by
    constructor <;> linarith only [ht.1,ht.2,hb]⟩
  have hi' : o+i.val = t := add_sub_cancel ..
  have hc (j : ScanTest.Time T) : o+j.val ∈ Icc o (o+T) :=
    ⟨le_add_of_nonneg_right j.property.1,add_le_add_right j.property.2 o⟩
  obtain ⟨hend,hbound⟩ := OuterVariation.shifted hb hδ hsmall ht hτ hL he hm hU
  have hnoise (j : ScanTest.Time T) :
      |ScanTest.noise (ScanOutside.core o T U) o (U o) ((ξ-W τ)/τ) j| ≤ (H+1)*√(log L) := by
    rw [noise_eq]
    exact (hbound _ (hc j)).1
  have hosc (j : ScanTest.Time T) :
      |ScanOutside.core o T U j - ScanOutside.core o T U i| ≤ K/2*√(duration L * log L) := by
    rw [core_diff,hi']
    exact (hbound _ (hc j)).2.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hH,hH']) (sqrt_nonneg _))

  have hinc : H*√(log L) ≤ (H+1)*√(log L) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sqrt_nonneg _)
  have hu := src.anchor A (hA.trans (neg_le_abs _))
    (by rw [abs_of_nonpos (by linarith only [hA,hd])];linarith only [hl])
  have hw := src.anchor B ((by linarith only [hB,hτ₀] : d ≤ B).trans (le_abs_self _))
    (by rw [abs_of_nonneg (by linarith only [hB,hτ₀,hd])];exact hr)
  have cmp := ShapeProxy.observed_table (t := i) (α := α) (z := z) hL hd
    (by linarith only [hA,ho] : d ≤ o-A) (by linarith only [hB,hτ] : d ≤ B-(o+T))
    ha hhi (by positivity : 0 ≤ H+1) (hu.trans hinc) (hw.trans hinc) hnoise
    (by rw [hi'];exact hmid) hT (by linarith only [hK,hl,hr]) hH' src.slope hosc cost
  have hp' (j : ScanTest.Time T) :=
    proxy_value X U (D := Z₀) (g := a) (L := L) α z v σ y h cost
      (by linarith only [hd,hA,ho] : A ≤ o) (by linarith only [hd,hB,hτ] : o+T ≤ B) hg
      (show (ξ-W τ)/τ = (Z₀.ξ-U Z₀.τ)/Z₀.τ by rw [hτ',hξ,hend]) j
  intro s hmem
  let j : ScanTest.Time T := ⟨s-o,by constructor <;> linarith only [hmem.1,hmem.2]⟩
  have hj : o+j.val = s := add_sub_cancel ..
  have hvary := cmp j
  rw [hp' j,hp' i,core_diff,hi',hj,← mul_assoc] at hvary
  exact hvary



theorem row
    (sel : Detailed X D y h τ ρ η α z v σ a L Z₀ W E)
    (hτ' : Z₀.τ = τ) (hg : Z₀.g = a*√L) (hξ : Z₀.ξ = ξ)
    (src : OuterNoise.Source X W y h τ v σ a ξ L d M H K)
    (ha : 0 ≤ a) (hhi : a ≤ hi) (hd : 0 < d) (hH : 0 ≤ H) (hH' : 4*(H+1) ≤ K)
    (hL : 1 ≤ L) (hh : 0 < h) (hρ : d ≤ ρ/2) (hM : 3*ρ ≤ M)
    (hK : 2*M ≤ K)
    (hmid : ∀ l u r, ShapeInterface.Cut D (h/L^6) l (y+h*t) u r →
      |(2*(y+h*t)-l-r)/h| ≤ K*ScanProxyLimit.quarter L)
    (ho : 0 ≤ o) (hT : T ≤ duration L) (hτ : o+T ≤ τ)
    (hb : 0 < b) (hδ : 0 ≤ Δ) (hsmall : Δ ≤ √(duration L * log L))
    (ht : t ∈ Icc (o+2*b) (o+T-2*b)) (hc : OuterCompare.Has D (h/L^6) y h t) :
    ∃ e, OuterCompare.Leads Z₀ W t e E ∧ ∃ k, a*√L*(2*d) ≤ k ∧
      ∀ U ∈ ({W,inner o T b Δ W} : Set Path), ∀ s ∈ Icc o (o+T),
        |value Z₀ U s e - value Z₀ U t e + k*(U s-U t)| ≤ ScanProxyLimit.bound L hi K d := by
  have ht' : t ∈ Icc 0 τ :=
    ⟨by linarith only [ho,hb,ht.1],by linarith only [hτ,hb,ht.2]⟩
  obtain ⟨l,u,r,cut⟩ := hc
  obtain ⟨reg,cost,hlead⟩ := sel.selected t ht' l u r cut
  have hm : |2*t-(l-y)/h-(r-y)/h| ≤ K*ScanProxyLimit.quarter L := by
    rw [show 2*t-(l-y)/h-(r-y)/h = (2*(y+h*t)-l-r)/h by field_simp;ring]
    exact hmid _ _ _ cut
  have hA : d ≤ -((l-y)/h) := by linarith only [hρ,reg.before]
  have hB : τ+d ≤ (r-y)/h := by linarith only [hρ,reg.after]
  refine ⟨_,hlead,_,?_,variation hτ' hg hξ src ha hhi hd hH hH' hL hA hB
    (by linarith only [reg.left,hM]) (reg.right.trans hM) hK hm ho hT hτ hb hδ hsmall ht α z cost⟩
  rw [mul_right_comm a ((r-y)/h-(l-y)/h)]
  exact mul_le_mul_of_nonneg_left (by linarith only [ht'.1,ht'.2,hA,hB]) (by positivity)

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanRow
