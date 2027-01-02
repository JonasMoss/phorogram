module
public import Penalised.FastSlopeSumScanRow
import Mathlib.Tactic

/-! The two shifts use the same selected exterior and the same sample. See oracle/notes/rare-exterior.md, Two shifts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanBridge
open Real Set Filter Topology ScanWinShift ScanCellScale ScanObserved ScanMove
  SlopeSumOuterApply
open OracleCount.Penalised.Local hiding value
open OuterCompare ScanMargin OuterGain EventPoint SlopeSumScanRow
open scoped Classical

variable {Ξ : Type*} {tab : Ξ → Table} {i : Ξ} {Z₀ : Table}
  {n : ℕ} {X : Fin n → ℝ} {D : Bins} {W U : Path} {Y : ℝ × ℝ → ℝ}
  {o T b Δ L t τ ξ H K d y h l r α z v σ a u p q w R J M a₀ hi ρ η : ℝ}
  {ε E G V₀ Z A B x e tol lo up : ℝ}

theorem bridge
    (sel : Detailed X D y h τ ρ η α z v σ a L (tab i) W (Z*log L))
    (htab : tab i = SlopeSumOuterLaw.full X Y w p q y h τ ρ α z v σ a L ξ)
    (src : OuterNoise.Source X W y h τ v σ a ξ L d M H K)
    (ha : 0 < a₀) (ha' : a₀ ≤ a) (hhi : a ≤ hi) (hd : 0 < d) (hh : 0 < h)
    (hρ : d ≤ ρ/2) (hM : 3*ρ ≤ M) (hK : 2*M ≤ K) (hH : 0 ≤ H) (hH' : 4*(H+1) ≤ K)
    (hmid : ∀ l t u r, ShapeInterface.Cut D (h/L^6) l (y+h*t) u r →
      |(2*(y+h*t)-l-r)/h| ≤ K*ScanProxyLimit.quarter L)
    (hready : OuterGain.Ready L a₀ d Z (2*H) (ScanProxyLimit.bound L hi K d) Δ)
    (hvar : 0 ≤ ScanProxyLimit.bound L hi K d)
    (hramp : Ramps W τ L A)
    (hwit : ∀ o, 0 ≤ o → o+OuterGain.core L+1/L^6 ≤ τ →
      ∀ t ∈ Icc o (o+OuterGain.core L), ∀ l u r,
        ShapeInterface.Cut D (h/L^6) l (y+h*t) u r →
        OuterLocal.Witness W U L x o (OuterGain.core L) t h (y+h*t) u e tol lo up) :
    Bridge tab i W U D y h τ L x Z H d Δ A e tol lo up hready.core_pos True := by
  have cmp := sel.compared
  have hZ : Z*log L ≤ Z*log L := le_rfl
  have hg : (tab i).g = a*√L := by rw [htab]; rfl
  have hξ : (tab i).ξ = ξ := by rw [htab]; rfl
  have hpos := ha.trans_le ha'
  have hτ : (tab i).τ = τ := by rw [htab]; rfl
  have hb := hready.margin
  have ht := hready.core_pos
  have hL := zero_lt_one.trans hready.level
  have hp := hready.pos
  have hs := OuterGain.size L
  have hG : H*√(log L)+H*√(log L) ≤ 2*H*√(log L) := by linarith only
  have hV : ScanMargin.height H L ≤ heightLimit L H Δ := by
    unfold ScanMargin.height heightLimit
    linarith only [mul_nonneg (sqrt_nonneg L) hp.le]
  have whole (o : ℝ) (ho : 0 ≤ o) (hend : o+duration L ≤ τ) :
      Icc (start L o) (start L o+OuterGain.core L) ⊆ Ioo 0 τ := by
    unfold start
    exact fun _ h => ⟨by linarith only [h.1,ho,hb],by linarith only [h.2,hend,hs,hb]⟩
  have incore (o t : ℝ) (ht : t ∈ retained L o) :
      t ∈ Icc (start L o) (start L o+OuterGain.core L) :=
    ⟨by linarith only [ht.1,hb],by linarith only [ht.2,hb]⟩
  have htrend : ∀ t ∈ Icc 0 τ, trend (tab i) W t d (2*H*√(log L)) := by
    rw [htab]
    exact trend_at hpos.le hd.le hρ hM src.anchor src.bridge hG w α z p q Y
  have hrow (t o T b Δ : ℝ) := SlopeSumScanRow.row (o := o) (T := T) (b := b) (Δ := Δ) sel hτ hg hξ src hpos.le hhi hd hH hH' hready.level.le
    hh hρ hM hK (fun l u r => hmid l t u r)
  constructor
  · simpa only [hτ] using OuterUniform.selector cmp hZ
  · intro o ho hend hgood t hret l u r hc hm
    have ht' := incore o t hret
    have hin := whole o ho hend ht'
    have hclear := hready.clear hend
    have hw := hwit _ (add_nonneg ho hb.le) hclear t ht' l u r hc
    refine ⟨?_,hw.upper hm (OuterLocal.trim hL.le ?_ le_rfl) le_rfl⟩
    · have hend' : o+margin L+OuterGain.core L+margin L ≤ τ := by linarith only [hend,hs]
      have hosc : ∀ s ∈ Icc o (o+margin L+OuterGain.core L+margin L),
          ∀ t ∈ Icc o (o+margin L+OuterGain.core L+margin L),
            |W s-W t| ≤ H*√(duration L * log L) := by
        rw [show o+margin L+OuterGain.core L+margin L = o+duration L by linarith only [hs]]
        exact fun s hs t ht => src.osc ho le_rfl hend ht s hs
      have hinc := And.intro (hramp o ⟨ho,by linarith only [hend',hb,ht]⟩
        (by linarith only [hend',hb,ht])) (hramp _ ⟨by linarith only [ho,hb,ht],
          by linarith only [hend',hb]⟩ hend')
      have sub : Icc (start L o) (start L o+OuterGain.core L) ⊆
          Icc o (o+margin L+OuterGain.core L+margin L) :=
        Icc_subset_Icc (le_add_of_nonneg_right hb.le) (le_add_of_nonneg_right hb.le)
      have htrim : t ∈ Icc (o+2*(margin L/2)) (o+duration L-2*(margin L/2)) := by
        unfold start at ht'
        constructor <;> linarith only [ht'.1,ht'.2,hs]
      obtain ⟨_,lead,k,hk,hv⟩ := hrow t o (duration L) (margin L/2) 0 ho le_rfl hend
        (half_pos hb) le_rfl (sqrt_nonneg _) htrim ⟨l,u,r,hc⟩
      have hm' := (minimum ht (start L o) W).1
      refine ⟨ScanExposure.to_revealed ht ho hb (by rw [hτ];exact hend')
        (by rw [hg];exact hready.upper a ha') hinc
        (htrend _ (Ioo_subset_Icc_self (whole o ho hend hm'))) ht' lead.1
        ((by positivity : 0 ≤ a*√L*(2*d)).trans hk) lead.2 ?_ hready.absorb,
        OuterExposure.ends ht (fun s h t j => hosc s (sub h) t (sub j)) hV⟩
      intro s hs'
      exact hv W (by simp) s (by rw [← hs];simpa only [add_assoc] using sub hs')
    · unfold retained start at hret
      constructor <;> linarith only [hret.1,hret.2,hb]
  · intro o ho hend t hret hc
    have ho' : 0 ≤ start L o := add_nonneg ho hb.le
    have clear : start L o+OuterGain.core L+1/L^6 ≤ τ := hready.clear hend
    have hEnd := (le_add_of_nonneg_right (by positivity : 0 ≤ 1/L^6)).trans clear
    have htrim : t ∈ Icc (start L o+2*margin L) (start L o+OuterGain.core L-2*margin L) :=
      ⟨by linarith only [hret.1,hb],by linarith only [hret.2,hb]⟩
    obtain ⟨_,lead,k,hk,hv⟩ := hrow t (start L o) (OuterGain.core L) (margin L) Δ
      ho' hready.duration_le hEnd hb hp.le hready.small htrim hc
    have hgain := hready.lower a ha'
    have hcan : ScanLowerShift.candidate (tab i) W (start L o) (OuterGain.core L)
        (margin L) Δ d (2*H*√(log L)) ((log L)^2) (Z*log L) (ScanProxyLimit.bound L hi K d) := by
      refine ⟨by rw [hτ]; exact hEnd,by rw [hg]; exact hgain,t,htrim,
        htrend _ (Ioo_subset_Icc_self (whole o ho hend (incore o t hret))),_,lead.1,k,
        (by positivity : 0 < a*√L*(2*d)).trans_le hk,?_,lead.2,hv⟩
      rw [mul_comm k]
      exact (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) hgain).trans_le
        (mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans hk) hp.le)
    have hbnd := src.osc ho' hready.duration_le hEnd (ScanMove.minimum ht (start L o) W).1
    have hlt := le_add_of_nonneg_right (a := start L o) ht.le
    refine ScanSqueeze.mem_inverse ht ho' hb hd hL.le hp.le hcan
      ((le_abs_self _).trans (hbnd _ (left_mem_Icc.mpr hlt)))
      ((le_abs_self _).trans (hbnd _ (right_mem_Icc.mpr hlt))) ?_
    have hroom := hready.room
    constructor <;> apply hramp <;> first
      | constructor <;> linarith only [hEnd,hroom,ho',hb]
      | linarith only [hEnd,hroom,ho',hb]
  intro o ho hend hgood hdec
  have ho' : 0 ≤ start L o := add_nonneg ho hb.le
  have clear : start L o+OuterGain.core L+1/L^6 ≤ τ := hready.clear hend
  obtain ⟨t,ht',_,l,u,r,hc⟩ := cmp.decisive (hready.win hvar hZ) ht ho' hdec
  have hin := whole o ho hend (Ioo_subset_Icc_self ht')
  by_cases hm : u = y+h*t
  · have hw := hwit _ ho' clear t (Ioo_subset_Icc_self ht') l u r hc
    exact .inr (hw.lower hm le_rfl)
  exact .inl ⟨t,hin,l,u,r,hc,hm⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanBridge
