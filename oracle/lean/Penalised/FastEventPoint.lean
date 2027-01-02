module
public import Penalised.FastOuterPool
public import Penalised.FastOuterLocal
public import Penalised.FastOuterExposure
public import Penalised.FastOuterGain
import Mathlib.Tactic

/-! Both directions of the selected scan comparison on one realisation.
The original fit is never evaluated on a translated sample. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EventPoint
open Real Set OuterCompare ScanWinShift ScanCellScale ScanMargin OuterGain
open OracleCount.Penalised.Local hiding value

variable {Ξ : Type*} {tab : Ξ → Table} {i : Ξ}
  {n : ℕ} {X : Fin n → ℝ} {D : Bins} {W U : Path} {f g : ℝ → ℝ}
  {o L t τ ξ H K d y h l r α z v σ a u p q w R J M a₀ hi ρ η : ℝ}
  {δ₀ S₀ b₀ V Q P C ε x δ e tol lo up A Δ Z : ℝ}

/-- Left endpoint of a core, indexed by the left endpoint of the full cell. -/
def start (L o : ℝ) := o + margin L

def retained (L o : ℝ) := Icc (start L o + 3*margin L) (start L o + OuterGain.core L - 3*margin L)

def heightLimit (L H Δ : ℝ) := √L * (H*√(duration L * log L) + Δ)

def Ramps (W : Path) (τ L A : ℝ) : Prop :=
  ∀ t ∈ Icc 0 τ, t+margin L ≤ τ → |W (t+margin L)-W t| ≤ A

/-- The four tests needed in the pooled inequalities. The same upper
bound on local tolerance applies at every interface. -/
structure Bridge (tab : Ξ → Table) (i : Ξ) (W U : Path) (D : Bins)
    (y h τ L x Z H d Δ A e tol lo up : ℝ) (ht : 0 < OuterGain.core L) (Good : Prop) : Prop where
  select : ∃ p, ScanExposure.competitive (tab i) W (Z*log L) p ∧
    (p ≠ none → ∃ t ∈ Ioo 0 τ, Has D (h/L^6) y h t)
  expose : ∀ o, 0 ≤ o → o+duration L ≤ τ → Good →
    ∀ t ∈ retained L o, ∀ l u r, ShapeInterface.Cut D (h/L^6) l (y+h*t) u r →
    u ≠ y+h*t →
      (i,W) ∈ ScanExternal.base ht (start L o)
        (ScanExposure.upper tab o (OuterGain.core L) (margin L) Δ ((log L)^2) d
          (2*H*√(log L)) A L (heightLimit L H Δ)) ∧
      OuterPool.Marked W U (OuterGain.core L) (start L o) L x lo (L*margin L) e tol
  inverse : ∀ o, 0 ≤ o → o+duration L ≤ τ →
    ∀ t ∈ retained L o, Has D (h/L^6) y h t →
      (i,W) ∈ ScanSqueeze.inverse ht tab (start L o) L (L*margin L)
        (heightLimit L H Δ) ((log L)^2) (margin L) Δ A
  forced : ∀ o, 0 ≤ o → o+duration L ≤ τ → Good →
    (i,W) ∈ ScanExternal.base ht (start L o)
      (ScanLowerShift.decisive tab (start L o) (OuterGain.core L) L (L*margin L)
        (heightLimit L H Δ) ((log L)^2)) →
    (∃ t ∈ Ioo 0 τ, ∃ l u r, ShapeInterface.Cut D (h/L^6) l (y+h*t) u r ∧
      u ≠ y+h*t) ∨ OuterPool.Empty W U (OuterGain.core L) (start L o) L x up e tol

def Accurate (X : Fin n → ℝ) (D : Bins) (w y h τ L δ α z : ℝ) :=
  ∀ t ∈ Ioo 0 τ, ∀ l u r, ShapeInterface.Cut D (h/L^6) l (y+h*t) u r →
    ShapeSwap.Optimal w δ α z X l r (y+h*t) u

theorem bridge
    (S : OuterTile.Site f g X D w y h τ ρ α z v L η δ₀ S₀ p q b₀ V Q P C)
    (est : ShapeBlock.Estimates X α z v p q y a h w L R)
    (src : OuterNoise.Source X W y h τ v σ a ξ L d M H K)
    (tests : OuterLocal.Tests X W U y h τ α z v σ a ξ L d M x ε)
    (unif : OuterTable.Uniform X w y h τ ρ α z v σ a L ξ ε W) (hε : 0 ≤ ε)
    (ha : 0 < a₀) (ha' : a₀ ≤ a) (hhi : a ≤ hi)
    (hd : 0 < d) (hρ : d ≤ ρ/2) (hw : w ≤ d*h) (hcut : h/L^6 ≤ d*h)
    (hwidth : w = h*ScanBlocks.width L)
    (hM : 3*ρ ≤ M) (hleft : p ≤ y-M*h) (hright : y+M*h ≤ q)
    (hJ : 1/v^α ≤ J) (hR : R ≤ J*√(L*log L))
    (hk : ShapeBalance.coeff a₀ d J (2*M) ≤ K) (hK : 2*M ≤ K)
    (hH : 0 ≤ H) (hH' : 4*(H+1) ≤ K)
    (hready : OuterGain.Ready L a₀ d Z (2*H) (ScanProxyLimit.bound L hi K d) Δ)
    (hvar : 0 ≤ ScanProxyLimit.bound L hi K d)
    (hZ : OuterTile.loss α v V C L ε ≤ Z*log L)
    (he : ε ≤ e) (he' : ScanProxyLimit.bound L hi K d ≤ e)
    (htol : δ/v^α ≤ tol) (hlo : lo ≤ a*(2*ρ-3*η)) (hup : a*(2*ρ+3*η) ≤ up)
    (hramp : Ramps W τ L A)
    (htab : tab i = OuterTable.full X w y h τ ρ α z v σ a L ξ) :
    Bridge tab i W U D y h τ L x Z H d Δ A e tol lo up hready.core_pos
      (Accurate X D w y h τ L δ α z) := by
  have cmp := S.comparison hε unif
  rw [← htab] at cmp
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
  constructor
  · simpa only [hτ] using OuterUniform.selector cmp hZ
  · intro o ho hend hgood t hret l u r hc hm
    have ht' := incore o t hret
    have hin := whole o ho hend ht'
    have hclear := hready.clear hend
    have hwit := OuterLocal.witness S est src tests ha ha' hhi hd hρ hw hcut hwidth
      hM hleft hright hJ hR hk hK hH hH' (add_nonneg ho hb.le)
      hready.duration_le hclear ht' hc (hgood t hin l u r hc) he he' htol
    refine ⟨?_,hwit.upper hm (OuterLocal.trim hL.le ?_ le_rfl) hlo⟩
    · have hend' : o+margin L+OuterGain.core L+margin L ≤ τ := by linarith only [hend,hs]
      have hosc : ∀ s ∈ Icc o (o+margin L+OuterGain.core L+margin L),
          ∀ t ∈ Icc o (o+margin L+OuterGain.core L+margin L),
            |W s-W t| ≤ H*√(duration L * log L) := by
        rw [show o+margin L+OuterGain.core L+margin L = o+duration L by linarith only [hs]]
        exact fun s hs t ht => src.osc ho le_rfl hend ht s hs
      have hinc := And.intro (hramp o ⟨ho,by linarith only [hend',hb,ht]⟩
        (by linarith only [hend',hb,ht])) (hramp _ ⟨by linarith only [ho,hb,ht],
          by linarith only [hend',hb]⟩ hend')
      exact OuterExposure.upper S est unif hε ha ha' hhi hd hρ hw hcut hM hleft hright
        hJ hR hk hK hH hH' src.anchor src.slope src.bridge ho ht hb hs.le hend' hclear ht'
        ⟨l,u,r,hc⟩ hosc hinc hV hG (hready.loss hZ) (hready.upper a ha') htab
    · unfold retained start at hret
      constructor <;> linarith only [hret.1,hret.2,hb]
  · intro o ho hend t hret hc
    have ho' : 0 ≤ start L o := add_nonneg ho hb.le
    have clear : start L o+OuterGain.core L+1/L^6 ≤ τ := hready.clear hend
    have hEnd := (le_add_of_nonneg_right (by positivity : 0 ≤ 1/L^6)).trans clear
    have htrim : t ∈ Icc (start L o+2*margin L) (start L o+OuterGain.core L-2*margin L) :=
      ⟨by linarith only [hret.1,hb],by linarith only [hret.2,hb]⟩
    have hcan := OuterVariation.candidate S est unif hε ha ha' hhi hd hρ hw hcut hM
      hleft hright hJ hR hk hK hH hH' src.anchor src.slope src.bridge ho' hready.duration_le
      clear hb hp.le hready.small htrim hc
      (src.osc ho' hready.duration_le hEnd (incore o t hret))
      hG hready.slack.le hZ le_rfl (hready.lower a ha')
    rw [← htab] at hcan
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
  · have hwit := OuterLocal.witness S est src tests ha ha' hhi hd hρ hw hcut hwidth
      hM hleft hright hJ hR hk hK hH hH' ho' hready.duration_le clear
      (Ioo_subset_Icc_self ht') hc (hgood t hin l u r hc) he he' htol
    exact .inr (hwit.lower hm hup)
  exact .inl ⟨t,hin,l,u,r,hc,hm⟩

end OracleCount.Penalised.Extreme.Fast.EventPoint
