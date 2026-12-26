module
public import Penalised.FastOuterVariation
public import Penalised.FastScanExposure
import Mathlib.Tactic

/-! Expose a selected cut through the minimum of its closed core. The
variation estimate is applied on the enclosing cell at zero displacement.
This permits selection at either endpoint of the core. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterExposure
open Real Set ScanWinShift ScanCellScale ScanObserved ScanMove
open OracleCount.Penalised.Local hiding value

variable {Ξ : Type*} {tab : Ξ → Table} {i : Ξ}
  {n : ℕ} {X : Fin n → ℝ} {D : Bins} {W : Path}
  {o T b δ L t τ ξ H K d y h α z v σ a p q w R J M a₀ hi ρ η : ℝ}
  {f g : ℝ → ℝ} {δ₀ S₀ b₀ V Q P C ε E A G V₀ : ℝ}

/-- The endpoint conditions at the revealed minimum follow from a
single oscillation estimate on the core. -/
theorem ends (hT : 0 < T)
    (hm : ∀ s ∈ Icc o (o+T), ∀ x ∈ Icc o (o+T), |W s-W x| ≤ H*√(duration L * log L))
    (hV : ScanMargin.height H L ≤ V₀) :
    ScanEnvelope.good T L V₀ (ScanReveal.seen hT o W).2 := by
  have hbound (s : ℝ) (hs : s ∈ Icc o (o+T)) :
      √L * (W s-W (loc hT o W)) ≤ V₀ := by
    have hx := hm s hs _ (minimum hT o W).1
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) (sqrt_nonneg _)).trans ?_
    exact le_trans (by unfold ScanMargin.height; exact le_of_eq (by ring)) hV
  have ht := le_add_of_nonneg_right (a := o) hT.le
  exact ScanExposure.good_of_ends hT (hbound o (left_mem_Icc.mpr ht))
    (hbound _ (right_mem_Icc.mpr ht))

/-- The empirical row competes with every exterior at the minimum of
the closed core. The table may be any version agreeing at this sample. -/
theorem upper
    (S : OuterTile.Site f g X D w y h τ ρ α z v L η δ₀ S₀ p q b₀ V Q P C)
    (est : ShapeBlock.Estimates X α z v p q y a h w L R)
    (unif : OuterTable.Uniform X w y h τ ρ α z v σ a L ξ ε W) (hε : 0 ≤ ε)
    (ha : 0 < a₀) (ha' : a₀ ≤ a) (hhi : a ≤ hi)
    (hd : 0 < d) (hρ : d ≤ ρ/2) (hw : w ≤ d*h) (hcut : h/L^6 ≤ d*h)
    (hM : 3*ρ ≤ M) (hleft : p ≤ y-M*h) (hright : y+M*h ≤ q)
    (hJ : 1/v^α ≤ J) (hR : R ≤ J*√(L*log L))
    (hk : ShapeBalance.coeff a₀ d J (2*M) ≤ K) (hK : 2*M ≤ K)
    (hH : 0 ≤ H) (hH' : 4*(H+1) ≤ K)
    (hanch : ∀ x, d ≤ |x| → |x| ≤ M →
      |deviation (ScanPower.observed X v σ y h) a L x| ≤ H*√(log L))
    (hs : |(ξ-W τ)/τ| ≤ K/2 * √(log L))
    (he : ∀ s ∈ Icc 0 τ, |W s + (ξ-W τ)/τ*s| ≤ H*√(log L))
    (ho : 0 ≤ o) (hT : 0 < T) (hb : 0 < b) (hsize : b+T+b ≤ duration L)
    (hend : o+b+T+b ≤ τ) (hclear : o+b+T+1/L^6 ≤ τ)
    (ht : t ∈ Icc (o+b) (o+b+T)) (hc : OuterCompare.Has D (h/L^6) y h t)
    (hm : ∀ s ∈ Icc o (o+b+T+b), ∀ x ∈ Icc o (o+b+T+b),
      |W s-W x| ≤ H*√(duration L * log L))
    (hinc : |W (o+b)-W o| ≤ A ∧ |W (o+b+T+b)-W (o+b+T)| ≤ A)
    (hV : ScanMargin.height H L ≤ V₀) (hG : H*√(log L)+H*√(log L) ≤ G)
    (hloss : OuterTile.loss α v V C L ε + ScanProxyLimit.bound L hi K d ≤ E)
    (hgain : 2*E < δ * (a*√L*(2*d)-4*G/d))
    (htab : tab i = OuterTable.full X w y h τ ρ α z v σ a L ξ) :
    (i,ScanReveal.seen hT (o+b) W) ∈ ScanExposure.upper tab o T b δ E d G A L V₀ := by
  have hsub : Icc (o+b) (o+b+T) ⊆ Icc o (o+b+T+b) :=
    Icc_subset_Icc (le_add_of_nonneg_right hb.le) (le_add_of_nonneg_right hb.le)
  have htile : Icc o (o+b+T+b) ⊆ Icc 0 τ := Icc_subset_Icc ho hend
  refine ⟨?_,ends hT (fun s hs x hx => hm s (hsub hs) x (hsub hx)) hV⟩
  have hh := S.setup.calibrated.pos
  have hL : 1 ≤ L := by linarith only [S.setup.calibrated.level]
  have hlog := OuterDelete.log_ge S.setup
  have ht' := htile (hsub ht)
  obtain ⟨l,u,r,c⟩ := hc
  obtain ⟨F,hF,hlead⟩ := S.selected hε unif ht' c
  let x := (l-y)/h
  let z' := (r-y)/h
  have hx : d ≤ -x := by linarith only [hρ,hF.before]
  have hz : τ+d ≤ z' := by linarith only [hρ,hF.after]
  have h₁ : d ≤ |x| := hx.trans (neg_le_abs _)
  have h₂ : d ≤ |z'| := (show d ≤ z' by linarith only [S.time,hz]).trans (le_abs_self _)
  have h₃ : |x| ≤ M := by
    rw [abs_of_nonpos (by linarith only [hd,hx])]
    linarith only [hM,hF.left]
  have h₄ : |z'| ≤ M := by
    rw [abs_of_nonneg (by linarith only [hd,hz,S.time])]
    exact hF.right.trans hM
  have hl : p ≤ l := by
    have h := (le_div_iff₀ hh).mp (abs_le.mp h₃).1
    linarith only [hleft,h]
  have hr : r ≤ q := by
    have h := (div_le_iff₀ hh).mp (abs_le.mp h₄).2
    linarith only [hright,h]
  have hls : d*h ≤ y+h*t-l := by
    have h := (div_le_iff₀ hh).mp (show x ≤ -d by linarith only [hx])
    linarith only [h,mul_nonneg hh.le ht'.1]
  have hrs : d*h ≤ r-u := by
    have hs' : u-(y+h*t) ≤ h/L^6 := by
      rcases c.2.2.2.2 with h|h
      · rw [h,sub_self]
        positivity
      exact h.2
    have h₅ := (le_div_iff₀ hh).mp hz
    have hy := mul_le_mul_of_nonneg_right
      (show t+1/L^6 ≤ τ by linarith only [hclear,ht.2]) hh.le
    rw [add_mul,mul_comm (1/L^6) h,mul_one_div] at hy
    linarith only [h₅,hy,hs']
  have hspan : (r-l)/h ≤ 2*M := by
    rw [show (r-l)/h = z'-x by unfold x z'; rw [← sub_div,sub_sub_sub_cancel_right]]
    linarith only [(abs_le.mp h₃).1,(abs_le.mp h₄).2]
  have hsum : o+(b+T+b) = o+b+T+b := by ring
  have hτ : o+(b+T+b) ≤ τ := hsum.le.trans hend
  have hcell : t ∈ Icc (o+2*(b/2)) (o+(b+T+b)-2*(b/2)) := by
    constructor <;> linarith only [ht.1,ht.2]
  have hvar := OuterVariation.variation est S.fit c S.height hh hL hlog ha ha' hhi hd hw hcut hl hr
    hls hrs hspan hJ hR hk hK (by linarith only [ho,hx]) (by linarith only [hτ,hz])
    hH hH' (hanch _ h₁ h₃) (hanch _ h₂ h₄) hsize hτ (half_pos hb) (le_refl 0)
    (sqrt_nonneg _) hcell hs (fun s hs' => he s ⟨ho.trans hs'.1,hs'.2.trans hτ⟩)
    (fun s hs' => hm s (by rwa [hsum] at hs') t (hsub ht)) F ρ W (by simp)
  have htrend := OuterTrend.of_bounds (ha.le.trans ha') hd.le hρ hM hanch he hG w α z _
    (htile (hsub (minimum hT (o+b) W).1))
  have hcoef : 0 ≤ a*(z'-x)*√L := by
    have := ha.trans_le ha'
    have : 0 ≤ z'-x := by linarith only [hx,hz,S.time,hd]
    positivity
  rw [ScanWinShift.revealed_iff hT ho hb]
  dsimp only
  rw [htab]
  refine ⟨hend,hgain,hinc,htrend,?_⟩
  exact ScanExposure.near_at_min hT ht hlead.1 hcoef hlead.2
    (fun s hs' => hvar s (by rw [hsum]; exact hsub hs')) hloss

end OracleCount.Penalised.Extreme.Fast.OuterExposure
