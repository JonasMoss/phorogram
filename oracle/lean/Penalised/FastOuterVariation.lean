module
public import Penalised.FastOuterTable
public import Penalised.FastOuterTile
public import Penalised.FastOuterTrend
public import Penalised.FastScanLowerShift
public import Penalised.FastScanMargin
import Mathlib.Tactic

/-! Variation of the actual exterior row at a selected interface.
The midpoint estimate uses the empirical fit throughout. The inner shift
changes only the path bounds for the proxy and keeps the tile endpoint. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterVariation
open Real Set Filter Topology ScanWinShift ScanCellScale ScanObserved ScanMove
open OracleCount.Penalised.Local hiding value

variable {n : ℕ} {X : Fin n → ℝ} {D F : Bins} {W U : Path}
  {o T b δ L t τ ξ H K d y h l r α z v σ a u p q w R J M a₀ hi ρ η : ℝ}

/-- The prescribed translation fits inside one unshifted cell oscillation
allowance at large levels. -/
theorem delta_small {ι : Type*} {f : Filter ι} {V : ι → ℝ} (h : Tendsto V f atTop) :
    ∀ᶠ i in f, ScanMargin.delta (V i) ≤ √(duration (V i)*log (V i)) := by
  filter_upwards [h.eventually (eventually_gt_atTop 1),ScanMargin.margin_positive h,
    (ScanMargin.delta_ratio h).eventually (gt_mem_nhds zero_lt_one),
    (count_top h).eventually (eventually_ge_atTop 1)] with i hi hm he hc
  have hv := zero_lt_one.trans hi
  have hl := log_pos hi
  have hd := duration_pos hv
  have he' := (div_lt_one (sqrt_pos.mpr (mul_pos hm hl))).mp he
  refine he'.le.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ hl.le))
  rw [ScanMargin.margin,trim,div_le_iff₀ hv,mul_comm (duration (V i))]
  exact div_le_self (mul_nonneg hv.le hd.le) hc

/-- The two paths differ by a function taking values in [-δ,0].
In particular the increment error also costs at most δ. -/
theorem shift_bounds (hb : 0 < b) (hδ : 0 ≤ δ) (ht : t ∈ Icc (o+2*b) (o+T-2*b))
    (hτ : o+T ≤ τ) (hU : U ∈ ({W,inner o T b δ W} : Set Path)) :
    U τ = W τ ∧ ∀ x : ℝ, U x - W x ∈ Icc (-δ) 0 := by
  rcases hU with rfl|hU
  · exact ⟨rfl,fun x => by rw [sub_self]; exact ⟨neg_nonpos.mpr hδ,le_rfl⟩⟩
  obtain rfl := Set.mem_singleton_iff.mp hU
  refine ⟨stays hb ht _ W (fun hx => by linarith only [hx.2,hτ,hb]),fun x => ⟨?_,?_⟩⟩
  · linarith only [inner_floor hb hδ o T W x]
  have he : min (max (x-(o+T-2*b)) 0) b ≤ min (max (x-(o+b)) 0) b := by
    gcongr
    linarith only [ht.1,ht.2,hb]
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hδ) hb.le
  simp only [ScanMove.inner,ScanRamp.bump,Function.comp_apply,ScanRamp.ramp,ContinuousMap.coe_mk,neg_neg,neg_mul,neg_div]
  linarith only [hh]

theorem shifted (hb : 0 < b) (hδ : 0 ≤ δ) (hsmall : δ ≤ √(duration L * log L))
    (ht : t ∈ Icc (o+2*b) (o+T-2*b)) (hτ : o+T ≤ τ) (hL : 1 ≤ L)
    (he : ∀ s ∈ Icc o (o+T), |W s + (ξ-W τ)/τ*s| ≤ H*√(log L))
    (hm : ∀ s ∈ Icc o (o+T), |W s-W t| ≤ H*√(duration L * log L))
    (hU : U ∈ ({W,inner o T b δ W} : Set Path)) :
    U τ = W τ ∧ ∀ s ∈ Icc o (o+T), |U s + (ξ-W τ)/τ*s| ≤ (H+1)*√(log L) ∧
      |U s-U t| ≤ (H+1)*√(duration L * log L) := by
  obtain ⟨hend,hbound⟩ := shift_bounds hb hδ ht hτ hU
  have hsmall' : δ ≤ √(log L) := hsmall.trans (sqrt_le_sqrt (mul_le_of_le_one_left
    (log_nonneg hL) (show duration L ≤ 1 from rpow_le_one_of_one_le_of_nonpos hL (by norm_num))))
  refine ⟨hend,fun s hs => ?_⟩
  obtain ⟨hs₁,hs₂⟩ := hbound s
  obtain ⟨ht₁,ht₂⟩ := hbound t
  obtain ⟨he₁,he₂⟩ := abs_le.mp (he s hs)
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp (hm s hs)
  constructor
  · rw [abs_le]
    constructor <;> linarith only [he₁,he₂,hs₁,hs₂,hsmall',hδ]
  rw [abs_le]
  constructor <;> linarith only [hm₁,hm₂,hs₁,hs₂,ht₁,ht₂,hsmall]

private theorem core_diff (U : Path) (o : ℝ) (i j : ScanTest.Time T) :
    ScanOutside.core o T U j - ScanOutside.core o T U i = U (o+j.val)-U (o+i.val) := by
  change ScanGaussian.advance o U j.val - ScanGaussian.advance o U i.val = _
  simp [ScanGaussian.advance,max_eq_left j.property.1,max_eq_left i.property.1]

/-- Row variation in the exact units of the lower shift comparison.
The two motion estimates on the core are required only on the source
path. The exterior partition and the selected mark play no role in
the deterministic error bound. -/
theorem variation
    (est : ShapeBlock.Estimates X α z v p q y a h w L R)
    (fit : NearMax w 1 (criterion α z X) D)
    (c : ShapeInterface.Cut D (h/L^6) l (y+h*t) u r)
    (hv : 0 < v) (hh : 0 < h) (hL : 1 ≤ L) (hlog : 1 ≤ log L)
    (ha : 0 < a₀) (ha' : a₀ ≤ a) (hhi : a ≤ hi)
    (hd : 0 < d) (hw : w ≤ d*h) (hcut : h/L^6 ≤ d*h)
    (hleft : p ≤ l) (hright : r ≤ q)
    (hls : d*h ≤ y+h*t-l) (hrs : d*h ≤ r-u)
    (hM : (r-l)/h ≤ M) (hJ : 1/v^α ≤ J) (hR : R ≤ J*√(L*log L))
    (hk : ShapeBalance.coeff a₀ d J M ≤ K) (hK : M ≤ K)
    (hA : d ≤ o-(l-y)/h) (hB : d ≤ (r-y)/h-(o+T))
    (hH : 0 ≤ H) (hH' : 4*(H+1) ≤ K)
    (hl : |deviation (ScanPower.observed X v σ y h) a L ((l-y)/h)| ≤ H*√(log L))
    (hr : |deviation (ScanPower.observed X v σ y h) a L ((r-y)/h)| ≤ H*√(log L))
    (hT : T ≤ duration L) (hτ : o+T ≤ τ)
    (hb : 0 < b) (hδ : 0 ≤ δ) (hsmall : δ ≤ √(duration L * log L))
    (ht : t ∈ Icc (o+2*b) (o+T-2*b))
    (hs : |(ξ-W τ)/τ| ≤ K/2 * √(log L))
    (he : ∀ s ∈ Icc o (o+T), |W s + (ξ-W τ)/τ*s| ≤ H*√(log L))
    (hm : ∀ s ∈ Icc o (o+T), |W s-W t| ≤ H*√(duration L * log L))
    (F : Bins) (ρ : ℝ) :
    let tab := OuterTable.full X w y h τ ρ α z v σ a L ξ
    let e := OuterTable.row X y h α z v σ a L ((l-y)/h) ((r-y)/h) F
    ∀ U ∈ ({W,inner o T b δ W} : Set Path), ∀ s ∈ Icc o (o+T),
      |value tab U s e - value tab U t e +
        a*((r-y)/h-(l-y)/h)*√L*(U s-U t)| ≤ ScanProxyLimit.bound L hi K d := by
  intro tab e U hU
  let i : ScanTest.Time T := ⟨t-o,by
    constructor <;> linarith only [ht.1,ht.2,hb]⟩
  have hi' : o+i.val = t := add_sub_cancel ..
  have hc (j : ScanTest.Time T) : o+j.val ∈ Icc o (o+T) :=
    ⟨le_add_of_nonneg_right j.property.1,add_le_add_right j.property.2 o⟩
  obtain ⟨hend,hbound⟩ := shifted hb hδ hsmall ht hτ hL he hm hU
  have hnoise (j : ScanTest.Time T) :
      |ScanTest.noise (ScanOutside.core o T U) o (U o) ((ξ-W τ)/τ) j| ≤ (H+1)*√(log L) := by
    rw [noise_eq]
    exact (hbound _ (hc j)).1
  have hosc (j : ScanTest.Time T) :
      |ScanOutside.core o T U j - ScanOutside.core o T U i| ≤ K/2*√(duration L * log L) := by
    rw [core_diff,hi']
    exact (hbound _ (hc j)).2.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hH,hH']) (sqrt_nonneg _))
  let offset := OuterFrame.outside α z v X (y+h*((l-y)/h)) (y+h*((r-y)/h)) F
  have hinc : H*√(log L) ≤ (H+1)*√(log L) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sqrt_nonneg _)
  have cmp := ShapeCore.core_compared (i := i) est fit hv hh hL hlog ha ha' hhi hd hw hcut
    hleft hright c hls hrs hM hJ hR hk hK (by rw [hi']) hA hB
    (by positivity : 0 ≤ H+1) hH' (hl.trans hinc) (hr.trans hinc) hnoise hT hs hosc offset
  have hp (j : ScanTest.Time T) :=
    proxy_value X U (D := tab) (g := a) (L := L) α z v σ y h offset
      (show (l-y)/h ≤ o by linarith only [hd,hA])
      (show o+T ≤ (r-y)/h by linarith only [hd,hB]) rfl
      (show (ξ-W τ)/τ = (tab.ξ-U tab.τ)/tab.τ by rw [← hend]; rfl) j
  intro s hmem
  let j : ScanTest.Time T := ⟨s-o,by constructor <;> linarith only [hmem.1,hmem.2]⟩
  have hj : o+j.val = s := add_sub_cancel ..
  have hvary := cmp j
  rw [hp j,hp i,core_diff,hi',hj,← mul_assoc] at hvary
  exact hvary

/-- A selected cut in the twice trimmed core supplies a lower-shift
candidate with a deterministic allowance. All three tolerances and the
trend envelope may be enlarged to common values across the tiles. -/
theorem candidate {f g : ℝ → ℝ} {δ₀ S₀ b₀ V Q P C ε E Z Y G : ℝ}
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
    (ho : 0 ≤ o) (hT : T ≤ duration L) (hend : o+T+1/L^6 ≤ τ)
    (hb : 0 < b) (hδ : 0 ≤ δ) (hsmall : δ ≤ √(duration L * log L))
    (ht : t ∈ Icc (o+2*b) (o+T-2*b))
    (hc : OuterCompare.Has D (h/L^6) y h t)
    (hm : ∀ s ∈ Icc o (o+T), |W s-W t| ≤ H*√(duration L * log L))
    (hG : H*√(log L)+H*√(log L) ≤ G) (hE : 0 ≤ E)
    (hZ : OuterTile.loss α v V C L ε ≤ Z)
    (hY : ScanProxyLimit.bound L hi K d ≤ Y)
    (hgain : Z+Y+E < δ * (a*√L*(2*d)-4*G/d)) :
    ScanLowerShift.candidate (OuterTable.full X w y h τ ρ α z v σ a L ξ)
      W o T b δ d G E Z Y := by
  have hh := S.setup.calibrated.pos
  have hL : 1 ≤ L := by linarith only [S.setup.calibrated.level]
  have hlog := OuterDelete.log_ge S.setup
  have hτ : o+T ≤ τ := (le_add_of_nonneg_right (by positivity : 0 ≤ 1/L^6)).trans hend
  have ht' : t ∈ Icc 0 τ :=
    ⟨by linarith only [ht.1,hb,ho],by linarith only [ht.2,hb,hτ]⟩
  obtain ⟨l,u,r,c⟩ := hc
  obtain ⟨F,hF,hlead⟩ := S.selected hε unif ht' c
  let A := (l-y)/h
  let B := (r-y)/h
  have hA : d ≤ -A := by linarith only [hρ,hF.before]
  have hB : τ+d ≤ B := by linarith only [hρ,hF.after]
  have h₁ : d ≤ |A| := hA.trans (neg_le_abs _)
  have h₂ : d ≤ |B| := (show d ≤ B by linarith only [S.time,hB]).trans (le_abs_self _)
  have h₃ : |A| ≤ M := by
    rw [abs_of_nonpos (by linarith only [hd,hA])]
    linarith only [hM,hF.left]
  have h₄ : |B| ≤ M := by
    rw [abs_of_nonneg (by linarith only [hd,hB,S.time])]
    exact hF.right.trans hM
  have hl : p ≤ l := by
    have hx := (le_div_iff₀ hh).mp (abs_le.mp h₃).1
    linarith only [hleft,hx]
  have hr : r ≤ q := by
    have hx := (div_le_iff₀ hh).mp (abs_le.mp h₄).2
    linarith only [hright,hx]
  have hls : d*h ≤ y+h*t-l := by
    have hx := (div_le_iff₀ hh).mp (show A ≤ -d by linarith only [hA])
    linarith only [hx,mul_nonneg hh.le ht'.1]
  have hrs : d*h ≤ r-u := by
    have hs' : u-(y+h*t) ≤ h/L^6 := by
      rcases c.2.2.2.2 with h|h
      · rw [h,sub_self]
        positivity
      exact h.2
    have hx := (le_div_iff₀ hh).mp hB
    have hy := mul_le_mul_of_nonneg_right
      (show t+1/L^6 ≤ τ by linarith only [hb,hend,ht.2]) hh.le
    rw [add_mul,mul_comm (1/L^6) h,mul_one_div] at hy
    linarith only [hx,hy,hs']
  have hspan : (r-l)/h ≤ 2*M := by
    rw [show (r-l)/h = B-A by unfold A B; rw [← sub_div,sub_sub_sub_cancel_right]]
    linarith only [(abs_le.mp h₃).1,(abs_le.mp h₄).2]
  have hvar := variation est S.fit c S.height hh hL hlog ha ha' hhi hd hw hcut hl hr
    hls hrs hspan hJ hR hk hK (by linarith only [ho,hA]) (by linarith only [hτ,hB])
    hH hH' (hanch _ h₁ h₃) (hanch _ h₂ h₄) hT hτ hb hδ hsmall ht hs
    (fun s hs' => he s ⟨ho.trans hs'.1,hs'.2.trans hτ⟩) hm F ρ
  have ha₁ := ha.trans_le ha'
  have htrend := OuterTrend.of_bounds ha₁.le hd.le hρ hM hanch he hG w α z t ht'
  let k := a*(B-A)*√L
  have hk' : a*√L*(2*d) ≤ k := by
    unfold k
    rw [mul_right_comm a (B-A)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hA,hB,S.time]) (by positivity)
  have hpos : 0 < k := lt_of_lt_of_le
    (by have := zero_lt_one.trans_le hL; positivity) hk'
  have hG' : 0 ≤ G := le_trans (by positivity) hG
  have hkδ : Z+Y < k*δ := by
    rw [mul_comm k]
    exact (lt_of_le_of_lt (le_add_of_nonneg_right hE) hgain).trans_le
      (mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans hk') hδ)
  exact ⟨hτ,hgain,t,ht,htrend,_,hlead.1,k,hpos,hkδ,
    fun x hx => (hlead.2 x hx).trans (add_le_add_right hZ _),
    fun U hU s hs' => (hvar U hU s hs').trans hY⟩

end OracleCount.Penalised.Extreme.Fast.OuterVariation
