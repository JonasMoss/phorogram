module
public import Penalised.FastOuterLocal
public import Penalised.FastSlopeSumOuterTilt
import Mathlib.Tactic

/-! Witnesses for the two selected alternatives with a tilted reward and a
surcharge. See oracle/notes/rare-exterior.md, Tilted fits on an interior window. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanWitness
open Real Set ScanTest ScanObserved ScanBlocks ScanCellScale OuterLocal
  SlopeSumTrial SlopeSumOffer SlopeSumMarked SlopeSumBounds
open OracleCount.Penalised.Local (Path)

variable {n : ℕ} {X : Fin n → ℝ} {D : Bins} {W U : Path} {f : ℝ → ℝ}
  {o T L t τ ξ H K d y h l r α z v σ a u q w R J M hi ρ η : ℝ}
  {ε x δ e tol x₀ x₁ γ θ Δ C x' ε' b s : ℝ}

private theorem near_mono {S : Scores T} {V : ℝ} (hn : Near S L δ V)
    (h : δ ≤ tol) : Near S L tol V :=
  ⟨fun i => (hn.empty i).trans (add_le_add_right h _),
    fun i d hd => (hn.marked i d hd).trans (add_le_add_right h _)⟩

theorem witness
    (hf : Trial w x₀ x₁ Δ (marked α z X (reward γ f h L K θ q X)) D)
    (src : OuterNoise.Source X W y h τ v σ a ξ L d M H C)
    (tests : OuterLocal.Tests X W U y h τ α z v σ a ξ L d M x ε)
    (hx : 0 ≤ x₀) (hx' : x₁ ≤ 1) (hh : 0 < h) (hL : 1 ≤ L)
    (hw : 0 < w) (hwidth : w = h*width L) (hw' : w ≤ d*h)
    (hv : 0 < v) (hK : 0 ≤ K) (ha : 0 ≤ a) (hhi : a ≤ hi)
    (hd : 0 < d) (hρ : d ≤ ρ/2) (hM : 3*ρ ≤ M) (hC : 2*M ≤ C)
    (hH : 0 ≤ H) (hH' : 4*(H+1) ≤ C) (hJ : J ≤ C)
    (ho : 0 ≤ o) (hT : T ≤ duration L) (hend : o+T+1/L^6 ≤ τ)
    (ht : t ∈ Icc o (o+T))
    (c : ShapeInterface.Cut D (h/L^6) l (y+h*t) u r)
    (hg : ShapeAnchor.Regular ((l-y)/h) ((r-y)/h) τ ρ η)
    (hmid : |(2*(y+h*t)-l-r)/h| ≤ J*(log L/L)^(1/4:ℝ))
    (hε : ε+|x+q/v^α-x'| ≤ e) (hvar : ScanProxyLimit.bound L hi C d ≤ e)
    (hleft : ∀ j ∈ SlopeSumOuterShift.moves y h o T L,
      |reward γ f h L K θ q X (l,y+h*t) - reward γ f h L K θ q X (l,j)| ≤ ε')
    (hright : ∀ j ∈ SlopeSumOuterShift.moves y h o T L,
      |reward γ f h L K θ q X (u,r) - reward γ f h L K θ q X (j,r)| ≤ ε')
    (htol : (Δ+2*ε')/v^α ≤ tol) :
    Witness W U L x' o T t h (y+h*t) u e tol (a*(2*ρ-3*η)) (a*(2*ρ+3*η)) := by
  have htau : o+T ≤ τ := (le_add_of_nonneg_right (by positivity : 0 ≤ 1/L^6)).trans hend
  have htime := ho.trans (ht.1.trans (ht.2.trans htau))
  obtain ⟨h₁,h₂,hl,hr,hlong,hrong⟩ := hg.scaled hh hρ ho hend
  let A := (l-y)/h
  let B := (r-y)/h
  have hA : d ≤ -A := by linarith only [hρ,hg.before]
  have hB : τ+d ≤ B := by linarith only [hρ,hg.after]
  have h₃ : |A| ≤ M := by
    rw [abs_of_nonpos (by linarith only [hd,hA])]
    linarith only [hM,h₁]
  have h₄ : |B| ≤ M := by
    rw [abs_of_nonneg (by linarith only [hd,hB,htime])]
    exact h₂.trans hM
  let i : Time T := ⟨t-o,by constructor <;> linarith only [ht.1,ht.2]⟩
  have hi' : o+i.val = t := add_sub_cancel ..
  have hpos : y+h*t = y+h*(o+i.val) := by rw [hi']
  have hc (j : Time T) : o+j.val ∈ Icc o (o+T) :=
    ⟨le_add_of_nonneg_right j.property.1,add_le_add_right j.property.2 o⟩
  have hnoise (j : Time T) :
      |ScanTest.noise (ScanOutside.core o T W) o (W o) ((ξ-W τ)/τ) j| ≤ H*√(log L) := by
    rw [noise_eq]
    exact src.bridge _ ⟨ho.trans (hc j).1,(hc j).2.trans htau⟩
  have hosc (j : Time T) :
      |ScanOutside.core o T W j - ScanOutside.core o T W i| ≤ C/2*√(duration L * log L) := by
    have he : ScanOutside.core o T W j - ScanOutside.core o T W i = W (o+j.val)-W t := by
      change ScanGaussian.advance o W j.val - ScanGaussian.advance o W i.val = _
      simp [ScanGaussian.advance,max_eq_left j.property.1,max_eq_left i.property.1,hi']
    rw [he]
    exact (src.osc ho hT htau ht _ (hc j)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hH,hH']) (sqrt_nonneg _))
  have hbal : |2*(o+i.val)-A-B| ≤ C * ScanProxyLimit.quarter L := by
    rw [show 2*(o+i.val)-A-B = (2*(y+h*t)-l-r)/h by rw [hi'];unfold A B;field_simp;ring]
    have := log_nonneg hL
    have := zero_lt_one.trans_le hL
    exact hmid.trans (mul_le_mul_of_nonneg_right hJ (by positivity))
  have cmp := ShapeProxy.observed_table (α := α) (z := z) hL hd
    (by linarith only [hA,ho] : d ≤ o-A) (by linarith only [hB,htau] : d ≤ B-(o+T))
    ha hhi hH (src.anchor _ (hA.trans (neg_le_abs _)) h₃)
    (src.anchor _ ((show d ≤ B by linarith only [htime,hB]).trans (le_abs_self _)) h₄)
    hnoise hbal hT (by linarith only [(abs_le.mp h₃).1,(abs_le.mp h₄).2,hC])
    (by linarith only [hH']) src.slope hosc 0
  have happrox := tests o T A B ho hend (by linarith only [hM,h₁]) (h₂.trans hM)
    (by rw [show A = (l-y)/h from rfl,hl]; exact hx.trans (hf.feasible.1.proper _ c.1).1)
    (by rw [show B = (r-y)/h from rfl,hr]; exact (hf.feasible.1.proper _ c.2.1).2.2.trans hx')
    hlong hrong 0
  have happrox' := SlopeSumOuterShift.approx_at (a := x') (b := q/v^α) happrox le_rfl
  have hmin : width L ≤ d :=
    le_of_mul_le_mul_left (hwidth.ge.trans (hw'.trans_eq (mul_comm d h))) hh
  have hroom := ShapeSwap.Room.of_scaled hh hwidth.le hmin hlong hrong y
  rw [hl,hr] at hroom
  have hn := SlopeSumOuterShift.fine hf c hw hv hK (zero_le_one.trans hL) hroom
    hleft hright hpos hwidth W σ a ((ξ-W τ)/τ) 0
  let scores := SlopeSumOuterShift.shift (table X W T α z v σ y h A B o a ((ξ-W τ)/τ) L 0)
    (q/v^α)
  obtain ⟨hlo,hup⟩ := abs_le.mp hg.span
  refine ⟨i,hi',a*(B-A),scores,⟨fun j => (happrox'.empty j).trans hε,
    fun j q hq => (happrox'.marked j q hq).trans hε⟩,fun j => (cmp j).trans hvar,
    mul_nonneg ha (by linarith only [hA,hB,htime,hd]),
    mul_le_mul_of_nonneg_left (by linarith only [hlo]) ha,
    mul_le_mul_of_nonneg_left (by linarith only [hup]) ha,?_,?_⟩
  · exact fun h => near_mono (hn.1 h) htol
  exact fun h => ⟨(hn.2 h).1,near_mono (hn.2 h).2 htol⟩

/-- Simple cap bound for all surcharges. -/
theorem coarse
    (hf : Trial w x₀ x₁ Δ (marked α z X (reward γ f h L K θ q X)) D)
    (src : OuterNoise.Source X W y h τ v σ a ξ L d M H C)
    (tests : OuterLocal.Tests X W U y h τ α z v σ a ξ L d M x ε)
    (hx : 0 ≤ x₀) (hx' : x₁ ≤ 1) (hh : 0 < h) (hL : 1 ≤ L)
    (hw : 0 < w) (hwidth : w = h*width L) (hw' : w ≤ d*h)
    (hv : 0 < v) (hK : 0 ≤ K) (ha : 0 ≤ a) (hhi : a ≤ hi)
    (hd : 0 < d) (hρ : d ≤ ρ/2) (hM : 3*ρ ≤ M) (hC : 2*M ≤ C)
    (hH : 0 ≤ H) (hH' : 4*(H+1) ≤ C) (hJ : J ≤ C)
    (ho : 0 ≤ o) (hT : T ≤ duration L) (hend : o+T+1/L^6 ≤ τ)
    (ht : t ∈ Icc o (o+T))
    (c : ShapeInterface.Cut D (h/L^6) l (y+h*t) u r)
    (hg : ShapeAnchor.Regular ((l-y)/h) ((r-y)/h) τ ρ η)
    (hmid : |(2*(y+h*t)-l-r)/h| ≤ J*(log L/L)^(1/4:ℝ))
    (hε : ε+|x+q/v^α-x'| ≤ e) (hvar : ScanProxyLimit.bound L hi C d ≤ e)
    (hc : h/L^6 < d*h) (hθ : |θ| ≤ 1) (htol : (Δ+4*K)/v^α ≤ tol) :
    Witness W U L x' o T t h (y+h*t) u e tol (a*(2*ρ-3*η)) (a*(2*ρ+3*η)) := by
  obtain ⟨_,_,_,_,hl,hr⟩ := hg.scaled hh hρ ho hend
  have hlong (j) (hj : j ∈ SlopeSumOuterShift.moves y h o T L) :
      h/L^6 < j-l ∧ h/L^6 < r-j := by
    have h₁ := (div_le_iff₀ hh).mp (show (l-y)/h ≤ o-d by linarith only [hl])
    have h₂ := (le_div_iff₀ hh).mp hr
    have hr' := hj.2
    constructor <;> linarith only [h₁,h₂,hc,hj.1,hr']
  have hcap (b : ℝ × ℝ) (h : h/L^6 < b.2-b.1) :=
    SlopeSumOffer.long (e := b) hK hθ γ f q X h
  refine witness (ε' := 2*K) hf src tests hx hx' hh hL hw hwidth hw' hv hK ha hhi hd hρ hM
    hC hH hH' hJ ho hT hend ht c hg hmid hε hvar ?_ ?_ (by rw [show (2:ℝ)*(2*K) = 4*K by ring];exact htol)
  · intro j hj
    exact (abs_sub _ _).trans ((add_le_add (hcap _ c.2.2.1)
      (hcap _ (hlong j hj).1)).trans (two_mul K).ge)
  intro j hj
  exact (abs_sub _ _).trans ((add_le_add (hcap _ c.2.2.2.1)
    (hcap _ (hlong j hj).2)).trans (two_mul K).ge)

/-- Variation bound for a small moving core on the retained events. -/
theorem fine
    (hf : Trial w x₀ (x₀+tileWidth h L) Δ (marked α z X (reward γ f h L K θ q X)) D)
    (src : OuterNoise.Source X W y h τ v σ a ξ L d M H C)
    (tests : OuterLocal.Tests X W U y h τ α z v σ a ξ L d M x ε)
    (hx : 0 ≤ x₀) (hx' : x₀+tileWidth h L ≤ 1) (hh : 0 < h) (hL : 1 ≤ L)
    (hw : 0 < w) (hwidth : w = h*width L) (hw' : w ≤ d*h)
    (hv : 0 < v) (hK : 0 ≤ K) (ha : 0 ≤ a) (hhi : a ≤ hi)
    (hd : 0 < d) (hρ : d ≤ ρ/2) (hM : 3*ρ ≤ M) (hC : 2*M ≤ C)
    (hH : 0 ≤ H) (hH' : 4*(H+1) ≤ C) (hJ : J ≤ C)
    (ho : 0 ≤ o) (hT : T ≤ duration L) (hend : o+T+1/L^6 ≤ τ)
    (ht : t ∈ Icc o (o+T))
    (c : ShapeInterface.Cut D (h/L^6) l (y+h*t) u r)
    (hg : ShapeAnchor.Regular ((l-y)/h) ((r-y)/h) τ ρ η)
    (hmid : |(2*(y+h*t)-l-r)/h| ≤ J*(log L/L)^(1/4:ℝ))
    (hε : ε+|x+q/v^α-x'| ≤ e) (hvar : ScanProxyLimit.bound L hi C d ≤ e)
    (hs : SlopeSumRunScale.Separated f X D h L z δ R s)
    (hm : SlopeSumOuterTilt.Moves f X γ h L x₀ δ R b ε')
    (htiny : T+1/L^6 ≤ b) (hθ : |θ| ≤ 1) (htol : (Δ+2*ε')/v^α ≤ tol) :
    Witness W U L x' o T t h (y+h*t) u e tol (a*(2*ρ-3*η)) (a*(2*ρ+3*η)) := by
  have htl : y+h*t-l ∈ Icc (δ*h) (R*h) :=
    ⟨le_of_not_gt fun hn => c.2.2.1.not_ge (hs.2.2 _ _ c.1 hn).1,(hs.1 _ c.1).le⟩
  have htr : r-u ∈ Icc (δ*h) (R*h) :=
    ⟨le_of_not_gt fun hn => c.2.2.2.1.not_ge (hs.2.2 _ _ c.2.1 hn).1,(hs.1 _ c.2.1).le⟩
  have htu : y+h*t ≤ u := c.2.2.2.2.elim (fun h => h.ge)
    (fun h => (hf.feasible.1.proper _ h.1).2.1.le)
  have hgap : u-(y+h*t) ≤ h/L^6 := by
    rcases c.2.2.2.2 with rfl|h
    · rw [sub_self];positivity
    exact h.2
  have ht' : y+h*t ∈ SlopeSumOuterShift.moves y h o T L :=
    ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.1 hh.le),
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (ht.2.trans (le_add_of_nonneg_right (by positivity))) hh.le)⟩
  have hu' : u ∈ SlopeSumOuterShift.moves y h o T L :=
    ⟨ht'.1.trans htu,by rw [mul_add h (o+T),mul_one_div]; linarith only [hgap,mul_le_mul_of_nonneg_left ht.2 hh.le]⟩
  obtain ⟨hl,hr⟩ := hm.bounds (hf.feasible.1.proper _ c.1).1
    (hf.feasible.1.proper _ c.2.1).2.2 htu htl htr hh htiny ht' hu' hθ K q
  exact witness hf src tests hx hx' hh hL hw hwidth hw' hv hK ha hhi hd hρ hM
    hC hH hH' hJ ho hT hend ht c hg hmid hε hvar hl hr htol

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanWitness
