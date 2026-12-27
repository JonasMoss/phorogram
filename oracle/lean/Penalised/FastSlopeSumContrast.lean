module
public import Penalised.FastSlopeSumWide
import Mathlib.Tactic

/-! A large intersection of a fitted bin with a slope forces an exceptional count on one enclosed subinterval. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumContrast
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces ScanPower ShapePairRate SlopeSumEnvelope SlopeSumRefine SlopeSumWide ShapeSeparation ShapeSplit
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

def portion (e : ℝ × ℝ) (p q : ℝ) := max (min e.2 q - max e.1 p) 0

def excess (Q : Measure ℝ) (Y : Fin n → ℝ) (L : ℝ) (d : ℝ × ℝ) :=
  max (ShapePacking.square Q Y d - 2*L) 0

structure Budget (α l U s c : ℝ) : Prop where
  small : 64 ≤ c
  outlier : 64*(2*U) ≤ c*(s/4)^2
  split : 64*(8*(2*U)^α+1) ≤ c*(curvature α (l/2) (2*U)*(s/2)^2/2)

theorem budget (hl : 0 < l) (hu : l ≤ U) (hs : 0 < s) (α : ℝ) :
    ∃ c, Budget α l U s c := by
  have hp := curvature_pos α (half_pos hl) (show l/2 ≤ 2*U by linarith)
  have hd : 0 < curvature α (l/2) (2*U)*(s/2)^2/2 := by positivity
  let a := 64*(2*U)/(s/4)^2
  let b := 64*(8*(2*U)^α+1)/(curvature α (l/2) (2*U)*(s/2)^2/2)
  refine ⟨max 64 (max a b),le_max_left ..,?_,?_⟩
  · exact (div_le_iff₀ (by positivity : 0 < (s/4)^2)).mp
      ((le_max_left a b).trans (le_max_right ..))
  exact (div_le_iff₀ hd).mp ((le_max_right a b).trans (le_max_right ..))

structure Sample (f g : ℝ → ℝ) (l U w h L K α v : ℝ) (Y : Fin n → ℝ) (B : Bins) : Prop where
  dens : Dens f g
  slopes : Slopes f l U
  positive : 0 < l
  ordered : l ≤ U
  width : 0 < w
  rate : w ≤ h
  level : 1 ≤ L
  size : 2 ≤ n
  cube : (n:ℝ)*h^3 = L
  fit : NearMax w 1 (criterion α v Y) B
  power : 0 ≤ α
  price : v ∈ Icc 0 (2*L)
  heights : ShapeHeight.Heights f Y w l U K

variable (H : Sample f g l U w h L K α v Y B)
theorem mass (hdens : Dens f g) (hslopes : Slopes f l U) (hl : 0 < l)
    (hn : 2 ≤ n) (ha : 0 ≤ a) (ht : 0 < t) (hb : a+t ≤ 1)
    (hx : s*t^2/4 ≤ |massErr f Y a (a+t)|) (hs : 0 < s) :
    (s/4)^2 * ((n:ℝ)*t^3) ≤
      ShapePacking.square (densLaw f) Y (a,a+t)*U := by
  have he := lt_add_of_pos_right a ht
  have hm := ShapeResidual.score_eq hdens hslopes hl hn ha he hb Y
  have hu := (hslopes a (a+t) ha he.le hb).2
  rw [add_sub_cancel_left] at hu
  have hq : ShapeResidual.avg f a (a+t) ≤ U := by
    rw [ShapeResidual.avg,add_sub_cancel_left,div_le_iff₀ ht]
    exact hu
  have hh : s*t/4 ≤ |sampleHeight Y a (a+t) - ShapeResidual.avg f a (a+t)| := by
    rw [sampleHeight,ShapeResidual.avg,add_sub_cancel_left,← sub_div,abs_div,abs_of_pos ht,
      le_div_iff₀ ht]
    unfold massErr at hx
    linarith only [hx]
  rw [add_sub_cancel_left] at hm
  have h₂ := pow_le_pow_left₀ (by positivity) hh 2
  rw [sq_abs] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (n:ℝ)*t by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq
    (sq_nonneg (score (densLaw f) (Ico a (a+t)) Y)))
  unfold ShapePacking.square
  dsimp only
  linarith only [h₃,hm]

include H

theorem large_count (hc : Budget α l U s c) (hs : 0 < s) (ha : 0 ≤ a)
    (ht : 0 < t) (hb : a+t ≤ 1) (hx : s*t^2/4 ≤ |massErr f Y a (a+t)|) :
    (n:ℝ)*(4*t)^3 ≤ c*(L + excess (densLaw f) Y L (a,a+t)) := by
  have hq := mass H.dens H.slopes H.positive H.size ha ht hb hx hs
  have hu := H.positive.trans_le H.ordered
  have hL := zero_lt_one.trans_le H.level
  let X := ShapePacking.square (densLaw f) Y (a,a+t)
  have hh : X ≤ 2*(L+excess (densLaw f) Y L (a,a+t)) := by
    unfold excess
    linarith only [le_max_left (X-2*L) 0,le_max_right (X-2*L) 0]
  have hd : 0 ≤ L+excess (densLaw f) Y L (a,a+t) := add_nonneg hL.le (le_max_right ..)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (s/4)^2)
  unfold X at hh
  linarith only [hq,mul_le_mul_of_nonneg_right hh hu.le,mul_le_mul_of_nonneg_right hc.outlier hd]


theorem regular_count (hc : Budget α l U s c) (hs : 0 < s) (he : e ∈ B)
    (ht : w ≤ t) (ha : w ≤ a-e.1) (hb : w ≤ e.2-(a+t+t))
    (hg : s/2*t ≤ |sampleHeight Y a (a+t) - sampleHeight Y (a+t) (a+t+t)|) :
    (n:ℝ)*(4*t)^3 ≤ c*L := by
  obtain ⟨hlo,_,hhi⟩ := H.fit.valid.1.proper e he
  have hw := H.width
  have hp := H.positive
  have hu := H.ordered
  have height (x y) (hx : 0 ≤ x) (hy : y ≤ 1) (hd : w ≤ y-x) :=
    (H.heights x y hx hy hd).2.2
  have hi := ShapeSplit.near H.fit (show (e.1,e.2) ∈ B from he)
    H.power H.price.1 (half_pos hp) (half_pos hs).le hw ht ha
    (show t ≤ a+t-a by linarith) (show t ≤ a+t+t-(a+t) by linarith) hb
    (height _ _ hlo hhi (H.fit.valid.2 _ he))
    (height _ _ hlo (by linarith) ha)
    (height _ _ (by linarith) (by linarith) (by linarith))
    (height _ _ (by linarith) (by linarith) (by linarith))
    (height _ _ (by linarith) hhi hb) hg
  have hpos := curvature_pos α (half_pos hp) (show l/2 ≤ 2*U by linarith)
  have hcost := mul_le_mul_of_nonneg_right H.price.2
    (rpow_pos_of_pos (show 0 < 2*U by linarith) α).le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < curvature α (l/2) (2*U)*(s/2)^2/2)
  linarith only [hi,H.level,hcost,mul_le_mul_of_nonneg_right hc.split (zero_lt_one.trans_le H.level).le]


theorem witness (hc : Budget α l U s c) (hs : 0 < s)
    (hp : Steep f p q s) (he : e ∈ B) :
    ∃ d : ℝ × ℝ, e.1 ≤ d.1 ∧ d.2 ≤ e.2 ∧ w ≤ d.2-d.1 ∧
      (n:ℝ)*(portion e p q)^3 ≤ c*(L+excess (densLaw f) Y L d) := by
  have hc' : 0 ≤ c := by linarith [hc.small]
  have trivial_case (h₁ : (n:ℝ)*(portion e p q)^3 ≤ c*L) :
      (n:ℝ)*(portion e p q)^3 ≤ c*(L+excess (densLaw f) Y L e) :=
    h₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right ..)) hc')
  let x := max e.1 p
  let y := min e.2 q
  let t := (y-x)/4
  have hw := H.width
  have hh := hw.trans_le H.rate
  rcases le_or_gt t w with ht|ht
  · have h₁ : portion e p q ≤ 4*h :=
      max_le (by change y-x ≤ _;unfold t at ht;linarith [H.rate]) (by positivity)
    refine ⟨e,le_rfl,le_rfl,H.fit.valid.2 _ he,trivial_case ?_⟩
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0 ≤ portion e p q from le_max_right ..) h₁ 3) (Nat.cast_nonneg n)
    linarith only [h₂,H.cube,mul_le_mul_of_nonneg_right hc.small
      (zero_lt_one.trans_le H.level).le]
  let a := x+t
  have h₁ : e.1 ≤ x := le_max_left ..
  have h₂ : p ≤ x := le_max_right ..
  have h₃ : y ≤ e.2 := min_le_left ..
  have h₄ : y ≤ q := min_le_right ..
  have ht' := hw.trans ht
  have hspan : y-x = 4*t := by unfold t;ring
  have hlen : portion e p q = 4*t := by
    change max (y-x) 0 = _
    rw [hspan,max_eq_left (by positivity)]
  obtain ⟨hl,_,hr⟩ := H.fit.valid.1.proper e he
  have ha : w ≤ a-e.1 := by unfold a;linarith
  have hb : w ≤ e.2-(a+t+t) := by unfold a;linarith
  have ha' : p ≤ a := by unfold a;linarith
  have hb' : a+t+t ≤ q := by unfold a;linarith
  rcases le_or_gt (s*t^2/4) |massErr f Y a (a+t)| with hm|hm
  · refine ⟨(a,a+t),by dsimp;linarith,by dsimp;linarith,by dsimp;linarith,?_⟩
    rw [hlen]
    exact large_count H hc hs (by linarith) ht' (by linarith) hm
  rcases le_or_gt (s*t^2/4) |massErr f Y (a+t) (a+t+t)| with hm'|hm'
  · refine ⟨(a+t,a+t+t),by dsimp;linarith,by dsimp;linarith,by dsimp;linarith,?_⟩
    rw [hlen]
    exact large_count H hc hs (by linarith) ht' (by linarith) hm'
  have hg := sample_gap H.dens.cont hp ha' ht' hb' hm.le hm'.le
  rw [abs_sub_comm] at hg
  refine ⟨e,le_rfl,le_rfl,H.fit.valid.2 _ he,trivial_case ?_⟩
  rw [hlen]
  exact regular_count H hc hs he ht.le ha hb hg

end OracleCount.Penalised.Extreme.Fast.SlopeSumContrast
