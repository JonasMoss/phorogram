module
public import Penalised.FastSlopeSumTileScan
import Mathlib.Tactic

/-! A long enough bin admits four long children that beat the parent even after changing all five auxiliary marks. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumTileSplit
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumEnvelope ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumBounds SlopeSumFit SlopeSumMarked SlopeSumClip SlopeSumFree SlopeSumTrial
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

variable {ν : Measure (Fin n → ℝ)} {H : (ℝ × ℝ) → ℝ} {δ : ℝ}

structure Size (α l U s R : ℝ) : Prop where
  large : 1 ≤ R
  noise : 2*U < (s/4)^2*R^3
  gain : 8*(2*U)^α + 6 < curvature α (l/2) (2*U)*(s/2)^2*R^3/2

theorem size (hl : 0 < l) (hu : l ≤ U) (hs : 0 < s) (α : ℝ) :
    ∃ R, Size α l U s R := by
  obtain ⟨c,hc⟩ := SlopeSumContrast.budget hl hu hs α
  have ht := hc.small
  have hp : 0 < curvature α (l/2) (2*U) :=
    curvature_pos α (half_pos hl) (by linarith)
  have hm : c ≤ c^3 := le_self_pow₀ (by linarith) (by decide : (3:ℕ) ≠ 0)
  refine ⟨c,by linarith,?_,?_⟩
  · linarith [hc.outlier,mul_le_mul_of_nonneg_left hm (sq_nonneg (s/4))]
  linarith [hc.split,mul_le_mul_of_nonneg_left hm
    (show 0 ≤ curvature α (l/2) (2*U)*(s/2)^2 by positivity),
    rpow_pos_of_pos (show 0 < 2*U by linarith) α]

structure Window (f g : ℝ → ℝ) (Y : Fin n → ℝ) (α l U s R w h L x y : ℝ) : Prop where
  dens : Dens f g
  slopes : Slopes f l U
  pos : 0 < l
  upper : l ≤ U
  rise : 0 < s
  steep : Steep f x y s
  left : 0 ≤ x
  right : y ≤ 1
  size : Size α l U s R
  width : 0 < w
  narrow : w ≤ h
  level : 1 ≤ L
  sample : 2 ≤ n
  scale : (n:ℝ)*h^3 = L
  height : ∀ a b, x ≤ a → b ≤ y → w ≤ b-a → sampleHeight Y a b ∈ Icc (l/2) (2*U)
  scan : ∀ a b, x ≤ a → b ≤ y → w ≤ b-a → b-a ≤ 4*(R*h) →
    score (densLaw f) (Ico a b) Y ^ 2 ≤ 2*L

variable (J : Window f g Y α l U s R w h L x y)
include J

theorem Window.room : w ≤ R*h :=
  J.narrow.trans (le_mul_of_one_le_left (J.width.le.trans J.narrow) J.size.large)

theorem Window.close (ha : x ≤ a) (hb : a+R*h ≤ y) :
    |massErr f Y a (a+R*h)| ≤ s*(R*h)^2/4 := by
  by_contra! hu
  have ht := J.width.trans_le J.room
  have h₁ := SlopeSumContrast.mass J.dens J.slopes J.pos J.sample
    (J.left.trans ha) ht (hb.trans J.right) hu.le J.rise
  have h₂ := J.scan a (a+R*h) ha hb (by linarith [J.room]) (by linarith)
  have h₃ := mul_lt_mul_of_pos_right J.size.noise (zero_lt_one.trans_le J.level)
  rw [show (n:ℝ)*(R*h)^3 = R^3*L by rw [← J.scale];ring] at h₁
  unfold ShapePacking.square at h₁
  dsimp only at h₁
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right h₂ (J.pos.le.trans J.upper)]

theorem Window.beats (ha : 0 ≤ α) (hp : p ∈ Icc 0 (2*L))
    (hl : x ≤ a) (hr : b ≤ y) (hw : 4*(R*h) ≤ b-a) :
    criterion α p Y {(a,b)} + 6*L <
      criterion α p Y {(a,a+R*h)} + criterion α p Y {(a+R*h,a+R*h+R*h)} +
      criterion α p Y {(a+R*h+R*h,a+R*h+R*h+R*h)} +
      criterion α p Y {(a+R*h+R*h+R*h,b)} := by
  have hd := J.room
  have ht := J.width.trans_le hd
  have hg := sample_gap J.dens.cont J.steep (show x ≤ a+R*h by linarith)
    ht (by linarith) (J.close (by linarith) (by linarith))
    (J.close (by linarith) (by linarith))
  rw [abs_sub_comm] at hg
  have h₁ := ShapeSplit.gain ha hp.1 (half_pos J.pos) (half_pos J.rise).le ht
    (show a < a+R*h by linarith) (show R*h ≤ a+R*h+R*h-(a+R*h) by linarith)
    (show R*h ≤ a+R*h+R*h+R*h-(a+R*h+R*h) by linarith)
    (show a+R*h+R*h+R*h < b by linarith)
    (J.height _ _ hl hr (by linarith))
    (J.height _ _ hl (by linarith) (by linarith))
    (J.height _ _ (by linarith) (by linarith) (by linarith))
    (J.height _ _ (by linarith) (by linarith) (by linarith))
    (J.height _ _ (by linarith) hr (by linarith)) hg
  have h₂ := mul_lt_mul_of_pos_right J.size.gain (zero_lt_one.trans_le J.level)
  have h₃ := mul_le_mul_of_nonneg_right hp.2
    (rpow_pos_of_pos (mul_pos (by norm_num : (0:ℝ)<2) (J.pos.trans_le J.upper)) α).le
  rw [← J.scale] at h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]


/-- Short-bin weights need no control. Any bin tested in this proof, parent or
child, is long. -/
theorem Window.length (hL : 1 < L) (ha : 0 ≤ α) (hp : p ∈ Icc 0 (2*L))
    (hfit : Trial w x y 1 (marked α p Y H) B)
    (hm : ∀ e : ℝ × ℝ, x ≤ e.1 → e.2 ≤ y → h/L^6 < e.2-e.1 → |H e| ≤ L)
    (he : (a,b) ∈ B) : b-a < 4*(R*h) := by
  by_contra! hw
  have hd := J.room
  have ht := J.width.trans_le hd
  obtain ⟨h₁,_,h₂⟩ := hfit.feasible.1.proper _ he
  change x ≤ a at h₁
  change b ≤ y at h₂
  have hu := J.beats ha hp h₁ h₂ hw
  have hlow := hfit.split he J.width (show w ≤ a+R*h-a by linarith)
    (show w ≤ a+R*h+R*h-(a+R*h) by linarith)
    (show w ≤ a+R*h+R*h+R*h-(a+R*h+R*h) by linarith)
    (by linarith)
  have hstrict : h/L^6 < R*h :=
    (div_lt_self (J.width.trans_le J.narrow) (one_lt_pow₀ hL (by decide : 6 ≠ 0))).trans_le
      (le_mul_of_one_le_left (J.width.le.trans J.narrow) J.size.large)
  have hbound (u v) (hl : x ≤ u) (hr : v ≤ y) (hh : R*h ≤ v-u) :=
    abs_le.mp (hm (u,v) hl hr (hstrict.trans_le hh))
  unfold marked at hlow
  linarith only [hu,hlow,J.level,
    (hbound a b h₁ h₂ (by linarith)).2,
    (hbound a (a+R*h) h₁ (by linarith) (by linarith)).1,
    (hbound (a+R*h) (a+R*h+R*h) (by linarith) (by linarith) (by linarith)).1,
    (hbound (a+R*h+R*h) (a+R*h+R*h+R*h) (by linarith) (by linarith) (by linarith)).1,
    (hbound (a+R*h+R*h+R*h) b (by linarith) h₂ (by linarith)).1]

end OracleCount.Penalised.Extreme.Fast.SlopeSumTileSplit
