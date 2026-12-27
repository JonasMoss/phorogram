module
public import Penalised.FastSlopeSumSandwich
import Mathlib.Tactic

/-! Residual costs for a run of up to four bins on a slope tile.
See oracle/notes/critical-geometry.md, Local shape on a slope, and
oracle/notes/response-profile.md, Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumRunCost
open Real Set ShapeResidual
open ShapeIsolate (Ref)

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ}
  {α p l U M w h L x y R J C T a b i j t v : ℝ}

/-- Common bounds on the whole tile. The height coefficient and the two
score bounds can be chosen at different confidence levels. -/
structure Setup (f g : ℝ → ℝ) (Y : Fin n → ℝ) (α p l U M w h L x y R J C T : ℝ) : Prop where
  model : MarkedCell.Model (ext f) g l U M
  power : 0 ≤ α
  price : p ∈ Icc 0 (2*L)
  width : 0 < w
  left : 0 ≤ x
  right : y ≤ 1
  radius : 0 < R
  span : 4*R ≤ L^3
  ready : ShapeResidual.Ready n w J α l (M*(4*R)+1) h L
  heights : ShapeHeight.Heights (ext f) Y w l U J
  pairs : ShapeLocalPair.Good (densLaw (ext f)) Y w (h*L^3) x y T
  long : ∀ i j : ℝ, x ≤ i → j ≤ y → h/L^6 ≤ j-i →
    score (densLaw (ext f)) (Ico i j) Y ^ 2 ≤ C*log L
  cap : T ≤ 11/10*L
  scale : h/L^6 ≤ ShapeResidual.cutoff l (M*(4*R)+1)*h
  noise : C*log L*U ≤ ShapeResidual.cutoff l (M*(4*R)+1)*L
  small : C*log L ≤ L/2

structure Block (S : Setup f g Y α p l U M w h L x y R J C T) (a b : ℝ) : Prop where
  left : x ≤ a
  right : b ≤ y
  span : b-a ≤ 4*R*h

theorem Setup.block (S : Setup f g Y α p l U M w h L x y R J C T)
    (ha : x ≤ a) (hb : b ≤ y) (hs : b-a ≤ 4*R*h) : Block S a b := ⟨ha,hb,hs⟩

namespace Block
variable {S : Setup f g Y α p l U M w h L x y R J C T} (B : Block S a b)
include B

theorem mean_mem (hi : a ≤ i) (he : i < j) (hj : j ≤ b) :
    avg (ext f) i j ∈ Icc l U := by
  have hs := S.model.slopes i j (S.left.trans (B.left.trans hi)) he.le
    ((hj.trans B.right).trans S.right)
  exact ⟨(le_div_iff₀ (sub_pos.mpr he)).mpr hs.1,(div_le_iff₀ (sub_pos.mpr he)).mpr hs.2⟩

private theorem of_mean (hi : a ≤ i) (he : i < j) (hj : j ≤ b)
    (hv : l/2 ≤ v) (hc : |avg (ext f) i j-v| ≤ h) :
    Ref (ext f) a b l (M*(4*R)+1) h v := by
  have hsub := Icc_subset_Icc (S.left.trans B.left) (B.right.trans S.right)
  have hosc (u) (hu : u ∈ Icc a b) (r) (hr : r ∈ Icc a b) :
      |ext f u-ext f r| ≤ M*(4*R)*h := by
    refine (S.model.lip u (hsub hu) r (hsub hr)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_le.mpr ?_).trans B.span) S.model.nn
    constructor <;> linarith only [hu.1,hu.2,hr.1,hr.2]
  refine ⟨hv,fun u r hu hur hr => ?_⟩
  have hh := ShapeTile.averages S.model.dens.cont hi he hj hosc hu hur hr
  exact (abs_sub_le _ (avg (ext f) i j) _).trans ((add_le_add hh hc).trans_eq (by ring))

theorem population (hi : a ≤ i) (he : w ≤ j-i) (hj : j ≤ b) :
    Ref (ext f) a b l (M*(4*R)+1) h (avg (ext f) i j) := by
  have ht := sub_pos.mp (S.width.trans_le he)
  exact B.of_mean hi ht hj ((half_le_self S.model.pos.le).trans (B.mean_mem hi ht hj).1)
    (by rw [sub_self,abs_zero]; exact S.ready.pos.le)

/-- A nonsmall anchor gives a common reference with zero residual on the
anchor itself. Its empirical height differs from its population mean by at most h. -/
theorem empirical (hi : a ≤ i) (he : w ≤ j-i) (hj : j ≤ b)
    (hsize : ShapeResidual.cutoff l (M*(4*R)+1)*h ≤ j-i) :
    Ref (ext f) a b l (M*(4*R)+1) h (sampleHeight Y i j) := by
  have hw := S.width.trans_le he
  have ht := sub_pos.mp hw
  have hm := B.mean_mem hi ht hj
  have hn : 0 < (n:ℝ) := by
    have := S.ready.size
    exact_mod_cast (by omega : 0 < n)
  have hl := S.left.trans (B.left.trans hi)
  have hr := (hj.trans B.right).trans S.right
  refine B.of_mean hi ht hj (S.heights _ _ hl hr he).2.2.1 ?_
  rw [abs_sub_comm]
  apply le_of_sq_le_sq _ S.ready.pos.le
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ (mul_pos hn hw)
  rw [score_eq S.model.dens S.model.slopes S.model.pos S.ready.size hl ht hr]
  have hz := S.long _ _ (B.left.trans hi) (hj.trans B.right) (S.scale.trans hsize)
  calc
    _ ≤ C*log L*U := mul_le_mul hz hm.2 (S.model.pos.le.trans hm.1) ((sq_nonneg _).trans hz)
    _ ≤ ShapeResidual.cutoff l (M*(4*R)+1)*L := S.noise
    _ = (n:ℝ)*(ShapeResidual.cutoff l (M*(4*R)+1)*h)*h^2 := by rw [← S.ready.cube]; ring
    _ ≤ _ := by gcongr

theorem lower (hv : Ref (ext f) a b l (M*(4*R)+1) h v)
    (hi : a ≤ i) (hj : j ≤ b) (he : w ≤ j-i) :
    -1 ≤ ShapeMerge.cost α p v Y i j :=
  (envelope S.ready S.power S.model.pos S.width S.heights (S.left.trans (B.left.trans hi))
    ((hj.trans B.right).trans S.right) he hv.lower
    (hv.close i j hi (sub_pos.mp (S.width.trans_le he)) hj) S.price).1

private theorem length : b-a ≤ h*L^3 :=
  B.span.trans ((mul_le_mul_of_nonneg_right S.span S.ready.pos.le).trans_eq (mul_comm ..))

private theorem cap (hi : a ≤ i) (hj : j ≤ b) (he : w ≤ j-i) :
    score (densLaw (ext f)) (Ico i j) Y ^ 2 ≤ 11/10*L :=
  (S.pairs.2 i j (B.left.trans hi) (hj.trans B.right) he
    ((sub_le_sub hj hi).trans B.length)).trans S.cap

theorem upper (hv : Ref (ext f) a b l (M*(4*R)+1) h v)
    (hi : a ≤ i) (hj : j ≤ b) (he : w ≤ j-i) (ht : j-i < ShapeResidual.cutoff l (M*(4*R)+1)*h) :
    ShapeMerge.cost α p v Y i j ≤ score (densLaw (ext f)) (Ico i j) Y ^ 2 + L/10 := by
  have hm := S.model.nn
  have hr := S.radius
  exact ShapeResidual.small S.ready S.power S.model.pos S.width S.heights S.model.dens
    S.model.slopes (S.left.trans (B.left.trans hi)) ((hj.trans B.right).trans S.right)
    he hv.lower (by positivity) (hv.close i j hi (sub_pos.mp (S.width.trans_le he)) hj)
    S.price (by linarith only [B.cap hi hj he,S.ready.level]) ht.le

theorem single (hv : Ref (ext f) a b l (M*(4*R)+1) h v)
    (hi : a ≤ i) (hj : j ≤ b) (he : w ≤ j-i) (ht : j-i < ShapeResidual.cutoff l (M*(4*R)+1)*h) :
    ShapeMerge.cost α p v Y i j ≤ 12/10*L := by
  linarith only [B.cap hi hj he,B.upper hv hi hj he ht]

theorem pair (hv : Ref (ext f) a b l (M*(4*R)+1) h v)
    (hi : a ≤ i) (hj : j ≤ b) (he : w ≤ t-i) (he' : w ≤ j-t)
    (ht : t-i < ShapeResidual.cutoff l (M*(4*R)+1)*h) (ht' : j-t < ShapeResidual.cutoff l (M*(4*R)+1)*h) :
    ShapeMerge.cost α p v Y i t + ShapeMerge.cost α p v Y t j ≤ 13/10*L := by
  have h₁ := hi.trans (sub_pos.mp (S.width.trans_le he)).le
  have h₂ := (sub_pos.mp (S.width.trans_le he')).le.trans hj
  have hz := S.pairs.1 (i,t,j)
    ⟨S.left.trans (B.left.trans hi),(hj.trans B.right).trans S.right,he,
      (sub_le_sub h₂ hi).trans B.length,he',(sub_le_sub hj h₁).trans B.length⟩
    ⟨B.left.trans h₁,h₂.trans B.right⟩
  change score (densLaw (ext f)) (Ico i t) Y ^ 2 +
    score (densLaw (ext f)) (Ico t j) Y ^ 2 ≤ T at hz
  linarith only [hz,S.cap,B.upper hv hi h₂ he ht,B.upper hv h₁ hj he' ht']

theorem survive (hv : Ref (ext f) a b l (M*(4*R)+1) h v)
    (hi : a ≤ i) (hj : j ≤ b) (he : w ≤ j-i) (ht : j-i < ShapeResidual.cutoff l (M*(4*R)+1)*h)
    (hlow : 8/10*L ≤ ShapeMerge.cost α p v Y i j) :
    j-i ≤ h/L^6 ∧
      ShapeMerge.cost α p v Y i j ≤ score (densLaw (ext f)) (Ico i j) Y ^ 2 + 6 := by
  have hs : j-i ≤ h/L^6 := by
    by_contra! hh
    have hz := S.long i j (B.left.trans hi) (hj.trans B.right) hh.le
    linarith only [hlow,B.upper hv hi hj he ht,S.small,hz,S.ready.level]
  have hm := S.model.nn
  have hr := S.radius
  exact ⟨hs,ShapeResidual.tiny S.ready S.power S.model.pos S.width S.heights S.model.dens
    S.model.slopes (S.left.trans (B.left.trans hi)) ((hj.trans B.right).trans S.right)
    he hv.lower (by positivity) (hv.close i j hi (sub_pos.mp (S.width.trans_le he)) hj)
    S.price (by linarith only [B.cap hi hj he,S.ready.level]) hs⟩

end Block
end OracleCount.Penalised.Extreme.Fast.SlopeSumRunCost
