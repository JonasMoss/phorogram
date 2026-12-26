module
public import Penalised.FastScanProxy
public import Penalised.FastScanTile
public import Penalised.FastScanExternal
import Mathlib.Tactic

/-! Upper shift for a tile with arbitrary exterior choices. An anchor
includes all constants fixed by exterior data. The upper event needs
only approximate optimization over anchors, even if the optimum is
never attained. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanWinShift
open Set Function ScanRamp ScanReveal OracleCount.Penalised.Local

structure Anchor where
  A : ℝ
  B : ℝ
  u : ℝ
  w : ℝ
  D : ℝ

structure Table where
  τ : ℝ
  ξ : ℝ
  g : ℝ
  skip : ℝ
  anchors : Set Anchor

def error (d : Table) (W : ℝ → ℝ) (t : ℝ) :=
  W t + (d.ξ - W d.τ) / d.τ * t

def value (d : Table) (W : ℝ → ℝ) (t : ℝ) (a : Anchor) :=
  a.D + ScanProxy.score a.A a.B d.g a.u a.w t (error d W t)

def rivals (d : Table) (W : ℝ → ℝ) (C : Set ℝ) : Set ℝ :=
  {y | y = d.skip ∨ ∃ t ∈ Icc 0 d.τ, t ∉ C ∧ ∃ a ∈ d.anchors, y = value d W t a}

/-- Every positive relaxation of the tolerance is realized by one
anchor against all exterior competitors, including the no-cut option. -/
def near (d : Table) (W : ℝ → ℝ) (C : Set ℝ) (z ε : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ a ∈ d.anchors, ∀ y ∈ rivals d W C, y ≤ value d W z a + ε + η

/-- The witness beats the supremum of the competing choices by
strictly more than ε. -/
def winsAt (d : Table) (W : ℝ → ℝ) (C : Set ℝ) (z ε : ℝ) : Prop :=
  ∃ a ∈ d.anchors, ∃ η : ℝ, 0 < η ∧ ∀ y ∈ rivals d W C, y + ε + η ≤ value d W z a

def trend (d : Table) (W : ℝ → ℝ) (z r H : ℝ) : Prop :=
  0 ≤ d.g ∧ ∀ a ∈ d.anchors, r ≤ z - a.A ∧ r ≤ a.B - z ∧
    |error d W z - a.u| ≤ H ∧ |a.w - error d W z| ≤ H

variable {d : Table} {W : Path} {C C' : Set ℝ} {o p b z r H δ ε A : ℝ}

theorem near_iff {U : ℝ → ℝ} (ha : d.anchors.Nonempty)
    (hb : BddAbove (value d U z '' d.anchors)) :
    near d U C z ε ↔
      ∀ y ∈ rivals d U C, y ≤ sSup (value d U z '' d.anchors) + ε := by
  constructor
  · intro hn y hy
    by_contra! h
    obtain ⟨a,hm,hv⟩ := hn ((y - (sSup (value d U z '' d.anchors) + ε))/2) (by linarith)
    have hu := le_csSup hb (mem_image_of_mem (value d U z) hm)
    linarith [hv y hy]
  intro h η hη
  have h' := exists_lt_of_lt_csSup (ha.image (value d U z))
    (sub_lt_self (sSup (value d U z '' d.anchors)) hη)
  obtain ⟨_,⟨a,hm,rfl⟩,hv⟩ := h'
  exact ⟨a,hm,fun y hy => by linarith [h y hy]⟩

theorem rivals_eq {U V : ℝ → ℝ} (hτ : U d.τ = V d.τ)
    (h : ∀ t ∈ Icc 0 d.τ, t ∉ C → U t = V t) : rivals d U C = rivals d V C := by
  have sub (U V : ℝ → ℝ) (hτ : U d.τ = V d.τ) (h : ∀ t ∈ Icc 0 d.τ, t ∉ C → U t = V t) :
      rivals d U C ⊆ rivals d V C := by
    rintro y (hy|⟨t,ht,hc,a,ha,rfl⟩)
    · exact .inl hy
    exact .inr ⟨t,ht,hc,a,ha,by rw [value,value,error,error,hτ,h t ht hc]⟩
  exact Subset.antisymm (sub U V hτ h) (sub V U hτ.symm (fun t ht hc => (h t ht hc).symm))

theorem gain_at (hb : 0 < b) (hz : z ∈ Icc (o+b) p) (hτ : p+b ≤ d.τ)
    (hr : 0 < r) (hδ : 0 ≤ δ) (ht : trend d W z r H) {a : Anchor} (ha : a ∈ d.anchors) :
    δ * (d.g * (2*r) - 4*H/r) ≤
      value d (bump o p b (-δ) W) z a - value d W z a := by
  have he : error d (bump o p b (-δ) W) z = error d W z - δ := by
    rw [error,error,bump_plateau hb hz,bump_outside hb (hz.1.trans hz.2)
      (show d.τ ∉ Ioo o (p+b) from fun h => (not_lt.mpr hτ) h.2)]
    ring
  obtain ⟨hu,hw,he₁,he₂⟩ := ht.2 a ha
  rw [value,value,he,add_sub_add_left_eq_sub]
  refine le_trans ?_ (ScanProxy.gain_bound hr hu hw hδ he₁ he₂ d.g)
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (mul_le_mul_of_nonneg_left (by linarith) ht.1) le_rfl) hδ

theorem upper_shift (hb : 0 < b) (hτ : p+b ≤ d.τ)
    (hr : 0 < r) (hδ : 0 ≤ δ) (hg : 2*ε < δ * (d.g * (2*r) - 4*H/r))
    (hz : z ∈ Icc (o+b) p) (ht : trend d W z r H)
    (hn : near d W (Ioo o (p+b)) z ε) :
    winsAt d (bump o p b (-δ) W) (Ioo o (p+b)) z ε := by
  let η := (δ * (d.g * (2*r) - 4*H/r) - 2*ε) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hg)
  obtain ⟨a,ha,he⟩ := hn η hη
  refine ⟨a,ha,η,hη,?_⟩
  have hu := bump_outside (t := d.τ) hb (hz.1.trans hz.2)
  rw [rivals_eq (d := d) (C := Ioo o (p+b)) (hu (show d.τ ∉ Ioo o (p+b) from fun h => (not_lt.mpr hτ) h.2) (-δ) W)
    (fun _ _ h => bump_outside hb (hz.1.trans hz.2) h _ _)]
  intro y hy
  have hv := he y hy
  unfold η at hv ⊢
  linarith [gain_at hb hz hτ hr hδ ht ha]


variable {Ξ ι : Type*} {D : Ξ → Table}

def strict (D : Ξ → Table) (C : Set ℝ) (ε : ℝ) : Set (Ξ × Path) :=
  {q | ∃ z ∈ C, z ∈ Icc 0 (D q.1).τ ∧ winsAt (D q.1) q.2 C z ε}

theorem strict_not_skip {q : Ξ × Path} (h : q ∈ strict D C ε) :
    ¬ ∀ z ∈ Icc 0 (D q.1).τ, ∀ a ∈ (D q.1).anchors,
      value (D q.1) q.2 z a ≤ (D q.1).skip + ε := by
  obtain ⟨z,_,ht,a,ha,η,hη,hw⟩ := h
  intro h
  exact (not_le.mpr (lt_add_of_pos_right _ hη))
    ((hw _ (.inl rfl)).trans (h z ht a ha))

theorem strict_disjoint (D : Ξ → Table) (he : 0 ≤ ε) (h : Disjoint C C') :
    Disjoint (strict D C ε) (strict D C' ε) := by
  refine disjoint_left.mpr ?_
  rintro ⟨i,W⟩ ⟨z,hz,ht,a,ha,η,hη,hwin⟩ ⟨z',hz',ht',a',ha',η',hη',hwin'⟩
  have h₁ := hwin _ (.inr ⟨z',ht',fun hm => disjoint_left.mp h hm hz',a',ha',rfl⟩)
  have h₂ := hwin' _ (.inr ⟨z,ht,fun hm => disjoint_left.mp h hz hm,a,ha,rfl⟩)
  linarith

theorem pairwise_strict (D : Ξ → Table) (he : 0 ≤ ε)
    {cells : ι → Set ℝ} (h : Pairwise (Disjoint on cells)) :
    Pairwise (Disjoint on fun i => strict D (cells i) ε) :=
  fun _ _ hij => strict_disjoint D he (h hij)

/-- The bounds at the witness suffice. No regularity of the other
interior points is used in this direction. -/
def ready (d : Table) (W : ℝ → ℝ) (o p b δ ε r H A : ℝ) : Prop :=
  p+b ≤ d.τ ∧ 2*ε < δ * (d.g * (2*r) - 4*H/r) ∧
  (|W (o+b)-W o| ≤ A ∧ |W (p+b)-W p| ≤ A) ∧
  ∃ z ∈ Icc (o+b) p, trend d W z r H ∧ near d W (Ioo o (p+b)) z ε

theorem moves (ho : 0 ≤ o) (hb : 0 < b) (hop : o+b ≤ p) (hr : 0 < r) (hδ : 0 ≤ δ)
    {E : Set (Ξ × Path)}
    (he : ∀ q ∈ E, ready (D q.1) q.2 o p b δ ε r H A) :
    ScanTile.Moves b (-δ) A E (strict D (Ioo o (p+b)) ε) := by
  refine ⟨o,p,ho,hop,?_,fun q hq => (he q hq).2.2.1⟩
  intro q hq
  obtain ⟨hτ,hg,_,z,hz,ht,hn⟩ := he q hq
  have hmem : z ∈ Ioo o (p+b) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  exact ⟨z,hmem,⟨ho.trans hmem.1.le,hmem.2.le.trans hτ⟩,upper_shift hb hτ hr hδ hg hz ht hn⟩


/-! At a revealed minimum the height is known even when the interior
motion is hidden. Only this point and the exterior are read below. -/

def point (u : ℝ) (y : View) := u + y.2.2.2

def replay (u T : ℝ) (y : View) (t : ℝ) :=
  if t = point u y then y.1.1 u + y.2.2.1
  else ScanOutside.recover u T t (y.1,y.2.1)

variable {u T t : ℝ}

theorem point_data (ht : 0 < T) (u : ℝ) (W : Path) :
    point u (seen ht u W) ∈ Icc u (u+T) ∧
    W (point u (seen ht u W)) = W u + (seen ht u W).2.2.1 := by
  let P := ScanOutside.core u T W
  let z := ScanArgmin.earliest P
  obtain ⟨s,hs,he⟩ := ScanArgmin.earliest_mem ht P
  have hz : z ∈ Icc 0 T := by rw [show z = s.val from he.symm]; exact s.property
  have hv : ScanGaussian.advance u W z = ScanArgmin.level P := by
    change ScanGaussian.advance u W s.val = ScanArgmin.level P at hs
    rwa [he] at hs
  change u+z ∈ Icc u (u+T) ∧ W (u+z) = W u + ScanArgmin.level P
  refine ⟨⟨by linarith [hz.1],by linarith [hz.2]⟩,?_⟩
  rw [← hv]
  simp [ScanGaussian.advance,max_eq_left hz.1]

theorem point_min (ht : 0 < T) (u : ℝ) (W : Path) :
    IsMinOn W (Icc u (u+T)) (point u (seen ht u W)) := by
  let z := ScanArgmin.earliest (ScanOutside.core u T W)
  have hm : z ∈ Icc 0 T ∧ IsMinOn (ScanGaussian.advance u W) (Icc 0 T) z :=
    (ScanArgmin.times_iff _).mp (ScanArgmin.earliest_mem ht _)
  refine isMinOn_iff.mpr fun t h => ?_
  have he := isMinOn_iff.mp hm.2 (t-u) ⟨sub_nonneg.mpr h.1,by linarith [h.2]⟩
  simp only [ScanGaussian.advance,ContinuousMap.coe_mk,max_eq_left hm.1.1,
    max_eq_left (sub_nonneg.mpr h.1),add_sub_cancel,sub_le_sub_iff_right] at he
  exact he

theorem replay_eq (hu : 0 ≤ u) (ht : 0 < T) (W : Path) (ht' : 0 ≤ t)
    (h : t = point u (seen ht u W) ∨ t ≤ u ∨ u+T ≤ t) :
    replay u T (seen ht u W) t = W t := by
  unfold replay
  split_ifs with he
  · rw [he,(point_data ht u W).2]
    exact congrArg (· + (seen ht u W).2.2.1) (ScanUnique.pastPath_eq W ⟨hu,le_rfl⟩)
  exact ScanOutside.recover_mark hu ht ht' (h.resolve_left he) W

/-- The core starts at o+b and has duration T. The enclosing open
cell starts at o and ends at o+b+T+b. -/
def revealed (D : Ξ → Table) (o T b δ ε r H A : ℝ) : Set (Ξ × View) :=
  {q | let U := replay (o+b) T q.2
       let z := point (o+b) q.2
       let p := o+b+T
       p+b ≤ (D q.1).τ ∧ 2*ε < δ * ((D q.1).g * (2*r) - 4*H/r) ∧
       (|U (o+b)-U o| ≤ A ∧ |U (p+b)-U p| ≤ A) ∧
       trend (D q.1) U z r H ∧ near (D q.1) U (Ioo o (p+b)) z ε}

/-- On actual paths the revealed condition is exactly the score
comparison at the first minimum, with the specified trend and ramp
bounds. In particular this equivalence does not require uniqueness. -/
theorem revealed_iff (ht : 0 < T) (ho : 0 ≤ o) (hb : 0 < b) (i : Ξ) (W : Path) :
    (i,seen ht (o+b) W) ∈ revealed D o T b δ ε r H A ↔
      let z := point (o+b) (seen ht (o+b) W)
      let p := o+b+T
      p+b ≤ (D i).τ ∧ 2*ε < δ * ((D i).g * (2*r) - 4*H/r) ∧
      (|W (o+b)-W o| ≤ A ∧ |W (p+b)-W p| ≤ A) ∧
      trend (D i) W z r H ∧ near (D i) W (Ioo o (p+b)) z ε := by
  let y := seen ht (o+b) W
  let z := point (o+b) y
  let U := replay (o+b) T y
  let p := o+b+T
  have hu := add_nonneg ho hb.le
  have hz : z ∈ Icc (o+b) p := (point_data ht _ _).1
  let P (X : ℝ → ℝ) := 2*ε < δ * ((D i).g * (2*r) - 4*H/r) ∧
       (|X (o+b)-X o| ≤ A ∧ |X (p+b)-X p| ≤ A) ∧
       trend (D i) X z r H ∧ near (D i) X (Ioo o (p+b)) z ε
  change (p+b ≤ (D i).τ ∧ P U) ↔ (p+b ≤ (D i).τ ∧ P W)
  refine and_congr_right fun hτ => ?_
  have he (t : ℝ) (hp : 0 ≤ t) (hx : t = z ∨ t ≤ o+b ∨ p ≤ t) : U t = W t :=
    replay_eq hu ht W hp hx
  have hp : 0 ≤ p := add_nonneg hu ht.le
  have hτ' := he _ (le_trans (add_nonneg hp hb.le) hτ) (.inr (.inr
    ((le_add_of_nonneg_right hb.le).trans hτ)))
  have hz' := he _ (hu.trans hz.1) (.inl rfl)
  have hv : error (D i) U z = error (D i) W z := by rw [error,error,hτ',hz']
  have hriv : rivals (D i) U (Ioo o (p+b)) = rivals (D i) W (Ioo o (p+b)) := by
    refine rivals_eq hτ' fun t htm hc => he t htm.1 (.inr ?_)
    by_cases h : t ≤ o+b
    · exact .inl h
    exact .inr (by
      have hl : o < t := by linarith
      have hr := le_of_not_gt (fun h' => hc ⟨hl,h'⟩)
      linarith)
  unfold P trend near value
  rw [he _ hu (.inr (.inl le_rfl)),he _ ho (.inr (.inl (le_add_of_nonneg_right hb.le))),
      he _ (add_nonneg hp hb.le) (.inr (.inr (le_add_of_nonneg_right hb.le))),
      he _ hp (.inr (.inr le_rfl)),hriv,hv]

theorem ready_of_seen (ht : 0 < T) (ho : 0 ≤ o) (hb : 0 < b) (i : Ξ) (W : Path)
    (h : (i,seen ht (o+b) W) ∈ revealed D o T b δ ε r H A) :
    ready (D i) W o (o+b+T) b δ ε r H A := by
  obtain ⟨hτ,hg,hinc,ht',hn⟩ := (revealed_iff ht ho hb i W).mp h
  exact ⟨hτ,hg,hinc,_,(point_data ht _ _).1,ht',hn⟩

theorem moves_base (ht : 0 < T) (ho : 0 ≤ o) (hb : 0 < b) (hr : 0 < r) (hδ : 0 ≤ δ)
    {E : Set (Ξ × View)} (he : E ⊆ revealed D o T b δ ε r H A) :
    ScanTile.Moves b (-δ) A (ScanExternal.base ht (o+b) E)
      (strict D (Ioo o (o+b+T+b)) ε) := by
  apply moves (p := o+b+T) ho hb (le_add_of_nonneg_right ht.le) hr hδ
  exact fun q hq => ready_of_seen ht ho hb q.1 q.2 (he hq)

end OracleCount.Penalised.Extreme.Fast.ScanWinShift
