module
public import HistogramAIC.LikelihoodRetained
import Mathlib.Tactic

/-! Global fitted width by a split and a compensating merge.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short


open Rate PoissonGrid Broad

/-- The ordinary reward scan only. No pack or bias scan is needed for fitted widths. -/
structure BasicScan {n : ℕ} (X : Sample n) (W : ℝ) : Prop where
  geometry : Pair.Geometry n (Pair.joins n) (Pair.cell n W)
  regular : Regular X
  scan : ∀ K, Scan X K (scanLevel n)

theorem basic_of_ready {n : ℕ} {X : Sample n} {W : ℝ} (r : Pair.Ready X W) :
    BasicScan X W := ⟨r.1,r.2.regular,r.2.scan⟩

namespace Bisect

variable {n : ℕ} {X : Sample n} {J : ℝ}

variable [NeZero n] {j : ℕ} {s C H : ℝ}

theorem extra_bound (hv : Valid (mle n j X) X) (hH : 0 < H) (hlong : 2/H ≤ (j:ℝ))
    (scan : ∀ {a b}, Trade.Edge X a b → b-a ≤ 2*H → |gain X a b| ≤ C)
    (q : Seg X (cap X n) (gain X) 0 1 (j+1+1) s) :
    s ≤ train j X + 3*C := by
  have hc : ∀ {a b}, Trade.Edge X a b → b-a ≤ 2*H →
      |Trade.val X a b - (-offset X b - -offset X a)| ≤ C := by
    intro a b e hlen
    have t := scan e hlen
    rw [gain,ite_eq_left ⟨e.lo,e.hi⟩] at t
    convert t using 2
    ring
  obtain ⟨t,a,z,ht⟩ := Trade.shrink_to hH hlong
    (fun e f a => Trade.merge_centered (Z:=fun x => -offset X x) hc e f a)
    (q.raw le_rfl le_rfl (.inl rfl) (.inl rfl)) (by omega)
  obtain ⟨c,hc',he⟩ := Trade.realise hv.1 z
  rw [train_eq hv]
  push_cast at ht
  linarith [(exact_mle hc').2]

theorem fit_width (hv : Valid (mle n j X) X) (hH : 0 < H) (hlong : 2/H ≤ (j:ℝ))
    (scan : ∀ {a b}, Trade.Edge X a b → b-a ≤ 2*H → |gain X a b| ≤ C)
    (w : Window X 0 1 J) (hJ : 1 ≤ J) (hp : 3*C ≤ J) (i : Fin (j+1)) :
    (n:ℝ)*(right (mle n j X) X i-left (mle n j X) X i)^3 < 1000000*J := by
  obtain ⟨a,q,all⟩ := Retain.original hv
  apply one_extra w hJ hp le_rfl le_rfl q (fun _ => extra_bound hv hH hlong scan)
    (left (mle n j X) X i,right (mle n j X) X i)
  apply all
  unfold Retain.kept retained
  exact ite_eq_left ⟨i,rfl,rfl⟩


theorem scan_fit_cap {V W : ℝ} (hV : 1 ≤ V) (hW : 20000*V ≤ W) (hs : Sizes n)
    (g : Pair.Geometry n (Pair.joins n) (Pair.cell n V)) (ready : BasicScan X W)
    (hv : Valid (mle n j X) X) (hlong : 2/Pair.cell n V ≤ (j:ℝ)) (i : Fin (j+1)) :
    cap X (Pair.trialCap n (Pair.cell n W)) (left (mle n j X) X i) (right (mle n j X) X i) := by
  have hn := hs.pos
  have hj := hs.level.1
  have w : Window X 0 1 (scanLevel n) :=
    ⟨le_rfl,le_rfl,by rw [sub_zero]; exact div_le_self zero_le_one hs.sample.le,
      by linarith,fun a b ha hb hw => ready.scan n ha hb hw (Retain.full_cap X a b)⟩
  let H := Pair.cell n V
  let C := Pair.cost n (2*Pair.trialCap n H)
  have scan : ∀ {a b}, Trade.Edge X a b → b-a ≤ 2*H → |gain X a b| ≤ C := by
    intro a b e h
    apply Scan.reward (ready.scan (2*Pair.trialCap n H)) ready.regular (by linarith)
      ⟨e.width,e.occ⟩
    unfold cap
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    have he := w.upper e.lo e.hi e.width
    unfold H at *
    linarith [mul_le_mul_of_nonneg_left h hn.le,g.cap_bounds.1,g.dense,g.many]
  let J := max (scanLevel n) (3*C)
  have hm : scanLevel n ≤ J := le_max_left _ _
  have w' : Window X 0 1 J := ⟨le_rfl,le_rfl,w.wide,w.level.trans hm,
    fun a b ha hb h => (w.scan a b ha hb h).trans hm⟩
  have hfit := fit_width hv g.pos hlong scan w' (hj.trans hm) (le_max_right _ _) i
  have hc := (g.bin_costs (by linarith [hs.logLarge]) le_rfl g.pos.le).1
  rw [mul_assoc,Pair.cell_cube g.sample] at hc
  have hprice : 8000000*(3*C) ≤ W^3*Pair.center n := by
    have hx : 0 < Pair.center n := by unfold Pair.center; linarith [hs.logLarge]
    have hp : 0 < V := by linarith
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ 20000*V) hW 3
    unfold C H
    linarith [mul_le_mul_of_nonneg_right he hx.le,show 0 < V^3*Pair.center n by positivity]
  have hr := price_range (by linarith : 600 ≤ W) hs hprice
  have e := Trade.edges hv i
  have hd : right (mle n j X) X i - left (mle n j X) X i < Pair.cell n W := by
    by_contra! hh
    have ht := pow_le_pow_left₀ ready.1.pos.le hh 3
    unfold J at *
    linarith [mul_le_mul_of_nonneg_left ht hn.le]
  unfold cap
  apply Nat.cast_le (α:=ℝ) |>.mp
  linarith [w.upper e.lo e.hi e.width,mul_le_mul_of_nonneg_left hd.le hn.le,
    ready.1.cap_bounds.1,ready.1.dense,ready.1.many]


theorem scan_window_cap {V W c : ℝ} (hV : 1 ≤ V) (hc : 4 ≤ V*c) (hW : 20000*V ≤ W)
    (hs : Sizes n) (g : Pair.Geometry n (Pair.joins n) (Pair.cell n V))
    (ready : BasicScan X W) (hv : Valid (mle n j X) X)
    (hlarge : 2 ≤ c*scale n) (hlo : c*scale n ≤ (↑(j+1:ℕ):ℝ)) (i : Fin (j+1)) :
    cap X (Pair.trialCap n (Pair.cell n W)) (left (mle n j X) X i) (right (mle n j X) X i) := by
  apply scan_fit_cap hV hW hs g ready hv _ i
  have hn := g.sample
  have hsc : 0 < scale n := by unfold scale root factor; have := log_pos hs.sample; positivity
  rw [Pair.cell,div_div_eq_mul_div,div_le_iff₀ (by linarith : 0 < V)]
  push_cast at hlo
  linarith [mul_le_mul_of_nonneg_right hc hsc.le,
    mul_le_mul_of_nonneg_left (show c*scale n ≤ 2*j by linarith) (by linarith : 0 ≤ V)]

theorem fit_cap {V W : ℝ} (hV : 1 ≤ V) (hW : 20000*V ≤ W) (hs : Sizes n)
    (g : Pair.Geometry n (Pair.joins n) (Pair.cell n V)) (ready : Pair.Ready X W)
    (hv : Valid (mle n j X) X) (hlong : 2/Pair.cell n V ≤ (j:ℝ)) (i : Fin (j+1)) :
    cap X (Pair.trialCap n (Pair.cell n W)) (left (mle n j X) X i) (right (mle n j X) X i) :=
  scan_fit_cap hV hW hs g (basic_of_ready ready) hv hlong i

theorem window_cap {V W c : ℝ} (hV : 1 ≤ V) (hc : 4 ≤ V*c) (hW : 20000*V ≤ W)
    (hs : Sizes n) (g : Pair.Geometry n (Pair.joins n) (Pair.cell n V))
    (ready : Pair.Ready X W) (hv : Valid (mle n j X) X)
    (hlarge : 2 ≤ c*scale n) (hlo : c*scale n ≤ (↑(j+1:ℕ):ℝ)) (i : Fin (j+1)) :
    cap X (Pair.trialCap n (Pair.cell n W)) (left (mle n j X) X i) (right (mle n j X) X i) :=
  scan_window_cap hV hc hW hs g (basic_of_ready ready) hv hlarge hlo i

end Bisect
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
