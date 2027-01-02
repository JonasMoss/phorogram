module
public import HistogramAIC.LikelihoodAdjacent
import Mathlib.Tactic

/-! Merging a fixed even number of consecutive short bins.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

open Rate PoissonGrid Broad

namespace Run
open Slack
variable {n K m q : ℕ} {X : Sample n} {A B l r s p δ W : ℝ} {a : List Edge}

theorem pairs (h : Adjacent.Sparse X) (hr : r ≤ 1)
    (t : Chain X K l r m s a) (hm : m = 2*q)
    (cheap : tally a (Adjacent.fee X) < 1) :
    tally a (excess X) ≤ m * Pair.price n := by
  induction q generalizing l m s a with
  | zero => cases t <;> omega
  | succ q ih =>
    cases t with
    | single => omega
    | @cons l x r k u b e c cut tail =>
      cases tail with
      | single f _ =>
        simp only [tally,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at cheap ⊢
        push_cast
        linarith [Adjacent.pair h hr e f cut cheap]
      | @cons x y r k v b f _ _ rest =>
        have hy := rest.lt.le.trans hr
        have hn : 0 ≤ tally b (Adjacent.fee X) := by
          apply List.sum_nonneg
          intro z hz
          obtain ⟨⟨i,j⟩,hb,rfl⟩ := List.mem_map.mp hz
          obtain ⟨_,g,hj⟩ := Retain.inside rest hb
          exact Adjacent.nonneg h g.lt.le (hj.trans hr)
        have hu := Adjacent.nonneg h e.lt.le (f.lt.le.trans hy)
        have hv := Adjacent.nonneg h f.lt.le hy
        rw [show ∀ c d b F, tally (c::d::b) F = F c.1 c.2 + (F d.1 d.2 + tally b F)
          by simp [tally]] at cheap ⊢
        dsimp only at cheap ⊢
        have hp := Adjacent.pair h hy e f cut (by linarith)
        have ht := ih rest (by omega) (by linarith)
        push_cast
        linarith

theorem freeze [NeZero n]
    (reg : Strip.Region X A B A B (scanLevel n) (binCount X A B))
    (hf : Strip.fee n (binCount X A B) (scanLevel n) (B-A) (B-A) ≤ 1/6)
    (t : Chain X K l r m s a) (hl : A ≤ l) (hr : r ≤ B) :
    s ≤ tally a (excess X) + Trade.trial X l r (Strip.avg A B) +
      offset X r - offset X l + m/6 := by
  have one {x y : ℝ} (e : Bin X x y) (hx : A ≤ x) (hy : y ≤ B) :
      gain X x y ≤ excess X x y + Trade.trial X x y (Strip.avg A B) +
        offset X y - offset X x + 1/6 := by
    have hx' := reg.left.trans hx
    have h := reg.change hx hy e.lt.le hx hy e.lt.le le_rfl le_rfl (hx.trans (e.lt.le.trans hy))
    rw [gain,ite_eq_left ⟨hx',hy.trans reg.right⟩,Replace.middle e hx']
    unfold Strip.avg at *
    linarith
  induction t with
  | single e _ => simpa [tally] using one e hl hr
  | cons e _ _ tail ih =>
    rw [Trade.add_trial e.lt.le tail.lt.le]
    have u := one e hl (tail.lt.le.trans hr)
    have v := ih (hl.trans e.lt.le) hr
    simp only [tally,List.map_cons,List.sum_cons] at v ⊢
    push_cast
    linarith


def short (n : ℕ) (b : Edge) := Rate.mass n b.1 b.2 < 2*n*longWidth n

theorem span [NeZero n] (t : Chain X K l r m s a) (hl : 0 ≤ l)
    (hs : ∀ b ∈ a, short n b) :
    Bin X l r ∧ r-l ≤ (4*m)*longWidth n := by
  induction t with
  | single e _ =>
    refine ⟨e,?_⟩
    simpa using Adjacent.narrow hl e (hs _ (List.mem_singleton.mpr rfl)).le
  | @cons l x r k u b e _ _ tail ih =>
    obtain ⟨i,hi⟩ := e.occ
    refine ⟨⟨by linarith [e.width,tail.lt],i,hi.1,hi.2.trans tail.lt.le⟩,?_⟩
    have hx := Adjacent.narrow hl e (hs (l,x) (by simp)).le
    have hu := (ih (hl.trans e.lt.le) (fun c hc => hs _ (List.mem_cons_of_mem _ hc))).2
    push_cast
    linarith

structure Ready (n m : ℕ) (W : ℝ) : Prop where
  small : Strip.Small n W (4*m)
  cap_le : 3*n*((4*m)*longWidth n)+6*scanLevel n ≤ pathCap n W

theorem ready (m : ℕ) (hw : 1 ≤ W) : ∀ᶠ n : ℕ in atTop, Ready n m W := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Witness.scheduled,Strip.small hw (4*m),
    ht.eventually_ge_atTop (12*m+1)] with n hs hu hl
  refine ⟨hu,?_⟩
  have hn := hs.base.pos
  have hj := hs.base.level.1
  have hp : 0 < log n := by linarith
  have he : 0 < scale n := by unfold scale root factor; positivity
  have h1 : (12*m+1)*longWidth n ≤ Pair.cell n W := by
    unfold longWidth Pair.cell
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hh : log n ≤ (log n)^8 := le_self_pow₀ (by linarith) (by decide)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (log n)^8)]
  have hc : 4*n*Pair.cell n W ≤ (Pair.trialCap n (Pair.cell n W):ℝ) := Nat.le_ceil _
  unfold pathCap
  push_cast
  linarith [hs.large,mul_le_mul_of_nonneg_left h1 hn.le,
    Nat.cast_nonneg (α:=ℝ) (Pair.trialCap n (Pair.cell n W))]

theorem merge [NeZero n] (u : Ready n m W) (h : Adjacent.Sparse X)
    (w : Window X 0 1 (scanLevel n)) (hl : 0 ≤ l) (hr : r ≤ 1)
    (t : Chain X (pathCap n W) l r m s a) (hm : m = 2*q)
    (hs : ∀ b ∈ a, short n b) (cheap : tally a (Adjacent.fee X) < 1)
    (margin : m * Pair.price n + m/6 + δ ≤ (m-1:ℝ)*p) :
    cap X (pathCap n W) l r ∧ Bin X l r ∧ s - p*m + δ ≤ gain X l r - p := by
  obtain ⟨e,le⟩ := span t hl hs
  have c : cap X (pathCap n W) l r := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact (w.upper hl hr e.width).trans ((add_le_add_left
      (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 3*(n:ℝ))) _).trans u.cap_le)
  have reg : Strip.Region X l r l r (scanLevel n) (binCount X l r) :=
    ⟨w,hl,hr,le_rfl,le_rfl,le_rfl⟩
  have hf := freeze reg (u.small.fee_le reg e.width le c) t le_rfl le_rfl
  have hg := Replace.trial_opt e (by linarith [Strip.floor hl e.lt.le] : 0 < Strip.avg l r)
  refine ⟨c,e,?_⟩
  rw [gain,ite_eq_left ⟨hl,hr⟩]
  linarith [pairs h hr t hm cheap]


theorem costs (t : Chain X K l r m s a) :
    tally a (Slack.cost X K p B) = value X K p B l - value X K p B r - (s-p*m) := by
  induction t with
  | single => simp [tally,Slack.cost]
  | cons _ _ _ _ ih =>
    rw [show ∀ b t F, tally (b::t) F = F b.1 b.2 + tally t F by simp [tally],ih,Slack.cost]
    push_cast
    ring

theorem pay [NeZero n] (u : Ready n m W) (h : Adjacent.Sparse X)
    (w : Window X 0 1 (scanLevel n)) (hl : 0 ≤ l) (hr : r ≤ 1)
    (t : Chain X (pathCap n W) l r m s a) (hm : m = 2*q)
    (hs : ∀ b ∈ a, short n b) (suf : suffix X (pathCap n W) B r)
    (margin : m * Pair.price n + m/6 + δ ≤ (m-1:ℝ)*p) :
    1 ≤ tally a (Adjacent.fee X) ∨ δ ≤ tally a (Slack.cost X (pathCap n W) p B) := by
  by_cases high : 1 ≤ tally a (Adjacent.fee X)
  · exact Or.inl high
  obtain ⟨c,e,hg⟩ := merge u h w hl hr t hm hs (lt_of_not_ge high) margin
  have he := Slack.extend (p:=p) suf (Seg.single e c : Seg X (cap X (pathCap n W))
    (gain X) l r 1 (gain X l r))
  push_cast at he
  right
  rw [costs t]
  linarith

variable {M γ V : ℝ}

theorem lower (hs : Sizes n) (hm : 0 < M) (hg : 0 < γ)
    (hp : p ∈ MergePrice.mesh n V W M γ) :
    Pair.price n + γ/(768*M^3)*Pair.center n ≤ p := by
  have hn := hs.pos
  have hsc : 0 < scale n := by unfold scale root factor; have := log_pos hs.sample; positivity
  let b := Pair.bottom n (1/(2*M*scale n)) γ
  let K := Pair.trialCap n (Pair.cell n W)
  have h0 : 0 ≤ b := by unfold b Pair.bottom Pair.price Pair.slope; positivity
  have hP : b ≤ Pair.topPrice n K b := by
    have hcost : 0 ≤ Pair.cost n (2*K) := by
      have hj : 0 ≤ scanLevel n := by linarith [hs.level.1]
      unfold Pair.cost rewardBound spanBound Rate.err
      positivity
    unfold Pair.topPrice
    linarith
  have hd : 0 < Pair.spacing n := by unfold Pair.spacing; positivity
  apply le_trans _ (prices_bounds hP hd (Finset.mem_filter.mp hp).1).1
  unfold b Pair.bottom
  rw [Pair.slope_eq (by exact_mod_cast hs.sample) hm]
  apply le_of_eq
  field_simp
  ring


/-- The same fixed even length and unit saving work for the entire price mesh. -/
theorem schedule (hm : 0 < M) (hg : 0 < γ) (hw : 1 ≤ W) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ n : ℕ in atTop,
      Ready n (2*q) W ∧ Strip.Small n W 8 ∧
      ∀ p ∈ MergePrice.mesh n V W M γ,
        2304*LongGrid.level n + 2*Pair.price n + 1 + 1 ≤ 2*p ∧
        (2*q:ℝ)*Pair.price n + (2*q:ℝ)/6 + 1 ≤ (2*q-1:ℝ)*p := by
  let η := γ/(768*M^3)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨q,hq⟩ := exists_nat_gt (3/η)
  have hq' : 0 < q := by exact_mod_cast (by positivity : 0 < 3/η).trans hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq'
  rw [div_lt_iff₀ hη] at hq
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh := Real.isLittleO_log_id_atTop.bound (show (0:ℝ) < η/200000 by positivity)
  refine ⟨q,hq',?_⟩
  filter_upwards [sizes,ready (2*q) hw,Strip.small hw 8,Pair.price_small zero_lt_one,
    ht.eventually hh,ht.eventually_ge_atTop (4/η),ht.eventually_ge_atTop (2*q+4)]
    with n hs hu hs8 hP hl ha hb
  refine ⟨hu,hs8,?_⟩
  intro p hp
  have he : Pair.price n + η*Pair.center n ≤ p := lower hs hm hg hp
  have hx : 0 < Pair.center n := by unfold Pair.center; linarith
  constructor
  · change ‖log (log n)‖ ≤ η/200000 * ‖log n‖ at hl
    rw [norm_of_nonneg (by linarith : 0 ≤ log n)] at hl
    rw [div_le_iff₀ hη] at ha
    unfold LongGrid.level
    unfold Pair.center at he
    rw [Real.norm_eq_abs] at hl
    linarith [le_abs_self (log (log n))]
  have h1 : (2*q-1:ℝ)*η ≥ 3 := by nlinarith
  have h2 : (2*q:ℝ)/6+1 ≤ Pair.center n := by unfold Pair.center; linarith
  linarith [mul_le_mul_of_nonneg_right h1 hx.le,
    mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ (2*q-1:ℝ))]

end Run
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
