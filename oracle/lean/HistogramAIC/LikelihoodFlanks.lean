module
public import HistogramAIC.LikelihoodReplacement
import Mathlib.Tactic

/-! Long neighbours for the short motion.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short


open Rate PoissonGrid Broad

variable {n E D C P K : ℕ} {X : Sample n} {l r x y : ℝ}
    {i j : Fin n} {a : Fin (Pair.joins n+1)} {b : Fin (pieces n E)}

def tolerance (n : ℕ) :=
  error (cutoff n) (scanLevel n) / (n*longWidth n) + Broad.block n

theorem tolerance_rate : Growth.Bound tolerance (-(1/5)) 0 := by
  have hi : Growth.Bound (fun n => ((n:ℝ)*longWidth n)⁻¹) (-1+1/3) (0+(8-1/3)) := by
    simpa only [mul_inv] using Growth.invSample.mul Growth.width_inv
  exact (((Growth.err Growth.cap (by norm_num)).div hi).fit (.inl (by norm_num))).add
    (Growth.block_upper.fit (.inl (by norm_num)))

structure Flanks (n E P : ℕ) : Prop where
  grid : Scale n E
  wide : 0 < longWidth n
  room : 8*size n E ≤ (n:ℝ)*longWidth n
  small : tolerance n ≤ 1/4
  budget : 36*size n E*tolerance n < 4/size n P

theorem flanks (hE : 2 ≤ E) (P : ℕ) : ∀ᶠ n : ℕ in atTop, Flanks n E P := by
  have hu := (((Growth.logPower E).scale 8).mul (Growth.invSample.mul
    Growth.width_inv)).vanish (.inl (by norm_num))
  have hv := ((((Growth.logPower E).scale 36).mul tolerance_rate).mul
    (Growth.logPower P)).vanish (.inl (by norm_num))
  filter_upwards [scales hE,long_height (W:=1) le_rfl,
    hu.eventually (ge_mem_nhds zero_lt_one),
    (tolerance_rate.vanish (.inl (by norm_num))).eventually
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 4))] with n h hw ha hb hc
  have hn := h.base.pos
  refine ⟨h,hw.1,?_,hb,(lt_div_iff₀ (pow_pos
    (by linarith [h.base.logLarge] : 0 < log n) P)).mpr hc⟩
  change 8*size n E*((n:ℝ)⁻¹*(longWidth n)⁻¹) ≤ 1 at ha
  rwa [← mul_inv,← div_eq_mul_inv,div_le_iff₀ (mul_pos hn hw.1),one_mul] at ha


namespace Flanks

variable [NeZero n] (h : Flanks n E P)
include h

theorem occupied (w : Window X (start a) (stop a) (scanLevel n))
    (hl : start a ≤ l) (hr : r ≤ stop a) (wide : 4*size n E ≤ n*(r-l)) :
    Bin X l r := by
  have hn := h.grid.base.pos
  have hu := h.grid.level
  have hv := h.grid.base.level.1
  have hw : 1/(n:ℝ) ≤ r-l := (div_le_iff₀ hn).mpr (by linarith)
  refine ⟨hw,?_⟩
  by_contra! he
  have hc : binCount X l r = 0 := by
    unfold binCount
    exact Finset.sum_eq_zero (fun i _ => by simp [he i])
  have hb := w.basic hl hr hw
  rw [hc] at hb
  simp only [Nat.cast_zero,Real.sqrt_zero,mul_zero,zero_add,zero_sub,abs_neg] at hb
  have hp : l < r := by linarith [show 0 < 1/(n:ℝ) by positivity]
  have ha : (r-l)/2 ≤ cdf r-cdf l := by unfold cdf; nlinarith [w.left]
  have hm := (le_abs_self _).trans hb
  unfold Rate.mass at hm
  linarith [mul_le_mul_of_nonneg_left ha hn.le]

theorem block_count (w : Window X (start a) (stop a) (scanLevel n))
    (hl : start a ≤ l) (hr : r ≤ stop a) (hlt : l ≤ r) :
    binCount X l r ≤ cutoff n := by
  have hc := w.block_cap (c:=cutoff n) (by
    rw [show stop a - start a = Broad.block n from Pair.block_width a]
    exact h.grid.base.cutoff_bound)
  rw [count_add X hl (hlt.trans hr),count_add X hlt hr] at hc
  omega


theorem height (w : Window X (start a) (stop a) (scanLevel n))
    (hl : start a ≤ l) (hr : r ≤ stop a) (long : longWidth n ≤ r-l)
    (hx : x ∈ Icc (start a) (stop a)) :
    |Trade.ht X l r-density x| ≤ tolerance n := by
  have hn := h.grid.base.pos
  have hw := h.wide.trans_le long
  have hlt := sub_pos.mp hw
  have hb := w.err hl hr hlt.le (h.block_count w hl hr hlt.le)
  have hd : |density ((l+r)/2)-density x| ≤ Broad.block n := by
    have he : stop a-start a = Broad.block n := Pair.block_width a
    unfold density
    exact abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
  refine (abs_sub_le _ (density ((l+r)/2)) _).trans (add_le_add ?_ hd)
  have ht : Trade.ht X l r-density ((l+r)/2) =
      ((binCount X l r:ℝ)-Rate.mass n l r)/(n*(r-l)) := by
    unfold Trade.ht Rate.mass density cdf
    field_simp
    ring
  rw [ht,abs_div,abs_of_pos (mul_pos hn hw),abs_sub_comm]
  have := h.wide
  have : 0 ≤ error (cutoff n) (scanLevel n) := (abs_nonneg _).trans hb
  gcongr

omit [NeZero n] in
theorem block_le : Broad.block n ≤ tolerance n := by
  have hw := h.wide
  have hj : 0 ≤ scanLevel n := by linarith [h.grid.base.level.1]
  exact le_add_of_nonneg_left (by unfold error; positivity)

theorem cost (w : Window X (start a) (stop a) (scanLevel n)) (b : Fin (pieces n E)) :
    2*Replace.charge X (lower E a b) (upper E a b)*tolerance n < 4/size n P := by
  have ht := (Sizes.length_mem n).1.trans_le h.block_le
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ ht.le) h.budget
  have hc : (binCount X (lower E a b) (upper E a b):ℝ) ≤ 4*size n E :=
    (Nat.cast_le.mpr (h.grid.count_le w b)).trans (Nat.floor_le (by
      have := h.grid.size_pos
      positivity))
  unfold Replace.charge
  rw [length]
  linarith [h.grid.step_bounds.2,h.grid.size_pos]


theorem activate (hD : 1 ≤ D) (hx : Regular X)
    (w : Window X (start a) (stop a) (scanLevel n))
    (p : Replace.Local X K l r (X i) (X j)) (hl : start a ≤ l) (hr : r ≤ stop a)
    (tiny : Rate.mass n (X i) (X j) ≤ size n D)
    (high : price n C ≤ excess X (X i) (X j))
    (left : 7*size n (D+4) ≤ n*(X i-lower E a b))
    (right : 7*size n (D+4) ≤ n*(upper E a b-X j))
    (level : 1 + 4/size n P ≤ price n C)
    (edge : ∀ k, X ∉ edgeEvent n E D C P (k,i,j))
    (width : X ∉ widthEvent n E D C P (i,j))
    (tie : X ∉ Tie.scheduled n E D C P (i,j))
    (longL : 2*n*longWidth n ≤ Rate.mass n l (X i))
    (longR : 2*n*longWidth n ≤ Rate.mass n (X j) r)
    (hc : cap X K l r) :
    (rule h.grid D P (price n C)).Initial X (lower E a b) (upper E a b) (i,j) := by
  have hn := h.grid.base.pos
  have hu : 0 < size n (D+4) := pow_pos (by linarith [h.grid.base.logLarge] : 0 < log n) _
  have hi : lower E a b < X i := by apply lt_of_mul_lt_mul_left _ hn.le; linarith
  have hj : X j < upper E a b := by apply lt_of_mul_lt_mul_left _ hn.le; linarith
  obtain ⟨ha,hb⟩ := (layout a).inside b
  have h₁ := mass_long (hx.inside i).2.le p.first.lt.le longL
  have h₂ := mass_long (hr.trans w.right) p.last.lt.le longR
  have hf := mul_le_mul_of_nonneg_left h₁ hn.le
  have hg := mul_le_mul_of_nonneg_left h₂ hn.le
  have hp : (n:ℝ)*(upper E a b-lower E a b) ≤ 11/10*size n E := by
    rw [length]; exact h.grid.step_bounds.2
  have hm := mul_le_mul_of_nonneg_left (p.mid.lt.trans hj).le hn.le
  have hk := mul_le_mul_of_nonneg_left (hi.trans p.mid.lt).le hn.le
  have he := (layout a).length b
  have hv : lower E a b ∈ Icc (start a) (stop a) := ⟨ha,he.trans hb⟩
  refine h.grid.activate hD hx w p (w.left.trans hl) (hr.trans w.right) tiny high left right
    level edge width tie (h.occupied w hl hv.2 ?_) (h.occupied w (ha.trans he) hr ?_) hc
    ⟨w.left.trans ha,?_,h.small,h.height w hl ((p.mid.lt.trans hj).le.trans hb) h₁ hv,
      h.height w (ha.trans (hi.trans p.mid.lt).le) hr h₂ hv⟩ (h.cost w b)
  · linarith [h.room,h.grid.size_pos]
  · linarith [h.room,h.grid.size_pos]
  apply le_trans _ h.block_le
  rw [show Broad.block n = stop a-start a from (Pair.block_width a).symm]
  linarith

end Flanks


theorem price_level (C P : ℕ) : ∀ᶠ n : ℕ in atTop, 1 + 4/size n P ≤ price n C := by
  have top : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [sizes,top.eventually_ge_atTop (15+9*(C:ℝ)^2)] with n h hl
  have ht : 0 < log n := by linarith [h.logLarge]
  have hu : 1 ≤ size n P := one_le_pow₀ (by linarith [h.logLarge] : 1 ≤ log n)
  have hv : 4/size n P ≤ 4 := div_le_self (by norm_num) hu
  have he := log_le_sub_one_of_pos (sqrt_pos.mpr ht)
  rw [log_sqrt ht.le] at he
  unfold price Pair.center
  nlinarith [sq_sqrt ht.le,sq_nonneg (√(log n)-3*C),
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) C)]

def excluded (n E D C P : ℕ) (p : Fin n × Fin n) :=
  Insert.witness p.1 p.2 (collar n E D) ⌊size n (D+2)⌋₊ (size n (D+2)) (price n C) ∪
  (⋃ k, edgeEvent n E D C P (k,p)) ∪ widthEvent n E D C P p ∪ Tie.scheduled n E D C P p

theorem Flanks.fitted [NeZero n] (h : Flanks n E P) (hD : 1 ≤ D) (hx : Regular X)
    (w : Window X (start a) (stop a) (scanLevel n))
    {m : ℕ} {s : ℝ} {pre post : List (ℝ × ℝ)}
    (path : Chain X K (start a) (stop a) m s
      (pre ++ (l,X i)::(X i,X j)::(X j,r)::post))
    (best : Replace.Best X K (start a) (stop a) m s)
    (tiny : Rate.mass n (X i) (X j) ≤ size n D)
    (high : price n C ≤ excess X (X i) (X j))
    (level : 1 + 4/size n P ≤ price n C)
    (longL : 2*n*longWidth n ≤ Rate.mass n l (X i))
    (longR : 2*n*longWidth n ≤ Rate.mass n (X j) r)
    (hc : cap X K l r) (safe : X ∉ excluded n E D C P (i,j)) :
    ∃ b, (rule h.grid D P (price n C)).Initial X (lower E a b) (upper E a b) (i,j) := by
  obtain ⟨hl,hr,p⟩ := Replace.extract path best
  obtain ⟨b,left,right⟩ := (h.grid.exceptions hD hx w (hl.trans p.first.lt.le)
    (p.last.lt.le.trans hr) p.mid tiny high).resolve_left
    (fun he => safe (.inl (.inl (.inl he))))
  exact ⟨b,h.activate hD hx w p hl hr tiny high left right level
    (fun k hk => safe (.inl (.inl (.inr (mem_iUnion.mpr ⟨k,hk⟩)))))
    (fun he => safe (.inl (.inr he))) (fun he => safe (.inr he)) longL longR hc⟩


open MeasureTheory

theorem union_total {ι : Type} [Fintype ι] (A B : ι → Set (Sample n)) (X : Sample n) :
    Insert.total (fun i => A i ∪ B i) X ≤ Insert.total A X + Insert.total B X := by
  unfold Insert.total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : X ∈ A i <;> by_cases hb : X ∈ B i <;> simp [Set.indicator,ha,hb]

theorem excluded_le (n E D C P : ℕ) (X : Sample n) :
    Insert.total (excluded n E D C P) X ≤ bad n E D C X + edgeCount n E D C P X +
      widthCount n E D C P X + Tie.count n E D C P X := by
  unfold excluded
  refine (union_total _ _ X).trans (add_le_add ?_ le_rfl)
  apply (union_total _ _ X).trans
  exact add_le_add (le_trans (union_total _ _ X)
    (add_le_add le_rfl (projection_le (edgeEvent n E D C P) X))) le_rfl

theorem Scale.excluded_tail (h : Scale n E) (hE : C + 5*D + 21 ≤ E)
    (hP : C + 2*E + 8*D + 25 ≤ P) :
    (iid n).real {X | 4*(scale n / size n 4) ≤ Insert.total (excluded n E D C P) X} ≤
      693760 / size n 4 := by
  let t := scale n / size n 4
  let A := {X | t ≤ bad n E D C X}
  let B := {X | t ≤ edgeCount n E D C P X}
  let F := {X | t ≤ widthCount n E D C P X}
  let G := {X | t ≤ Tie.count n E D C P X}
  have sub : {X | 4*t ≤ Insert.total (excluded n E D C P) X} ⊆ A ∪ B ∪ F ∪ G := by
    intro X hX
    change 4*t ≤ _ at hX
    by_contra he
    simp only [A,B,F,G,mem_union,mem_ofPred_eq,not_or,not_le] at he
    linarith [excluded_le n E D C P X]
  apply (measureReal_mono sub (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  refine (add_le_add ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add (h.tail hE)
      (h.edge_tail (by omega)))) (h.width_tail (by omega))))
    (h.tie_tail (by omega) hP)).trans_eq ?_
  ring

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
